-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedSummand
import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedGram
import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedResidual
import TiltedIsing.Impl.RG.FirstNodePatchForms
import TiltedIsing.Impl.RG.SelectedPatchWhiteResidual

/-! # Separate slot costs for the projected residual

The intact determinant and the deleted-pair cofactors retain the
individual black-column budgets. Interior columns carry cost one
in both Gram representations (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann MeasureTheory
open scoped BigOperators Classical InnerProductSpace

/-- The common cost of one black column of the two Gram representations.
The two exceptional costs are padded by one. -/
@[expose] noncomputable def torusFirstStepPatchColumnGramCost {n t : ℕ}
    (S : SelectedPatchSupport n t) (i : Fin n) (C u C' u' : ℝ) : ℝ :=
  if S.IsWhiteInterior i then 1 else max 1 (max (C / u) (C' / u'))

/-- White interiority is independent of the lift of the patch. -/
theorem torusFirstStep_patchWhiteInterior_translate_iff {n t : ℕ}
    (S : SelectedPatchSupport n t) (i : Fin n) (a : HexCoord) :
    (S.translate a).IsWhiteInterior i ↔ S.IsWhiteInterior i := by
  have ha (r : Fin 3) : honeycombNeighborCoord (-S.white i - a) r =
      honeycombNeighborCoord (-S.white i) r - a := by
    fin_cases r <;> simp [honeycombNeighborCoord] <;> abel
  unfold SelectedPatchSupport.IsWhiteInterior SelectedPatchSupport.IsInterior
  simp only [SelectedPatchSupport.dual, SelectedPatchSupport.translate, neg_add,
    ← sub_eq_add_neg, ha]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun r => ?_⟩
    obtain ⟨j, hj, he⟩ := h r
    refine ⟨j, hj, ?_⟩
    simpa only [sub_add_cancel] using congrArg (· + a) he
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun r => ?_⟩
    obtain ⟨j, hj, he⟩ := h r
    exact ⟨j, hj, congrArg (· - a) he⟩

/-- The bound on either representation of one column persists under
translation of the canonical pattern. -/
theorem torusFirstStep_patchForm_translated_gramCost_le {n t : ℕ}
    (S : SelectedPatchSupport n t) (i : Fin n)
    (w : LiquidHoneycombWeights) (a : HexCoord) (C u R : ℝ) (hR : C / u ≤ R) :
    correctGramBlackBound C u (firstNodePatchForm (S.translate a) w i) ≤
      if S.IsWhiteInterior i then 1 else R := by
  unfold firstNodePatchForm
  rw [torusFirstStep_patchWhiteInterior_translate_iff]
  by_cases hi : S.IsWhiteInterior i
  · simp [hi, correctGramBlackBound]
  · simp only [ite_eq_right hi]
    split <;> exact hR

private theorem residualImage_bound_sum {Γ : Type*} {k : ℕ}
    (c₀ : ℝ) (cost : Fin (k + 1) → ℝ) (hc : ∀ j, 0 ≤ cost j)
    (f : Fin (k + 1) → Fin (k + 1) → Γ → ℝ) (ρ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hf : ∀ i j γ, 0 ≤ f i j γ) (hs : ∀ i j, Summable (f i j))
    (hb : ∀ i j, ∑' γ, f i j γ ≤ ρ i j) :
    (∑' x : Unit ⊕ ((Fin (k + 1) × Fin (k + 1)) × Γ),
      Sum.elim (fun _ => c₀) (fun p => cost p.1.2 * f p.1.1 p.1.2 p.2) x) ≤
        c₀ + ∑ i, ∑ j, cost j * ρ i j := by
  let g (x : (Fin (k + 1) × Fin (k + 1)) × Γ) :=
    cost x.1.2 * f x.1.1 x.1.2 x.2
  have hgn (x : (Fin (k + 1) × Fin (k + 1)) × Γ) : 0 ≤ g x :=
    mul_nonneg (hc x.1.2) (hf x.1.1 x.1.2 x.2)
  have hgf (ij : Fin (k + 1) × Fin (k + 1)) : Summable (fun γ => g (ij, γ)) :=
    (hs ij.1 ij.2).mul_left (cost ij.2)
  have hgs : Summable g :=
    (summable_prod_of_nonneg (f := g) hgn).2 ⟨hgf, Summable.of_finite⟩
  rw [Summable.tsum_sum Summable.of_finite hgs, tsum_fintype]
  simp only [Fintype.univ_punit, Finset.sum_singleton]
  apply add_le_add le_rfl
  change (∑' x, g x) ≤ _
  rw [hgs.tsum_prod' hgf, tsum_fintype, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  change (∑' γ, cost j * f i j γ) ≤ _
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hb i j) (hc j)

/-- The weighted projected residual, keeping the interior Gram costs in
the intact determinant and in each deleted-pair cofactor. -/
theorem torusFirstStep_projectedResidual_slotWeightedImage_integral {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
    {V : Type} [Fintype V] [LinearOrder V] {q k : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees (V := V))
    (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length)
    (bv wv : Fin q → V)
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (wgt : Fin (k + 1) → Fin (k + 1) → torusFirstStepModePeriodLattice T → ℝ)
    (ρ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hw : ∀ i j γ, 1 ≤ wgt i j γ)
    (hrow : ∀ i j,
      Summable (fun γ => wgt i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖) ∧
      ∑' γ, wgt i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi z
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖ ≤ ρ i j) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let S'' v := (Sc v).translate (z v).val
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let Γ := torusFirstStepModePeriodLattice T
    let τ := torusFirstStepOrientationCharacter y
    let R := torusFirstStepModeCoordinates
    let rowPhase (a : Fin (Fintype.card (Σ v, Fin (n v)))) :=
      (τ (R ((S'' (firstTreePatchEnum n a).1).white (firstTreePatchEnum n a).2)))⁻¹
    let colPhase (b : Fin (Fintype.card (Σ v, Fin (n v)))) :=
      τ (R (z (firstTreePatchEnum n b).1).val) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n b).1) (firstTreePatchEnum n b).2
    let CT := Matrix.of fun i j => torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y) (rowIx i) (colIx j)
    let CP := Matrix.of fun i j => rowPhase (rowIx i) * colPhase (colIx j) *
      firstTreePatchCovariance S'' D.cutoff (rowIx i) (colIx j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let Rc := max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2))
    let Scn (j : Fin (k + 1)) :=
      let b := firstTreePatchEnum n (colIx (contractionResidualWhite h (finCongr hk j)))
      torusFirstStepPatchColumnGramCost (Sc b.1) b.2 Cg u CgP uP
    let wt : TorusFirstStepMinorImageIndex Γ (k + 1) → ℝ :=
      Sum.elim (fun _ => 1) (fun x => wgt x.1.1 x.1.2 x.2)
    ∃ signed : TorusFirstStepMinorImageIndex Γ (k + 1) → ℂ,
      HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 then signed i else 0)
        (∫ t in cube, (wickResidualMatrix S bv wv CT t h).det) ∧
      HasSum (fun i => if torusFirstStepMinorClosing i = 0 then signed i else 0)
        (∫ t in cube, (wickResidualMatrix S bv wv CP t h).det) ∧
      Summable (fun i => wt i * ‖signed i‖) ∧
      (∑' i, wt i * ‖signed i‖) ≤
        Rc ^ (k + 1) * (∏ j, Scn j) +
          ∑ i, ∑ j, (Rc ^ k * ∏ l : Fin k, Scn (j.succAbove l)) * ρ i j := by
  intro n Sc S'' ST K Γ τ R rowPhase colPhase CT CP cube Rc Scn wt
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let s := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  have hG : G.IsAcyclic := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  let μ := volume.restrict cube
  letI imageCubeProbability : IsProbabilityMeasure μ := ⟨by simp [μ, cube, Real.volume_Icc_pi]⟩
  let ix := finCongr hk
  let iB (i : Fin (k + 1)) := contractionResidualBlack h (ix i)
  let iW (j : Fin (k + 1)) := contractionResidualWhite h (ix j)
  let a (i : Fin (k + 1)) := rowIx (iB i)
  let b (j : Fin (k + 1)) := colIx (iW j)
  -- the torus Gram vectors
  obtain ⟨A, E, hAE, hA, hE⟩ := torusFirstStep_projectedSelectedCovariance_gram F T hT L M D y
    hy0 hy1 hy2 p hi hsmall Cg u W B hrep
  -- the phased planar Gram vectors
  obtain ⟨hUE, hU, hE'⟩ := firstTreePatchCovariance_phased_gram S'' D.cutoff CgP uP WP BP hrepP
    rowPhase colPhase
    (fun _ => by simp only [rowPhase, τ, norm_inv, torusFirstStepOrientationCharacter_norm, inv_one])
    (fun _ => by simp only [colPhase, τ, norm_mul, torusFirstStepOrientationCharacter_norm,
      torusFirstStepProjectedColumnPhase_norm, one_mul])
  let U a := (starRingEnd ℂ (rowPhase a)) • WP (firstTreePatchRows S'' a)
  let E' b := colPhase b • BP (firstTreePatchForms S'' D.cutoff b)
  let UA (i : Fin (k + 1)) := U (a i)
  let v (j : Fin (k + 1)) := E' (b j)
  let u' (i : Fin (k + 1)) := A (firstTreePatchEnum n (a i))
  let v' (j : Fin (k + 1)) := E (firstTreePatchEnum n (b j))
  have hu (i : Fin (k + 1)) : ‖UA i‖ ≤ Rc :=
    ((hU (a i)).le.trans (hrepP.2.1 _)).trans (le_max_right _ _)
  have hu' (i : Fin (k + 1)) : ‖u' i‖ ≤ Rc :=
    ((hA _).le.trans (hrep.2.1 _)).trans (le_max_left _ _)
  have hv (j : Fin (k + 1)) : ‖v j‖ ≤ Scn j := by
    refine ((hE' (b j)).le.trans (hrepP.2.2 _)).trans ?_
    let bj := firstTreePatchEnum n (b j)
    change correctGramBlackBound CgP uP (firstNodePatchForm (S'' bj.1) D.cutoff.weights bj.2)
      ≤ torusFirstStepPatchColumnGramCost (Sc bj.1) bj.2 Cg u CgP uP
    exact torusFirstStep_patchForm_translated_gramCost_le _ _ _ _ _ _ _
      ((le_max_right (Cg / u) (CgP / uP)).trans (le_max_right 1 _))
  have hv' (j : Fin (k + 1)) : ‖v' j‖ ≤ Scn j := by
    refine ((hE _).le.trans (hrep.2.2 _)).trans ?_
    let bj := firstTreePatchEnum n (b j)
    change correctGramBlackBound Cg u (firstNodePatchForm (Sc bj.1) D.cutoff.weights bj.2)
      ≤ torusFirstStepPatchColumnGramCost (Sc bj.1) bj.2 Cg u CgP uP
    have h0 : (Sc bj.1).translate 0 = Sc bj.1 := by
      apply selectedPatchSupport_ext <;> simp [SelectedPatchSupport.translate]
    simpa only [h0, torusFirstStepPatchColumnGramCost] using
      torusFirstStep_patchForm_translated_gramCost_le (Sc bj.1) bj.2 D.cutoff.weights
        0 Cg u _ ((le_max_left (Cg / u) (CgP / uP)).trans (le_max_right 1 _))
  -- the entry images
  have himg (i j : Fin (k + 1)) := torusFirstStep_projectedSelectedFast_images_of_small F T hT L M D
    y hy0 hy1 hy2 p hi hsmall z (a i) (b j)
  let entry (i j : Fin (k + 1)) (γ : Γ) : ℂ :=
    torusFirstStepProjectedFastImage T L M D y p hi z (a i) (b j) γ
  have hrow' (i j : Fin (k + 1)) : Summable (fun γ => wgt i j γ * ‖entry i j γ‖) := (hrow i j).1
  have hzero (i j : Fin (k + 1)) : entry i j 0 = ⟪UA i, v j⟫_ℂ :=
    calc entry i j 0 = _ := (himg i j).2.2
      _ = rowPhase (a i) * colPhase (b j) * firstTreePatchCovariance S'' D.cutoff (a i) (b j) := by
        simp only [rowPhase, colPhase]
        ring
      _ = ⟪UA i, v j⟫_ℂ := hUE (a i) (b j)
  have htotal (i j : Fin (k + 1)) : HasSum (entry i j) ⟪u' i, v' j⟫_ℂ := by
    have h1 := (himg i j).2.1
    have h2 := hAE (firstTreePatchEnum n (a i)) (firstTreePatchEnum n (b j))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
    rw [← h2]
    exact h1
  have H := torusFirstStep_selectedResidual_commonImage_of_slotGram (Γ := Γ) G hG s
    (continuous_forestEdgeParameters _ _ S) μ (bv ∘ iB) (wv ∘ iW) UA v u' v'
    (fun _ => Rc) Scn hu hv hu' hv' entry wgt hw hrow' hzero htotal
  obtain ⟨hTsum, hPsum, hmass, hbd⟩ := H
  refine ⟨?sig, ?hT, ?hP, ?hM, ?hB⟩
  case hT =>
    convert hTsum using 1
    apply integral_congr_ae
    filter_upwards with t
    rw [← Matrix.det_submatrix_equiv_self ix (wickResidualMatrix S bv wv CT t h)]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    have h2 := hAE (firstTreePatchEnum n (a i)) (firstTreePatchEnum n (b j))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
    rw [← h2]
    exact mul_comm _ _
  case hP =>
    convert hPsum using 1
    apply integral_congr_ae
    filter_upwards with t
    rw [← Matrix.det_submatrix_equiv_self ix (wickResidualMatrix S bv wv CP t h)]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    rw [← hUE]
    exact mul_comm _ _
  case hM => exact hmass
  case hB =>
    refine hbd.trans ?_
    -- the bound of the slot-Gram lemma, computed
    let row (i j : Fin (k + 1)) (γ : Γ) := if γ = 0 then 0 else entry i j γ
    let cost (j : Fin (k + 1)) := Rc ^ k * ∏ l : Fin k, Scn (j.succAbove l)
    have hRc : 0 ≤ Rc := (norm_nonneg _).trans (hu 0)
    have hSc (j : Fin (k + 1)) : 0 ≤ Scn j := (norm_nonneg _).trans (hv j)
    have hcst (j : Fin (k + 1)) : 0 ≤ cost j :=
      mul_nonneg (pow_nonneg hRc _) (Finset.prod_nonneg fun _ _ => hSc _)
    have hrowle (i j : Fin (k + 1)) (γ : Γ) :
        wgt i j γ * ‖row i j γ‖ ≤ wgt i j γ * ‖entry i j γ‖ := by
      by_cases h0 : γ = 0
      · simpa only [row, h0, ite_true, norm_zero, mul_zero] using
          mul_nonneg (zero_le_one.trans (hw i j γ)) (norm_nonneg (entry i j γ))
      · simp only [row, h0, ite_false, le_refl]
    have hrown (i j : Fin (k + 1)) (γ : Γ) : 0 ≤ wgt i j γ * ‖row i j γ‖ :=
      mul_nonneg (zero_le_one.trans (hw i j γ)) (norm_nonneg _)
    have hrows (i j : Fin (k + 1)) : Summable (fun γ => wgt i j γ * ‖row i j γ‖) :=
      (hrow' i j).of_nonneg_of_le (hrown i j) (hrowle i j)
    have hrowsum (i j : Fin (k + 1)) : ∑' γ, wgt i j γ * ‖row i j γ‖ ≤ ρ i j :=
      ((hrows i j).tsum_le_tsum (hrowle i j) (hrow' i j)).trans (hrow i j).2
    have hsum := residualImage_bound_sum (Rc ^ (k + 1) * ∏ j, Scn j) cost hcst
      (fun i j γ => wgt i j γ * ‖row i j γ‖) ρ hrown hrows hrowsum
    simpa only [cost, row, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using hsum

end TiltedIsing.Impl.RG
