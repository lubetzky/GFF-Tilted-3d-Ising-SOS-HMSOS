-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedGram
public import TiltedIsing.Impl.RG.TorusFirstStepImageSelectedResidual
public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedLines
public import TiltedIsing.Impl.RG.TorusFirstStepImageJointTreeSum
public import TiltedIsing.Impl.RG.TorusFirstStepImageForest
public import TiltedIsing.Impl.RG.TorusFirstStepImageGramBudget
import Mathlib.Tactic

/-! # One BBF summand of the projected canonical patches over its joint images

Step (e1) of the finite-size comparison of `lem:finite-size-source-kernels`
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): the lifted contraction tree carries one period image per
tree line and per external line, and the residual determinant is closed by the
marked Gram identity (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], "On the short trees apply the marked Gram identity `eq:marked-gram-difference` to each
contraction determinant").

* `torusFirstStep_projectedResidual_weightedImage_integral`: the residual minor
  of `torusFirstStep_projectedResidual_commonImage_integral`, with weights on the
  marked minor images and the weighted mass bound exported. The slot bounds are
  the constants `√(1+u²)` and `max 1 (C/u)` of the two Gram representations, so
  the bound does not depend on the lift `z`.
* `torusFirstStep_projectedFastImage_normRow`: the absolute image row of a
  selected fast line is bounded independently of the lift.
* `torusFirstStep_projectedSummand_jointImages`: one BBF coordinate summand of the
  projected canonical patches (torus side) is the torus-closing sum of a signed
  series over (tree-line images) × (external-line images) × (minor images); the
  exactly-closing sum is the line product times the planar residual taken at an
  arbitrary lift `Z x` of the inputs; the weighted mass is bounded by the line
  mass times a lift-independent residual bound. Weights are parameters, so that
  the marked bound can reuse the same series.
* `torusFirstStep_projectedSummand_jointImages_unit`: the same with unit weights,
  all summability hypotheses discharged.

These are proof-structure lemmas, not source statements.
-/

public section

open MeasureTheory
open scoped BigOperators Classical InnerProductSpace

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The black Gram bound of the correct-Gram representation is at most
`max 1 (C/u)`. -/
theorem correctGramBlackBound_le_max (C u : ℝ) (form : CorrectGramBlackForm) :
    correctGramBlackBound C u form ≤ max 1 (C / u) := by
  cases form <;> simp [correctGramBlackBound]

/-- **The weighted residual minor of the projected canonical patches.** As
`torusFirstStep_projectedResidual_commonImage_integral`, with weights `wgt ≥ 1`
on the marked minor images, the weight `1` on the intact minor, and the weighted
mass bound `Rc^{k+1} Sc^{k+1} + Σ_{i,j} Rc^k Sc^k ρ i j`, where `ρ i j` bounds the
weighted image row of the residual entry `(i, j)` and `Rc`, `Sc` are the slot
constants of the two Gram representations. -/
theorem torusFirstStep_projectedResidual_weightedImage_integral {Ξ : Type} [TopologicalSpace Ξ]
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
    let Scn := max (max 1 (Cg / u)) (max 1 (CgP / uP))
    let wt : TorusFirstStepMinorImageIndex Γ (k + 1) → ℝ :=
      Sum.elim (fun _ => 1) (fun x => wgt x.1.1 x.1.2 x.2)
    ∃ signed : TorusFirstStepMinorImageIndex Γ (k + 1) → ℂ,
      HasSum (fun i => if (torusFirstStepMinorClosing i : HexCoord ⧸ Γ) = 0 then signed i else 0)
        (∫ t in cube, (wickResidualMatrix S bv wv CT t h).det) ∧
      HasSum (fun i => if torusFirstStepMinorClosing i = 0 then signed i else 0)
        (∫ t in cube, (wickResidualMatrix S bv wv CP t h).det) ∧
      Summable (fun i => wt i * ‖signed i‖) ∧
      (∑' i, wt i * ‖signed i‖) ≤
        Rc ^ (k + 1) * Scn ^ (k + 1) + ∑ i, ∑ j, Rc ^ k * Scn ^ k * ρ i j := by
  intro n Sc S'' ST K Γ τ R rowPhase colPhase CT CP cube Rc Scn wt
  let G := forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  let s := forestEdgeParameters (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S
  have hG : G.IsAcyclic := (mem_forestEdgeSets _ _ _).mp (Finset.mem_filter.mp hS).1
  let μ := volume.restrict cube
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ, cube, Real.volume_Icc_pi]⟩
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
  let u (i : Fin (k + 1)) := U (a i)
  let v (j : Fin (k + 1)) := E' (b j)
  let u' (i : Fin (k + 1)) := A (firstTreePatchEnum n (a i))
  let v' (j : Fin (k + 1)) := E (firstTreePatchEnum n (b j))
  have hu (i : Fin (k + 1)) : ‖u i‖ ≤ Rc :=
    ((hU (a i)).le.trans (hrepP.2.1 _)).trans (le_max_right _ _)
  have hu' (i : Fin (k + 1)) : ‖u' i‖ ≤ Rc :=
    ((hA _).le.trans (hrep.2.1 _)).trans (le_max_left _ _)
  have hv (j : Fin (k + 1)) : ‖v j‖ ≤ Scn :=
    (((hE' (b j)).le.trans (hrepP.2.2 _)).trans (correctGramBlackBound_le_max _ _ _)).trans
      (le_max_right _ _)
  have hv' (j : Fin (k + 1)) : ‖v' j‖ ≤ Scn :=
    (((hE _).le.trans (hrep.2.2 _)).trans (correctGramBlackBound_le_max _ _ _)).trans
      (le_max_left _ _)
  -- the entry images
  have himg (i j : Fin (k + 1)) := torusFirstStep_projectedSelectedFast_images_of_small F T hT L M D
    y hy0 hy1 hy2 p hi hsmall z (a i) (b j)
  let entry (i j : Fin (k + 1)) (γ : Γ) : ℂ :=
    torusFirstStepProjectedFastImage T L M D y p hi z (a i) (b j) γ
  have hrow' (i j : Fin (k + 1)) : Summable (fun γ => wgt i j γ * ‖entry i j γ‖) := (hrow i j).1
  have hzero (i j : Fin (k + 1)) : entry i j 0 = ⟪u i, v j⟫_ℂ :=
    calc entry i j 0 = _ := (himg i j).2.2
      _ = rowPhase (a i) * colPhase (b j) * firstTreePatchCovariance S'' D.cutoff (a i) (b j) := by
        simp only [rowPhase, colPhase]
        ring
      _ = ⟪u i, v j⟫_ℂ := hUE (a i) (b j)
  have htotal (i j : Fin (k + 1)) : HasSum (entry i j) ⟪u' i, v' j⟫_ℂ := by
    have h1 := (himg i j).2.1
    have h2 := hAE (firstTreePatchEnum n (a i)) (firstTreePatchEnum n (b j))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h2
    rw [← h2]
    exact h1
  have H := torusFirstStep_selectedResidual_commonImage_of_slotGram (Γ := Γ) G hG s
    (continuous_forestEdgeParameters _ _ S) μ (bv ∘ iB) (wv ∘ iW) u v u' v'
    (fun _ => Rc) (fun _ => Scn) hu hv hu' hv' entry wgt hw hrow' hzero htotal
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
    let major (x : (Fin (k + 1) × Fin (k + 1)) × Γ) :=
      (Rc ^ k * Scn ^ k) * (wgt x.1.1 x.1.2 x.2 * ‖row x.1.1 x.1.2 x.2‖)
    have hRc : 0 ≤ Rc := (norm_nonneg _).trans (hu 0)
    have hSc : 0 ≤ Scn := (norm_nonneg _).trans (hv 0)
    have hcst : 0 ≤ Rc ^ k * Scn ^ k := mul_nonneg (pow_nonneg hRc _) (pow_nonneg hSc _)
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
    have hmajor : Summable major :=
      (summable_prod_of_nonneg (fun x => mul_nonneg hcst (hrown _ _ _))).2
        ⟨fun ij => (hrows ij.1 ij.2).mul_left _, Summable.of_finite⟩
    have hsplit : ∀ f : TorusFirstStepMinorImageIndex Γ (k + 1) → ℝ,
        Summable (f ∘ Sum.inr) → ∑' x, f x = f (Sum.inl ()) + ∑' x, f (Sum.inr x) := by
      intro f hf
      rw [Summable.tsum_sum (Summable.of_finite) hf, tsum_fintype, Fintype.univ_punit,
        Finset.sum_singleton]
    rw [hsplit _ ?hs]
    case hs =>
      refine hmajor.congr (fun x => ?_)
      simp only [major, row, entry, Function.comp_apply, Sum.elim_inr, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine add_le_add le_rfl ?_
    change ∑' x, major x ≤ _
    rw [hmajor.tsum_prod' (fun ij => (hrows ij.1 ij.2).mul_left _), tsum_fintype,
      Fintype.sum_prod_type]
    gcongr with i _ j _
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hrowsum i j) hcst

/-- A finite sum of absolutely summable image rows is absolutely summable,
with the sum of the row bounds. -/
theorem summable_norm_finsetSum_of_rows {Γ : Type*} {N : ℕ} (f : Fin N → Γ → ℂ) (c : Fin N → ℝ)
    (hf : ∀ l, Summable (fun γ => ‖f l γ‖) ∧ ∑' γ, ‖f l γ‖ ≤ c l) :
    Summable (fun γ => ‖∑ l, f l γ‖) ∧ ∑' γ, ‖∑ l, f l γ‖ ≤ ∑ l, c l := by
  have hsum : Summable (fun γ => ∑ l, ‖f l γ‖) := summable_sum (fun l _ => (hf l).1)
  have hpt (γ : Γ) : ‖∑ l, f l γ‖ ≤ ∑ l, ‖f l γ‖ := norm_sum_le _ _
  refine ⟨hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hpt, ?_⟩
  calc ∑' γ, ‖∑ l, f l γ‖ ≤ ∑' γ, ∑ l, ‖f l γ‖ :=
        (hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hpt).tsum_le_tsum hpt hsum
    _ = ∑ l, ∑' γ, ‖f l γ‖ := Summable.tsum_finsetSum (fun l _ => (hf l).1)
    _ ≤ ∑ l, c l := Finset.sum_le_sum fun l _ => (hf l).2

/-- **Lift-independent image rows of the selected fast lines.** There is a bound
`ρ a b` on the absolute image row of the selected fast line from column `b` to
row `a` of the projected canonical patches, uniform in the lift `z`: the sum over
the column's patch entries of `‖K‖` times the weighted planar norm of the fast
kernel. -/
theorem torusFirstStep_projectedFastImage_normRow (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)) :
    ∃ ρ : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))) →
        Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))) → ℝ,
      ∀ (z : Fin (r + 1) → rgPeriodLattice T.basis) a b,
        Summable (fun γ => ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖) ∧
        ∑' γ, ‖torusFirstStepProjectedFastImage T L M D y p hi z a b γ‖ ≤ ρ a b := by
  obtain ⟨a₀, ha₀, hW⟩ := torusFirstStep_fastPairImage_weightedRow D
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
    (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
  let Wn := firstStepPlanarWeightedNorm a₀ (firstIntegrationFastKernel D.cutoff)
  have hone (c : ℂ) (b w : HexCoord) :
      Summable (fun γ => ‖c * torusFirstStepFastPairImage T D y b w γ‖) ∧
      ∑' γ, ‖c * torusFirstStepFastPairImage T D y b w γ‖ ≤ ‖c‖ * Wn := by
    obtain ⟨hs, hle⟩ := hW T y b w
    have hpt (γ : torusFirstStepModePeriodLattice T) :
        ‖c * torusFirstStepFastPairImage T D y b w γ‖ ≤
          ‖c‖ * (firstIntegrationSpatialWeight a₀ (torusFirstStepModeCoordinates (w - b) + γ.val) *
            ‖torusFirstStepFastPairImage T D y b w γ‖) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg ha₀.le (Real.sqrt_nonneg _)))) (norm_nonneg _)
    have hs' := hs.mul_left ‖c‖
    refine ⟨hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hpt, ?_⟩
    calc _ ≤ _ := (hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hpt).tsum_le_tsum hpt hs'
      _ = ‖c‖ * _ := tsum_mul_left
      _ ≤ ‖c‖ * Wn := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  refine ⟨fun a b => ∑ l, ‖K (firstTreePatchEnum n b).1 l (firstTreePatchEnum n b).2‖ * Wn, ?_⟩
  intro z a b
  unfold torusFirstStepProjectedFastImage
  exact summable_norm_finsetSum_of_rows _ _ fun l => hone _ _ _

/-- The phased planar selected covariance of the canonical patches lifted by
`z`: the planar selected covariance `firstTreePatchCovariance` of the translated
supports, with the unit row phase `τ(R(white))⁻¹` and the unit column phase
`τ(R z) · torusFirstStepProjectedColumnPhase` (the zero images of
`torusFirstStep_projectedSelectedFast_images_of_small`). -/
@[expose] noncomputable def torusFirstStepPhasedPlanarCovariance (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput) (z : Fin (r + 1) → HexCoord) :
    Matrix (Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
      (Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1)))) ℂ :=
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
  let S'' v := (Sc v).translate (z v)
  let τ := torusFirstStepOrientationCharacter y
  let R := torusFirstStepModeCoordinates
  Matrix.of fun a b =>
    (τ (R ((S'' (firstTreePatchEnum n a).1).white (firstTreePatchEnum n a).2)))⁻¹ *
      (τ (R (z (firstTreePatchEnum n b).1)) *
        torusFirstStepProjectedColumnPhase y (Sc (firstTreePatchEnum n b).1)
          (firstTreePatchEnum n b).2) *
      firstTreePatchCovariance S'' D.cutoff a b

/-- **One BBF summand of the projected canonical patches over its joint images
(step (e1)).** Fix a BBF contraction history `h` with a nonempty residual
(`k + 1 = q − |S|`), residual slot maps `rowIx, colIx`, external slots `slot`
with output labels `gen` and output lifts `o`, and an arbitrary assignment `Z`
of input lifts to the joint line images. Then one signed series over
(tree-line images) × (external-line images) × (minor images) has

* torus-closing sum the torus BBF summand
  `torusFirstStepBBFCoordinateSummand a C' (e ∘ slot) U S h gen` (actual selected
  torus covariance `C'`, transformed torus external vectors `e`);
* exactly-closing sum `factor · Σ_x line x · planar x`, where `line` is the
  product of the line images centred at the zero lift and `planar x` is the
  residual integral of the phased planar covariance at the lift `Z x`;
* weighted mass at most `‖factor‖ · (Σ_x Wl x ‖line x‖) · Rres`, with `Rres`
  independent of `Z`.

The line weights `Wl ≥ 1` and the marked-image weights `wgt ≥ 1` are parameters. -/
theorem torusFirstStep_projectedSummand_jointImages {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
    {q t k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (U : Finset (Fin (2 * d)))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length)
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (ho : ∀ j, quotientHex (rgPeriodLattice T.basis) (o j) = out (gen j))
    (Z : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) → Fin (r + 1) → rgPeriodLattice T.basis)
    (Wl : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) → ℝ)
    (wgt : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) →
        Fin (k + 1) → Fin (k + 1) → torusFirstStepModePeriodLattice T → ℝ)
    (ρ : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hWl : ∀ x, 1 ≤ Wl x) (hw : ∀ x i j γ, 1 ≤ wgt x i j γ)
    (hrow : ∀ x i j,
      Summable (fun γ => wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi (Z x)
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖) ∧
      ∑' γ, wgt x i j γ * ‖torusFirstStepProjectedFastImage T L M D y p hi (Z x)
        (rowIx (contractionResidualBlack h (finCongr hk i)))
        (colIx (contractionResidualWhite h (finCongr hk j))) γ‖ ≤ ρ i j) :
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let C' : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => C (rowIx i) (colIx j)
    let Γm := torusFirstStepModePeriodLattice T
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast (γ : Fin S.toList.length → Γm) :=
      ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext (β : Fin t → Γm) :=
      ∏ j, torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 (slot j) (o j) (β j)
    let line (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) := fast x.1 * ext x.2
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) :=
      ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z x v).val) (rowIx i) (colIx j)) s h).det
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    let Rc := max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2))
    let Scn := max (max 1 (Cg / u)) (max 1 (CgP / uP))
    let Rres := Rc ^ (k + 1) * Scn ^ (k + 1) + ∑ i, ∑ j, Rc ^ k * Scn ^ k * ρ i j
    let wt (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) :
        TorusFirstStepMinorImageIndex Γm (k + 1) → ℝ :=
      Sum.elim (fun _ => 1) (fun m => wgt x m.1.1 m.1.2 m.2)
    Summable (fun x => Wl x * ‖line x‖) →
    ∃ residual : (Fin S.toList.length → Γm) × (Fin t → Γm) →
        TorusFirstStepMinorImageIndex Γm (k + 1) → ℂ,
      let value (i : Σ _ : (Fin S.toList.length → Γm) × (Fin t → Γm),
          TorusFirstStepMinorImageIndex Γm (k + 1)) := factor * (line i.1 * residual i.1 i.2)
      HasSum (fun i => if (torusFirstStepMinorClosing i.2 : HexCoord ⧸ Γm) = 0 then value i else 0)
        (torusFirstStepBBFCoordinateSummand a C' (fun j => e (slot j)) U S h gen) ∧
      HasSum (fun i => if torusFirstStepMinorClosing i.2 = 0 then value i else 0)
        (factor * ∑' x, line x * planar x) ∧
      Summable (fun i => Wl i.1 * wt i.1 i.2 * ‖value i‖) ∧
      (∑' i, Wl i.1 * wt i.1 i.2 * ‖value i‖) ≤ ‖factor‖ * ((∑' x, Wl x * ‖line x‖) * Rres) := by
  intro ST K C e C' Γm rowL colL fast ext line cube planar factor Rc Scn Rres wt hline
  have Hres := fun x => torusFirstStep_projectedResidual_weightedImage_integral F T hT L M D y
    hy0 hy1 hy2 p hi hsmall (Z x) Cg u W B hrep CgP uP WP BP hrepP S hS h hk
    a.blackVertex a.whiteVertex rowIx colIx (wgt x) ρ (hw x) (hrow x)
  dsimp only at Hres
  choose sig hsT hsP hsM hsB using Hres
  obtain ⟨-, hfast, -, hext, -⟩ := torusFirstStep_projectedLines_hasSum F T hT L M D y
    hy0 hy1 hy2 rB rW out p hi hsmall 0 rowL colL slot gen o ho
  have hfast' : HasSum fast (contractionCovarianceProduct C' h) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    exact hfast
  have hwt : ∀ x m, 1 ≤ wt x m := by
    rintro x (_ | m)
    · exact le_refl _
    · exact hw x m.1.1 m.1.2 m.2
  have J := torusFirstStep_bbfCoordinateSummand_hasSum_of_jointImages a C' (fun j => e (slot j))
    U S h gen fast ext Wl sig wt (fun _ m => (torusFirstStepMinorClosing m : HexCoord ⧸ Γm) = 0)
    (fun _ m => torusFirstStepMinorClosing m = 0) planar Rres hWl hwt hline hfast' hext
    (fun x => ⟨hsM x, hsB x⟩) (fun x => by convert hsT x) (fun x => by convert hsP x; all_goals rfl)
  obtain ⟨j1, j2, j3, j4⟩ := J
  refine ⟨sig, ?_, ?_, j3, j4⟩
  · convert j1
  · convert j2

/-- **Step (e1) with unit weights.** As `torusFirstStep_projectedSummand_jointImages`,
with unit line and image weights; the residual bound `Rres` is chosen once, for
all lift assignments `Z`. -/
theorem torusFirstStep_projectedSummand_jointImages_unit {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (Cg u : ℝ) (W : HexCoord → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (B : CorrectGramBlackForm → TorusFirstStepCorrectGramSpace (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹)
    (hrep : TorusFirstStepCorrectGramRepresentation D.cutoff (torusFirstStepModePeriodLattice T)
      (torusFirstStepOrientationCharacter y)⁻¹ Cg u W B)
    (CgP uP : ℝ) (WP : (ℤ × ℤ) → CorrectGramSpace) (BP : CorrectGramBlackForm → CorrectGramSpace)
    (hrepP : CorrectGramRepresentation D.cutoff CgP uP WP BP)
    {q t k : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (U : Finset (Fin (2 * d)))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees (V := Fin (r + 1)))
    (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length)
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (ho : ∀ j, quotientHex (rgPeriodLattice T.basis) (o j) = out (gen j)) :
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let C' : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => C (rowIx i) (colIx j)
    let Γm := torusFirstStepModePeriodLattice T
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast (γ : Fin S.toList.length → Γm) :=
      ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext (β : Fin t → Γm) :=
      ∏ j, torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 (slot j) (o j) (β j)
    let line (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) := fast x.1 * ext x.2
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    Summable (fun x => ‖line x‖) ∧ ∃ Rres : ℝ, ∀ Z : (Fin S.toList.length → Γm) × (Fin t → Γm) →
      Fin (r + 1) → rgPeriodLattice T.basis,
    let planar (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) :=
      ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z x v).val) (rowIx i) (colIx j)) s h).det
    ∃ residual : (Fin S.toList.length → Γm) × (Fin t → Γm) →
        TorusFirstStepMinorImageIndex Γm (k + 1) → ℂ,
      let value (i : Σ _ : (Fin S.toList.length → Γm) × (Fin t → Γm),
          TorusFirstStepMinorImageIndex Γm (k + 1)) := factor * (line i.1 * residual i.1 i.2)
      HasSum (fun i => if (torusFirstStepMinorClosing i.2 : HexCoord ⧸ Γm) = 0 then value i else 0)
        (torusFirstStepBBFCoordinateSummand a C' (fun j => e (slot j)) U S h gen) ∧
      HasSum (fun i => if torusFirstStepMinorClosing i.2 = 0 then value i else 0)
        (factor * ∑' x, line x * planar x) ∧
      Summable (fun i => ‖value i‖) ∧
      (∑' i, ‖value i‖) ≤ ‖factor‖ * ((∑' x, ‖line x‖) * Rres) := by
  intro ST K C e C' Γm rowL colL fast ext line cube factor
  obtain ⟨-, -, -, -, hline⟩ := torusFirstStep_projectedLines_hasSum F T hT L M D y
    hy0 hy1 hy2 rB rW out p hi hsmall 0 rowL colL slot gen o ho
  obtain ⟨ρ₀, hρ₀⟩ := torusFirstStep_projectedFastImage_normRow T L M D y p hi
  let ρ (i j : Fin (k + 1)) := ρ₀ (rowIx (contractionResidualBlack h (finCongr hk i)))
    (colIx (contractionResidualWhite h (finCongr hk j)))
  refine ⟨hline, max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2)) ^ (k + 1) *
      max (max 1 (Cg / u)) (max 1 (CgP / uP)) ^ (k + 1) + ∑ i, ∑ j,
      max (Real.sqrt (1 + u ^ 2)) (Real.sqrt (1 + uP ^ 2)) ^ k *
        max (max 1 (Cg / u)) (max 1 (CgP / uP)) ^ k * ρ i j, fun Z => ?_⟩
  have H := torusFirstStep_projectedSummand_jointImages F T hT L M D y hy0 hy1 hy2 rB rW out p hi
    hsmall Cg u W B hrep CgP uP WP BP hrepP a rowIx colIx slot U S hS h hk gen o ho Z
    (fun _ => 1) (fun _ _ _ _ => 1) ρ (fun _ => le_refl 1) (fun _ _ _ _ => le_refl 1)
    (fun x i j => by simpa only [one_mul] using hρ₀ (Z x) _ _)
    (by simpa only [one_mul] using hline)
  obtain ⟨sig, hT', hP', hM', hB'⟩ := H
  refine ⟨sig, hT', hP', ?_, ?_⟩
  · convert hM' using 2 with i
    rcases i with ⟨x, _ | m⟩ <;> (simp only [Sum.elim_inl, Sum.elim_inr, one_mul]) <;> rfl
  · convert hB' using 1
    · congr 1
      funext i
      rcases i with ⟨x, _ | m⟩ <;> (simp only [Sum.elim_inl, Sum.elim_inr, one_mul]) <;> rfl
    · simp only [one_mul]
      rfl

/-- **The summand without a residual minor.** When the contraction history uses
every fast pair (`q − |S| = 0`), both residual determinants are empty: every
planar residual `planar x` equals one, and the torus BBF summand is the sum over
the joint line images of `factor · (line x · planar x)`, absolutely convergent.
There are no marked images. -/
theorem torusFirstStep_projectedSummand_jointImages_empty {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    {q t : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (rowIx colIx : Fin q → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (U : Finset (Fin (2 * d))) (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory q S.toList.length) (hk0 : q - S.toList.length = 0)
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (ho : ∀ j, quotientHex (rgPeriodLattice T.basis) (o j) = out (gen j))
    (Z : (Fin S.toList.length → torusFirstStepModePeriodLattice T) ×
      (Fin t → torusFirstStepModePeriodLattice T) → Fin (r + 1) → rgPeriodLattice T.basis) :
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let C' : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i j => C (rowIx i) (colIx j)
    let Γm := torusFirstStepModePeriodLattice T
    let rowL (l : Fin S.toList.length) := rowIx ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm l))
    let colL (l : Fin S.toList.length) := colIx ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm l))
    let fast (γ : Fin S.toList.length → Γm) :=
      ∏ l, torusFirstStepProjectedFastImage T L M D y p hi 0 (rowL l) (colL l) (γ l)
    let ext (β : Fin t → Γm) :=
      ∏ j, torusFirstStepProjectedExternalImage T L M D y rB rW p hi 0 (slot j) (o j) (β j)
    let line (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) := fast x.1 * ext x.2
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let planar (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) :=
      ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex
        (Matrix.of fun i j => torusFirstStepPhasedPlanarCovariance L M D y p
          (fun v => (Z x v).val) (rowIx i) (colIx j)) s h).det
    let factor := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (gen j) 1))
    (∀ x, planar x = 1) ∧ Summable (fun x => ‖line x‖) ∧
      HasSum (fun x => factor * (line x * planar x))
        (torusFirstStepBBFCoordinateSummand a C' (fun j => e (slot j)) U S h gen) := by
  intro ST K C e C' Γm rowL colL fast ext line cube planar factor
  have hint (K : Matrix (Fin q) (Fin q) ℂ) :
      ∫ s in cube, (wickResidualMatrix S a.blackVertex a.whiteVertex K s h).det = 1 := by
    have hdet (s : S → ℝ) : (wickResidualMatrix S a.blackVertex a.whiteVertex K s h).det = 1 := by
      have : IsEmpty (Fin (q - S.toList.length)) := ⟨fun i => absurd i.2 (by omega)⟩
      exact Matrix.det_isEmpty
    simp only [hdet]
    simp [cube, Measure.real, Real.volume_Icc_pi]
  obtain ⟨-, hfast, -, hext, hline⟩ := torusFirstStep_projectedLines_hasSum F T hT L M D y
    hy0 hy1 hy2 rB rW out p hi hsmall 0 rowL colL slot gen o ho
  have hfast' : HasSum fast (contractionCovarianceProduct C' h) := by
    rw [torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
    exact hfast
  have hplanar (x : (Fin S.toList.length → Γm) × (Fin t → Γm)) : planar x = 1 := hint _
  refine ⟨hplanar, hline, ?_⟩
  have hprod := (hfast'.mul hext hline.of_norm).mul_left factor
  have hfun : (fun x => factor * (line x * planar x)) =
      fun x : (Fin S.toList.length → Γm) × (Fin t → Γm) => factor * (fast x.1 * ext x.2) := by
    funext x
    rw [hplanar x, mul_one]
  rw [hfun]
  convert hprod using 1
  unfold torusFirstStepBBFCoordinateSummand
  rw [hint]
  ring

/-- **The marked difference of two closing sums.** If one signed series has the
torus-closing sum `sT` and the exactly-closing sum `sP`, exact closing implies
closing modulo the periods, and the finite-size rate is dominated by the weights
on every marked term (closing modulo the periods but not exactly), then the rate
times `‖sT − sP‖` is at most the weighted mass. This is the bookkeeping of the
marked bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): only the marked terms differ,
and each pays the rate through its weight. -/
theorem torusFirstStep_markedDifference_le_of_weights {A I : Type*}
    (value : (Σ _ : A, I) → ℂ) (closedT closedP : I → Prop) (Wl : A → ℝ) (wt : A → I → ℝ)
    (rate : ℝ) (sT sP : ℂ) (hrate0 : 0 ≤ rate)
    (hT : HasSum (fun i => if closedT i.2 then value i else 0) sT)
    (hP : HasSum (fun i => if closedP i.2 then value i else 0) sP)
    (hPT : ∀ m, closedP m → closedT m)
    (hW1 : ∀ x m, 1 ≤ Wl x * wt x m)
    (hmass : Summable (fun i : Σ _ : A, I => Wl i.1 * wt i.1 i.2 * ‖value i‖))
    (hmark : ∀ x m, closedT m → ¬ closedP m → rate ≤ Wl x * wt x m) :
    rate * ‖sT - sP‖ ≤ ∑' i : Σ _ : A, I, Wl i.1 * wt i.1 i.2 * ‖value i‖ := by
  let mk (i : Σ _ : A, I) : ℂ := if closedT i.2 ∧ ¬ closedP i.2 then value i else 0
  have hdiff : HasSum mk (sT - sP) := by
    convert hT.sub hP using 1
    funext i
    by_cases h1 : closedT i.2 <;> by_cases h2 : closedP i.2
    · simp [mk, h1, h2]
    · simp [mk, h1, h2]
    · exact absurd (hPT _ h2) h1
    · simp [mk, h1, h2]
  have hnv : Summable (fun i : Σ _ : A, I => ‖value i‖) :=
    hmass.of_nonneg_of_le (fun _ => norm_nonneg _) fun i =>
      le_mul_of_one_le_left (norm_nonneg _) (hW1 i.1 i.2)
  have hmk : Summable (fun i => ‖mk i‖) :=
    hnv.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      by_cases h : closedT i.2 ∧ ¬ closedP i.2 <;> simp [mk, h]
  have hpt (i : Σ _ : A, I) : rate * ‖mk i‖ ≤ Wl i.1 * wt i.1 i.2 * ‖value i‖ := by
    by_cases h : closedT i.2 ∧ ¬ closedP i.2
    · simp only [mk, h]
      exact mul_le_mul_of_nonneg_right (hmark i.1 i.2 h.1 h.2) (norm_nonneg _)
    · simp only [mk, h, ite_false, norm_zero, mul_zero]
      exact mul_nonneg (zero_le_one.trans (hW1 i.1 i.2)) (norm_nonneg _)
  calc rate * ‖sT - sP‖ ≤ rate * ∑' i, ‖mk i‖ := by
        rw [← hdiff.tsum_eq]
        exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hmk) hrate0
    _ = ∑' i, rate * ‖mk i‖ := (tsum_mul_left).symm
    _ ≤ _ := (hmk.mul_left rate).tsum_le_tsum hpt hmass

end TiltedIsing.Impl.RG

/-! ## Statements (steps of the proof)

* `torusFirstStep_projectedSummand_jointImages` — source: the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] (lifted
  contraction tree, marked Gram identity on each contraction determinant). Lean: for
  one BBF summand with a nonempty residual (`k + 1 = q − |S|`) and ANY lift assignment
  `Z`, one signed series over (tree-line images) × (external-line images) × (minor
  images) whose torus-closing sum is the torus summand and whose exactly-closing sum
  is `factor · Σ_x line x · planar x`; weighted mass `≤ ‖factor‖ (Σ Wl‖line‖) Rres`.
  Quantifiers: data, then `Z, Wl, wgt, ρ` and their hypotheses, then `∃ residual`.
  Constants: `Rres = Rc^{k+1}Sc^{k+1} + Σ_{ij} Rc^k Sc^k ρ_{ij}`, `Rc, Sc` from the two
  Gram representations only (lift-independent). Premises: regular class (`hi`,
  `hsmall`), unit twists `y`, Gram representations (supplied by the node), line
  summability and weighted image rows (`hrow`); in the `_unit` corollary all are
  discharged except the Gram representations.
* `torusFirstStep_projectedSummand_jointImages_empty` — the case `q − |S| = 0`:
  no minor images; the torus summand is exactly `Σ_x factor · line x · planar x`,
  `planar x = 1`.
* `torusFirstStep_markedDifference_le_of_weights` — abstract bookkeeping of the
  marked bound (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]): `rate·‖sT − sP‖ ≤` weighted mass
  whenever `rate ≤ Wl·wt` on marked terms. The weights that satisfy this hypothesis
  (step (f)) are NOT constructed here.
-/
