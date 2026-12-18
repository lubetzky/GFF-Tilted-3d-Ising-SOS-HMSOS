-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedForest
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRootedForest
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv

/-! # Winding estimate for a signed moving vacuum forest -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann MeasureTheory
open scoped Classical

/-- Compare a signed moving BBF term with its rooted principal terms.
For a nonempty residual, the winding estimate controls the difference
with the common quotient row masses and the size reserve of the inputs.
The Wick ordering and contraction-history signs have norm one
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingRegularForest_signedDefect_le_of_matchedKernel_and_fastBounds
    (F : DressedDispersionSourceFastFamily) {a₀ C₀ Cfast : ℝ}
    (hfast : LastModeMovingFastBounds F a₀ C₀ Cfast) :
    let Cg := 3 * (Cfast + 1)
    ∀ a : ℝ, 0 < a → a ≤ a₀ →
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      {T : RGTorusShape}, T ∈ A.tori →
    ∀ {m : ℕ} {n t : Fin (m + 1) → ℕ}
      (P : Fin (m + 1) → RGTorusPattern T) (p : Fin (m + 1) → RGPlanarPattern)
      (u v : Fin (m + 1) → ℝ)
      (patch : ∀ i, SelectedPatchSupport (n i) (t i))
      (hB : ∀ i, Set.range (patch i).black = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).black)
      (hW : ∀ i, Set.range (patch i).white = (torusEntropyPatches_cutOpenSelectedPattern T (u i) (v i) (P i)).white),
      (∀ i j, (blackVertex ((patch i).black j)) ∈ rgPlanarPatternSupportFinset (p i)) →
      (∀ i j, (whiteVertex ((patch i).white j)) ∈ rgPlanarPatternSupportFinset (p i)) →
    ∀ (V : (i : Fin (m + 1)) → Fin (n i) → Finset HexCoord),
      (∀ i j, Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V i j : Set HexCoord) ∪ ((V i j).biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord))) →
      (∀ i j h, (patch i).patch j = some h →
        ∀ l, (patch i).patch l = some h → (patch i).black l ∈ V i j ∧ (patch i).white l ∈ V i j) →
    ∀ (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (sourceFastSetup F z).mu = kasteleynSymbol cut.cutoff.weights →
    ∀ {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁) (a₁ : ι),
      D.weights = cut.cutoff.weights →
      (∀ x, D.covariance.kernel a₁ x = dressedSourceFastSpatialMatrixElement F z x) →
      2 * a ≤ C₁.rowExponent →
    ∀ {q k : ℕ} (rows columns : Fin q → Σ i, Fin (n i))
      (S : Finset (ForestPair (Fin (m + 1)))) (_ : S ∈ wickSpanningTrees)
      (h : ContractionHistory q S.toList.length) (hk : k + 1 = q - S.toList.length),
    ∀ {d : ℕ} (word : GaussianOccurrenceFamily (Fin (m + 1)) (q + q + 0)),
    (∀ i, (rows i).1 = word.blackVertex i) →
    (∀ j, (columns j).1 = word.whiteVertex j) →
    ContractionHistoryCompatible S.toList word.blackVertex word.whiteVertex h →
    let ST i := torusEntropyPatches_quotientPatchSupport T (u i) (v i) (P i) (patch i) (hB i) (hW i)
    let K i := rgTorusPatchMatrix (ST i) (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let C := (torusFirstTreesSelectedCovariance K
      (witnessMovingPhysicalPatchCovariance ST F z y)).submatrix
      ((firstTreePatchEnum n).symm ∘ rows) ((firstTreePatchEnum n).symm ∘ columns)
    let entry (Z : Fin (m + 1) → rgPeriodLattice T.basis)
        (γ : torusFirstStepModePeriodLattice T) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ l, K (columns j).1 l (columns j).2 *
        lastMode_movingFastPairImage T F z y
          ((patch (columns j).1).black l + (Z (columns j).1).val)
          ((patch (rows i).1).white (rows i).2 + (Z (rows i).1).val) γ
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    let c j := contractionResidualWhite h (finCongr hk j)
    ∀ (root : Fin (m + 1)) (j₀ : Fin (n root)) (cells : Finset HexCoord) (x : HexCoord),
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) (cells : Set HexCoord) →
      QuotientAddGroup.mk' (rgPeriodLattice T.basis) x ∈
        cells.image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) →
    ∀ (c₀ η : ℝ), 0 < c₀ → 0 < η →
      (k + 1 : ℝ) ≤ ∑ i, (rgPlanarPatternSize (p i) : ℝ) →
      let R : Fin (k + 1) → ℝ := fun _ => Real.sqrt (1 + c₀ ^ 2)
      let B (j : Fin (k + 1)) :=
        if (patch (columns (c j)).1).IsWhiteInterior (columns (c j)).2 then 1
        else max 1 (max (3 * C₁.ordinaryMass) Cg / c₀)
      let RootedLift := {Z : Fin (m + 1) → rgPeriodLattice T.basis //
        x ∈ @Finset.image HexCoord HexCoord (fun a b => Classical.propDecidable (a = b))
          (fun v => v + (Z root).val) cells}
      let planar (Z : RootedLift) :=
        torusFirstStepBBFCoordinateSummand (d := d) word (entry Z.val 0) Fin.elim0 ∅ S h Fin.elim0
      let torus := torusFirstStepBBFCoordinateSummand (d := d) word C Fin.elim0 ∅ S h Fin.elim0
      let rowMass (i : Fin S.toList.length) :=
        ∑' γ : torusFirstStepModePeriodLattice T,
          let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
            torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
          firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
      Summable planar ∧
        ‖torus - ∑' Z, planar Z‖ ≤
          ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
            ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))) *
          (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hbound := lastMode_movingRegularForest_rootedResidualMass_le_of_matchedKernel_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT m n t P p u v patch hB hW hb hw V hchart hmem cut y
    hy₀ hy₁ hy₂ z hbare ι C₁ D a₁ hweights hkernel hExponent q k rows columns S hS h hk
    d word hr hc hcompat ST K C entry row col c root j₀ cells x hcell hx c₀ η hc₀ hη hcount
    R B RootedLift planar torus rowMass
  have hends (i : Fin S.toList.length) :
      s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2) := by
    simpa only [row, col, hr, hc] using
      contractionHistoryCompatible_get S.toList word.blackVertex word.whiteVertex h hcompat i
  obtain ⟨hs, hmass⟩ := hbound a ha haa A hT P p u v patch hB hW hb hw V hchart hmem cut y
    hy₀ hy₁ hy₂ z hbare D a₁ hweights hkernel hExponent rows columns S hS h hk hends
    root j₀ cells x hcell hx c₀ η hc₀ hη hcount
  let det M := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S word.blackVertex word.whiteVertex M s h).det
  let err (Z : RootedLift) := contractionCovarianceProduct (entry Z.val 0) h *
    (det C - det (entry Z.val 0))
  have herr (Z : RootedLift) : err Z = (∏ i, entry Z.val 0
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))) *
      ((∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) C s h).det) -
        (∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
          (wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) (entry Z.val 0) s h).det)) := by
    simp only [err, det, hr, hc, torusFirstStep_contractionCovarianceProduct_eq_selectedLines]
  have hsum : Summable (fun Z : RootedLift => ‖err Z‖) := by
    simp only [herr]
    exact hs
  obtain ⟨hp, hdiff, _⟩ :=
    lastMode_movingVacuum_signedForest_defect_of_residualMass (d := d) ST K F z y
      (fun i => (patch i).black) (fun i => (patch i).white) (fun _ _ => rfl) (fun _ _ => rfl)
      rows columns word hr hc S hS h hcompat root cells x hcell hx (fun _ => hsum)
  have hnorm (ε : ℤˣ) : ‖(ε : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or ε with e | e <;> simp [e]
  obtain ⟨ε, hε⟩ := word.wickSign_is_unit_sign
  refine ⟨hp, ?_⟩
  change torus - (∑' Z, planar Z) = _ * (∑' Z, err Z) at hdiff
  rw [hdiff, norm_mul, norm_mul, hε, hnorm, hnorm, one_mul, one_mul]
  exact (norm_tsum_le_tsum_norm hsum).trans (by simpa only [herr] using hmass)

end TiltedIsing.Impl.Transfer
