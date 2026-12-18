-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularBound
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletWeightedTreeLift
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRowEnvelope
import Mathlib.Tactic

/-! # Summing the moving regular forest error over rooted spatial lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory
open scoped Classical

/-- The winding part of a regular moving BBF forest is normally summable
over lifts rooted in the given input cell. The remaining tree edges
keep the common periodized first-step envelope at the original input sites.
This is the lift sum before summing the input tuples and BBF histories
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingRegularForest_rootedResidualMass_le_of_matchedKernel_and_fastBounds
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
    let row i := rows ((contractionHistoryBlack h).get
      (Fin.cast (contractionHistoryBlack_length h).symm i))
    let col i := columns ((contractionHistoryWhite h).get
      (Fin.cast (contractionHistoryWhite_length h).symm i))
    (∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2)) →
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
    let c j := contractionResidualWhite h (finCongr hk j)
    let cube := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
    let det X := ∫ s in cube,
      (wickResidualMatrix S (fun i => (rows i).1) (fun j => (columns j).1) X s h).det
    let line Z i := entry Z 0
      ((contractionHistoryBlack h).get (Fin.cast (contractionHistoryBlack_length h).symm i))
      ((contractionHistoryWhite h).get (Fin.cast (contractionHistoryWhite_length h).symm i))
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
      let err (Z : RootedLift) := (∏ i, line Z.val i) * (det C - det (entry Z.val 0))
      let rowMass (i : Fin S.toList.length) :=
        ∑' γ : torusFirstStepModePeriodLattice T,
          let d := firstBalanceBlackCentre (patch (col i).1) (col i).2 -
            torusFirstStepModeCoordinates (-(patch (row i).1).white (row i).2) + γ.val
          firstIntegrationTreeSpatialWeight C₁.rowExponent d * D.envelope d
      Summable (fun Z => ‖err Z‖) ∧
        (∑' Z, ‖err Z‖) ≤
          ((C₀ * (2 / η ^ 2)) * Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
            ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))) *
          (∏ i, rowMass i) * ((∏ i, R i) * ∏ j, B j) := by
  intro Cg
  have hC₀ := hfast.column_pos
  have hForest := lastMode_movingRegularForest_residualIntegral_le_of_matchedKernel_and_fastBounds F hfast
  intro a ha haa Ξ _ A T hT m n t P p u v patch hB hW hb hw V hchart hmem cut y hy₀ hy₁ hy₂
    z hbare ι C₁ D a₁ hweights hkernel hExponent q k rows columns S hS h hk row col hends ST K C entry
    c cube det line root j₀ cells x hcell hx c₀ η hc₀ hη hcount R B RootedLift err rowMass
  let b i := fun j => (patch i).black j
  let w i := fun j => (patch i).white j
  let b₀ i := firstBalanceBlackCentre (patch i)
  let w₀ i := fun j => torusFirstStepModeCoordinates (-w i j)
  let wt := firstIntegrationSpatialWeight (2 * a)
  let mass i (γ : torusFirstStepModePeriodLattice T) :=
    wt (b₀ (col i).1 (col i).2 - w₀ (row i).1 (row i).2 + γ.val) *
      ‖∑ l, K (col i).1 l (col i).2 * lastMode_movingFastPairImage T F z y
        (b (col i).1 l) (w (row i).1 (row i).2) γ‖
  have hmass (i : Fin S.toList.length) : Summable (mass i) ∧ (∑' γ, mass i γ) ≤ rowMass i := by
    have hrow := lastMode_movingSelectedColumn_weightedMass_le_of_familyEnvelope T
      (u (col i).1) (v (col i).1) (P (col i).1) (patch (col i).1) (hB _) (hW _)
      D a₁ F z hkernel y hy₀ hy₁ hy₂ (col i).2 (w (row i).1 (row i).2)
      (V _ _) (hchart _ _) (hmem _ _) (2 * a) hExponent
    simp only [hweights] at hrow
    exact hrow
  let length i (Z : RootedLift) :=
    (b₀ (col i).1 (col i).2 - torusFirstStepModeCoordinates (Z.val (col i).1).val) -
      (w₀ (row i).1 (row i).2 - torusFirstStepModeCoordinates (Z.val (row i).1).val)
  let E (Z : RootedLift) := ∏ i, wt (length i Z) * ‖line Z.val i‖
  obtain ⟨hE, hsum⟩ := lastMode_movingSelectedTreeLines_weightedMass_le_of_rootCell K F z y
    b w b₀ w₀ rows columns S hS h root cells x hcell hx wt (fun _ => Real.exp_nonneg _) hends
    rowMass (fun i => (hmass i).1) (fun i => (hmass i).2)
  let rate := (C₀ * (2 / η ^ 2)) *
    Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
      ∏ i, Real.exp ((2 * a + η) * (rgPlanarPatternSize (p i) : ℝ))
  let G := (∏ i, R i) * ∏ j, B j
  have hG : 0 ≤ G := by
    apply mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.prod_nonneg fun i _ => ?_)
    dsimp only [B]
    split
    · exact zero_le_one
    · exact zero_le_one.trans (le_max_left _ _)
  have hC : 0 ≤ rate * G := by
    have hr : 0 ≤ rate := by dsimp only [rate]; positivity
    exact mul_nonneg hr hG
  have hwt (d : HexCoord) : wt d = Real.exp (2 * a * Real.sqrt ‖jetShellSite d‖) := by
    unfold wt firstIntegrationSpatialWeight
    simp [jetShellSite, Complex.norm_def, Complex.normSq_apply, momentumNorm, pow_two]
  have hpoint (Z : RootedLift) : ‖err Z‖ ≤ (rate * G) * E Z := by
    have h := hForest a ha haa A hT P p u v patch hB hW hb hw V hchart hmem
      cut y hy₀ hy₁ hy₂ z hbare D a₁ hweights hkernel Z.val rows columns S hS h hk hends root j₀
      c₀ η hc₀ hη hcount
    change ‖err Z‖ ≤ rate * (∏ i,
      Real.exp (2 * a * Real.sqrt ‖jetShellSite (length i Z)‖) * ‖line Z.val i‖) * G at h
    simp only [← hwt] at h
    exact h.trans_eq (by dsimp only [E]; ring)
  have hmajor : Summable (fun Z => (rate * G) * E Z) := hE.mul_left _
  have he := hmajor.of_nonneg_of_le (fun Z => norm_nonneg (err Z)) hpoint
  refine ⟨he, (he.tsum_le_tsum hpoint hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by ring)

end TiltedIsing.Impl.Transfer
