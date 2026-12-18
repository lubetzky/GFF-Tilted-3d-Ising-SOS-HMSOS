-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedHaarPin
public import TiltedIsing.Impl.RG.SelectedFiniteWindowWickDensity
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOccurrenceTest
import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import Mathlib.Tactic

/-! # The marked retained-subset cumulant in the finite-window position rows -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem testedHistory_integrable {r q n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (μ : VectorMeasure Y ℂ) [IsFiniteMeasure μ.variation]
    (χ ψ : Fin q → Bool) (d e : Fin q → List (Fin 2))
    (b v : Y → Fin q → ℝ × ℝ) (hb : Measurable b) (hv : Measurable v)
    (τ : Y → ℂ) (hτ : Measurable τ) (B : ℝ) (hB : ∀ y, ‖τ y‖ ≤ B) :
    μ.Integrable (fun y => τ y * nativePositionHistoryDensity A
      ((selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance χ ψ (b y) (v y) d e)
      H.1.val H.2.val) := by
  obtain ⟨hc, K, hK, hMem⟩ := selectedTorusGeometryAtRatio_covariance_continuous_bounded
    w.D w.L (zAt w g j) j χ ψ d e
  have hd := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hF := hτ.mul ((hd.comp hc).measurable.comp (hb.prodMk hv))
  apply Integrable.of_bound hF.aestronglyMeasurable (max 0 B * max 0 C)
  exact .of_forall fun y => by
    simp only [Pi.mul_apply, Function.comp_apply, norm_mul]
    exact mul_le_mul ((hB y).trans (le_max_right _ _)) ((hC _ (hMem (b y, v y))).trans
      (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)

/-- A balanced retained subset of a tuple has the signed positioned
history readout on a transfer-conserving receiving coordinate. All
source modes remain in their assigned vertices and original order. -/
theorem packet8_finiteWindowRetainedSubset_transferCoord_eq_historySum
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r t m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i))) (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (keep : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (p : Fin m → ℤ × ℤ) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
    let V (y : Y) (i : Fin (r+1)) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c w.L T a (β i l) (dir i l) (y i (.inl l))
    let P (y : Y) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => if l ∈ S i then (0, phiGen (V y i l))
        else (nativeOrdinaryFastJet c w.L T a (β i l) (dir i l) (y i (.inl l)), 0))
    let out (l : Fin n) := pick (.inr (.inr l))
    let χ (l : Fin q) := (β (pick (.inl l)).1 (pick (.inl l)).2).1
    let ψ (l : Fin q) := (β (pick (.inr (.inl l))).1 (pick (.inr (.inl l))).2).1
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let τ (x : (Fin n ⊕ Fin m) → ℝ × ℝ) :=
      nativeOrdinaryLabelledRetainedRead c w.L T a ((basis _).coord u)
        (fun l => β (out l).1 (out l).2) (fun l => dir (out l).1 (out l).2) (x ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (p l))⁻¹
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (p l)) →
    ∀ anchor : Fin n ⊕ Fin m,
    (∫ᵛ y, (∏ l, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2)) (p l))⁻¹) *
        (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y)))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
        (fun i => referenceUV_restoreCoefficient T (U i))]) =
      (T : ℂ)^2 * ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        ∫ᵛ x, τ x ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativePositionPlacedHistoryRow G A pick H 0 χ ψ dirs keep anchor U 1] := by
  classical
  intro R q n A pick c T a C E dir Y V P out χ ψ G τ h anchor
  let wpos (y : Y) (l : Fin n ⊕ Fin m) :=
    Sum.elim (fun l => y (out l).1 (.inl (out l).2))
      (fun l => y (keep l).1 (.inr (keep l).2)) l
  let b (i : Fin q) := pick (.inl i)
  let e (i : Fin q) := pick (.inr (.inl i))
  let B (y : Y) := (fun i => y (b i).1 (.inl (b i).2))
  let W (y : Y) := (fun i => y (e i).1 (.inl (e i).2))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let d' (i : Fin q) := dirs (e i).1 (e i).2
  let cov (y : Y) := G.covariance χ ψ (B y) (W y) d d'
  let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
  let I := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
  let F (H : I) (y : Y) := τ (wpos y) * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
  have heq (y : Y) :
      (∏ l, (finiteWindowTransferCharacter T (y (keep l).1 (.inr (keep l).2)) (p l))⁻¹) *
        (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y))) =
        ∑ H : I, F H y := by
    let y' (i : Fin (r+1)) := Sum.elim (fun l => y i (.inl l)) Fin.elim0
    have hh := packet8_finiteWindowRetainedSubset_eq_wickDensities w g j hf β dirs S k hk hS hb y'
    dsimp only at hh
    have hh' : gaussianCovarianceJointCumulant (Matrix.diagonal C) (P y) =
        (∑ H : I, nativePositionHistoryDensity A (cov y) H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V y (out l).1 (out l).2)) := hh
    rw [hh', map_smul, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    have hW : phiEmbed (ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V y (out l).1 (out l).2))) =
        ExteriorAlgebra.ιMulti ℂ n (fun l => V y (out l).1 (out l).2) := by
      simp only [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext l
      exact labelled_phiEmbedGen_occurrenceJet c w.L T a (β (out l).1 (out l).2)
        (dir (out l).1 (out l).2) (y (out l).1 (.inl (out l).2))
    rw [hW]
    refine Finset.sum_congr rfl fun H _ => ?_
    unfold F τ nativeOrdinaryLabelledRetainedRead
    change _ = _ * nativePositionHistoryDensity A (cov y) H.1.val H.2.val
    ac_rfl
  let finiteIn (i : Fin (r+1)) : IsFiniteMeasure (referenceUV_restoreCoefficient T (U i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  have hF (H : I) : μ.Integrable (F H) := by
    obtain ⟨hTst, B₀, hB₀⟩ := finiteWindowTransferTest_measurable_bounded c w.L T a u
      (fun l => β (out l).1 (out l).2) (fun l => dir (out l).1 (out l).2) p
    have hB : Measurable B := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (b l).1)
    have hW : Measurable W := Measurable.of_eval fun l =>
      (measurable_pi_apply _).comp (measurable_pi_apply (e l).1)
    have hX : Measurable wpos := by
      apply Measurable.of_eval
      intro l
      cases l with
      | inl l => exact (measurable_pi_apply _).comp (measurable_pi_apply (out l).1)
      | inr l => exact (measurable_pi_apply _).comp (measurable_pi_apply (keep l).1)
    exact testedHistory_integrable w g j A H μ χ ψ d d' B W hB hW (τ ∘ wpos) (hTst.comp hX)
      B₀ (fun y => hB₀ (wpos y))
  simp_rw [heq]
  change (∫ᵛ y, (∑ H : I, F H y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hF H), Finset.mul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  exact packet8_finiteWindowRetainedHistory_transferCoord_eq_placed hf w g j A pick H 0
    χ ψ dirs keep anchor U u (fun l => β (out l).1 (out l).2)
    (fun l => dir (out l).1 (out l).2) p h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
