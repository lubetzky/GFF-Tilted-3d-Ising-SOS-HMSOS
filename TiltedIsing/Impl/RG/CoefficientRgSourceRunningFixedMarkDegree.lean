-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkChannel
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Fixed physical source tuples at a sampled outgoing degree -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal NNReal

/-- In a marked child the budget sums the entire field word at the specified
physical tuple. Tuples with different separations have separate budgets. -/
@[expose] def SourceRGRunningFixedMarkBudget [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ) : Prop :=
  ∀ f m (e : Fin m → CoefficientRgEdge), 2 ≤ f → m ≠ 0 →
    let row := sourceRGMixedRunningFixedMarkRow D g H V w j κ
      (f := f) (fun _ => True) e
    Summable row ∧ ∑' z, row z ≤ (f.factorial : ℝ) * B f m e

/-- The translate fibre in a child channel has the mass of the same fixed
tuple. An empty allocation instead uses the sampled ordinary degree mass
at a field pivot. -/
theorem sourceRGRunningFixedMarkChildMass_le_of_fixedMarkBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {f m : ℕ} (degree : ℕ) (hf : f = degree + 2) (pivot : Fin f)
    (mask : (Fin f → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (E : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x) 0) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B →
    let I := {z : Fin f → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)
    let eligible : Set I := {z | ∃ t : ℤ × ℤ,
      ∀ k, z.2 k = selectedPatchFourierCoord (e k).1 + t}
    let W := eligible.indicator
      (sourceRGMixedRunningRootedRow D g H V w j κ pivot mask (fun k => (e k).2))
    Summable W ∧ ∑' z, W z ≤ (f.factorial : ℝ) * (if m = 0 then
      ((sourceRGSourceFreeInput D g H V j).maskedDegreeNorm κ (infraredScale D.shell j)
        degree (fun α => mask (fun k => α (Fin.cast hf k)))).toReal
      else (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e z) /
        (f.factorial : ℝ)) := by
  intro w hAnalytic hB I eligible W
  by_cases hm : m = 0
  · subst m
    subst f
    let P := {z : Fin (degree + 2) → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0}
    let E : I ≃ P := Equiv.prodUnique _ _
    have hW : W = fun z =>
        let α := fun k => ((E z).val k).1
        let x := fun k => ((E z).val k).2
        let s := infraredScale D.shell j
        ‖(s : ℂ) ^ jetWordOrder α * sourceRGMixedRunningChild D g H V w j mask α x
          (Fin.elim0 : Fin 0 → CoefficientRgEdge)‖ *
            Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range fun k => rgIntegerDisplacement (x k)))) := by
      funext z
      have he : z ∈ eligible := ⟨0, fun k => k.elim0⟩
      simp only [W, Set.indicator_of_mem he, sourceRGMixedRunningRootedRow, Set.range_eq_empty, Set.union_empty]
      rw [show (fun k : Fin 0 => (selectedPatchFourierCoord (z.2 k), (e k).2)) =
        (Fin.elim0 : Fin 0 → CoefficientRgEdge) from Subsingleton.elim _ _]
      rfl
    rw [hW]
    have h := sourceRGMixedRunningChild_empty_mass_le_of_finiteAt D g H V w j degree
      pivot mask hκ hρ hU
    exact ⟨E.summable_iff.mpr h.1, (E.tsum_eq _).trans_le (by
      simpa only [ite_true, Fin.cast_eq_self] using h.2)⟩
  · let row := sourceRGMixedRunningFixedMarkRow D g H V w j κ mask e
    let all := sourceRGMixedRunningFixedMarkRow D g H V w j κ (f := f) (fun _ => True) e
    have hle (z) : 0 ≤ row z ∧ row z ≤ all z := by
      dsimp only [row, all, sourceRGMixedRunningFixedMarkRow, sourceRGMixedRunningChild]
      simp only [ite_true]
      split_ifs
      · exact ⟨by positivity, le_rfl⟩
      · simp only [mul_zero, norm_zero, zero_mul]
        exact ⟨le_rfl, by positivity⟩
    have h := hB f m e (by omega) hm
    have hr := h.1.of_nonneg_of_le (fun z => (hle z).1) (fun z => (hle z).2)
    let pin : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have he := sourceRGMixedRunningRootedRow_offsetFiber_of_fixedMarks
      Q Kf L M sites y D g H V j κ pivot pin mask e hAnalytic
    change (Summable W ↔ Summable row) ∧ (∑' z, W z) = ∑' z, row z at he
    rw [he.1, he.2, ite_eq_right hm, mul_div_cancel₀ _ (by positivity : (f.factorial : ℝ) ≠ 0)]
    exact ⟨hr, le_rfl⟩

/-- The common marked first integration supplies the fixed-tuple budget
at the initial shell. Only degrees with at least two fermions are
required by the sampled field recursion. -/
theorem sourceRGRunningFixedMarkBudget_zero_of_markedNorm
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} [TopologicalSpace ι] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (a c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hscale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a.val)
    (hs₁ : infraredScale D.shell 0 ≤ 1) :
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let B := firstBulkSourceMarkedNorm w a c σ
    B < ⊤ →
    SourceRGRunningFixedMarkBudget D g H V w 0 κ
      (fun f m _ => sourceRGInitialMarkedChildBudget c σ B f m / (f.factorial : ℝ)) := by
  intro w B hB f m e hf hm
  let pivot : Fin f := ⟨0, by omega⟩
  let pin : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have h := sourceRGMixedRunningFixedMarkRow_zero_sum_le_of_markedNorm
    Q Kf L M sites y D g H V a c σ hσ hκ hscale hs₁ pivot pin (fun _ => True) e hB
  simpa only [mul_div_cancel₀ _ (by positivity : (f.factorial : ℝ) ≠ 0)] using h

end TiltedIsing.Impl.RG

end
