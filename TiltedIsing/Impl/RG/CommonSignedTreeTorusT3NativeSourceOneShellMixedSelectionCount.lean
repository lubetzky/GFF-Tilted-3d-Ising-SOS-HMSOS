-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedColorPartition
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFPositiveMass

import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedChartCount
import Mathlib.Tactic

/-! # Counting the selected mixed comparison at a fixed degree vector -/

public section

open Classical
namespace TiltedIsing.Impl.RG

/-- A common finite-size factor survives the entire selection and colour
sum, with the actual planar degree masses of both kinds of children. -/
theorem sourcedMixedSelection_sum_norm_le_of_selected_bounds
    {p : Fin 2 → ℝ × ℝ} {V₀ : Type*} [SeminormedAddCommGroup V₀] {r : ℕ}
    (d : Fin (r + 1) → ℕ) (m : Fin (r + 1) → ℕ)
    (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (V : Fin (r + 1) → JetKernel p) (F : Fin (r + 1) → PlanarSourcedJetRows)
    (κ ρ s α δ Λ w : ℝ) (hα : 0 ≤ α) (hδ : 0 ≤ δ) (hΛ : 0 ≤ Λ) (hw : 0 ≤ w) :
    let E := Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))
    let M (i : Fin (r + 1)) := sourcedMixedPlanarColorMass (e i) (V i) (F i) κ ρ s (d i)
    ∀ (term : (b : {b // b ∈ E}) → (S : JetKernelOneStepSelections (fun i => d i + 2) b.val) →
      JetKernelOneStepColorFiber d b.val S → V₀),
    (∀ b S a, ‖term b S a‖ ≤ w *
      ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - b.val i)) : ℝ) *
        (∏ i, α ^ (b.val i) * δ ^ (d i + 2 - b.val i)) * ∏ i, M i (a.val i))) →
    (∑ b, ∑ S, ∑ a, ‖term b S a‖) ≤
      w * (jetKernelOneStepCountedBranching (fun i => d i + 2) α δ Λ *
        ∏ i, ∑ a, M i a) := by
  intro E M term hterm
  exact finiteVolumeBBF_selection_defect_sum_le_of_datum_bounds E (fun _ h => h)
    (fun i => Finset.sum_nonneg (fun a _ => sourcedMixedPlanarColorMass_nonneg
      (e i) (V i) (F i) κ ρ s (d i) a))
    (fun b S => JetKernelOneStepColorFiber d b.val S)
    (fun _ _ a i => M i (a.val i))
    (fun b S => sourcedMixedPlanarColorMass_product_le d b.val S m e V F κ ρ s)
    w α δ hw hα hδ hΛ term
    (fun b S a => by simpa only [Nat.add_sub_cancel] using hterm b S a)

private theorem selectedFactor_cancel (fac f u g m l W B : ℝ) (hf : f ≠ 0) :
    (4 / fac * u / f) * (W * (g * ((f * m) * l)) + B * (g * ((f * m) * l))) =
      (W + B) * ((4 * l / fac) * g * u * m) := by
  field_simp [hf]
  <;> ring

/-- The physical residual and shift estimates use occurrence factorials.
Cancelling them leaves precisely the field powers and colour masses
consumed by the branching count. -/
theorem JetKernelOneStepColorDatum.mixedScoreFactor_eq
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (α δ Λ W B : ℝ)
    (M N : Fin (r + 1) → ℝ)
    (hN : ∀ i, N i = (d.family.words i).length.factorial * M i) :
    let count := (Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
      Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
        Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ)
    let total := count * ((∏ i, N i) * Λ ^ r)
    (4 / ((r + 1).factorial : ℝ) * α ^ d.external * δ ^ (2 * d.pairs) /
      ∏ i, ((d.family.words i).length.factorial : ℝ)) * (W * total + B * total) =
      (W + B) * ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d.degree i + 2 - d.retained i)) : ℝ) *
        (∏ i, α ^ (d.retained i) * δ ^ (d.degree i + 2 - d.retained i)) * ∏ i, M i) := by
  intro count total
  have hp : (∏ i, N i) =
      (∏ i, ((d.family.words i).length.factorial : ℝ)) * ∏ i, M i := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => hN i)
  have hd : (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
      Sum.elim d.family.blackVertex d.family.whiteVertex j = v}) =
      fun i => d.degree i + 2 - d.retained i := funext d.capacity
  have hcount : count = (Nat.card (JetKernelOneStepAssignedWickTrees
      (fun i => d.degree i + 2 - d.retained i)) : ℝ) := by
    dsimp only [count]
    rw [hd]
  have hfac : (0 : ℝ) < ∏ i, ((d.family.words i).length.factorial : ℝ) :=
    Finset.prod_pos (fun _ _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
  dsimp only [total]
  rw [hp, ← hcount, mul_assoc (4 / ((r + 1).factorial : ℝ)), d.fieldCosts_eq]
  exact selectedFactor_cancel _ _ _ _ _ _ _ _ hfac.ne'

end TiltedIsing.Impl.RG
