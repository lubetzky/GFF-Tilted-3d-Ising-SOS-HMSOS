-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingPlaneFourier

/-! # Splicing the exact ordinary receiving table into the next raw state -/

public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- Replace the prepared ordinary sector by the grouped native table
and carry the actual generated positive-source sectors in raw form.
The correction is inverted at the same divisor as preparation. -/
theorem packet9RouteB_exists_splicedState_of_divisor_ne_zero
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (V W : SelectedPlaneWords)
    (hz : nativeDivisor D g j ≠ 0) :
    ∃ T : SelectedPlaneWords,
      (∀ f β col, prepared D g j T f 0 β col = V f 0 β col) ∧
      ∀ f n (hn : 0 < n) β col,
        T f n β col = W f n β col ∧
        prepared D g j T f n β col = prepared D g j W f n β col := by
  let K := selectedP180KineticSubtraction D g j
  let ζ := nativeDivisor D g j
  let T : SelectedPlaneWords := fun f n =>
    match n with
    | 0 => fun β col => ζ ^ (f/2) • (V f 0 β col - K f 0 β col)
    | n+1 => W f (n+1)
  refine ⟨T,?_,?_⟩
  · intro f β col
    have hPrep : prepared D g j T f 0 β col =
        ζ⁻¹ ^ (f/2) • T f 0 β col + K f 0 β col := by
      simp [K, ζ, selectedP180KineticSubtraction, prepared, nativeDivisor_eq_one_add_stepRatio,
        sub_eq_add_neg]
    rw [hPrep]
    change ζ⁻¹ ^ (f/2) • (ζ ^ (f/2) • (V f 0 β col - K f 0 β col)) + K f 0 β col = _
    rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hz, one_pow, one_smul, sub_add_cancel]
  · intro f n hn β col
    cases n with
    | zero => omega
    | succ n => exact ⟨rfl,rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
