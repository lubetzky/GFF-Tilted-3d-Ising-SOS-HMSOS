-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceFlowMemory
import Mathlib.Tactic

/-! # Source memory with a free remainder trajectory -/

public section

namespace TiltedIsing.Impl.RG.SourceFlowBlocks

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The interaction factor may come from the injection of a local endpoint
into the remainder. The final local readout may then include single-child
contractions, at bounded cost (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem memory_le_of_small_injection (S : SourceFlowBlocks E X)
    {C d r : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hr : 0 < r)
    (hα : ∀ j, ‖S.α j‖ ≤ C * d) (hb : ∀ j, ‖S.b j‖ ≤ C)
    (hc : ∀ j, ‖S.c j‖ ≤ C * d) (ht : ∀ j, ‖S.t j‖ ≤ r)
    (j k : ℕ) (hkj : k ≤ j) :
    ‖S.memory j k‖ ≤ max C (C ^ 2 / r) * d * r ^ (j - k) := by
  rcases lt_or_eq_of_le hkj with hlt | rfl
  · rw [memory, ite_eq_left hlt]
    have he : j - k = j - (k + 1) + 1 := by omega
    have hP := sourceFlowPropagator_norm_le S.t hr.le ht (k + 1) (j - (k + 1))
    calc
      _ ≤ ‖S.b j‖ * (‖sourceFlowPropagator S.t (k + 1) (j - (k + 1))‖ * ‖S.c k‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ C * (r ^ (j - (k + 1)) * (C * d)) :=
        mul_le_mul (hb j) (mul_le_mul hP (hc k) (norm_nonneg _) (pow_nonneg hr.le _))
          (by positivity) hC
      _ = C ^ 2 / r * d * r ^ (j - k) := by
        have hpow : r ^ (j - k) = r ^ (j - (k + 1)) * r := by rw [he, pow_succ]
        rw [hpow]
        field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · simp only [memory, lt_self_iff_false, ite_false, Nat.sub_self, pow_zero, mul_one]
    exact (hα k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)

/-- Compare the propagated initial remainder with its free trajectory.
Its initial interaction part and the difference of the two evolutions
cost one interaction factor. The final readout of the free trajectory
also costs one factor, since free propagation of the quadratic remainder
has zero local jet (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem forcing_le_of_free_trajectory (S : SourceFlowBlocks E X)
    {C d r R : ℝ} (hC : 0 ≤ C) (hd : 0 ≤ d) (hr : 0 ≤ r) (hR : r < R)
    (hb : ∀ j, ‖S.b j‖ ≤ C) (ht : ∀ j, ‖S.t j‖ ≤ r)
    (ρ₀ : X) (free : ℕ → X) (hinit : ‖ρ₀ - free 0‖ ≤ C * d)
    (hdefect : ∀ j, ‖S.t j (free j) - free (j + 1)‖ ≤ C * d * r ^ j)
    (hfree : ∀ j, ‖S.b j (free j)‖ ≤ C * d * r ^ j)
    (j : ℕ) :
    ‖S.forcing ρ₀ j‖ ≤ (C * (C + C / (R - r)) + C) * d * R ^ j := by
  let M := C + C / (R - r)
  have hRM : 0 < R - r := sub_pos.mpr hR
  have hM₁ : C ≤ M := le_add_of_nonneg_right (div_nonneg hC hRM.le)
  have hM : 0 ≤ M := hC.trans hM₁
  have hMR : C ≤ M * (R - r) := by
    dsimp only [M]
    rw [add_mul, div_mul_cancel₀ _ hRM.ne']
    exact le_add_of_nonneg_left (mul_nonneg hC hRM.le)
  have hpow (i : ℕ) : r ^ i ≤ R ^ i := pow_le_pow_left₀ hr hR.le _
  let err i := sourceFlowPropagator S.t 0 i ρ₀ - free i
  have herr (i : ℕ) : ‖err i‖ ≤ M * d * R ^ i := by
    induction i with
    | zero =>
      simpa [err, sourceFlowPropagator] using hinit.trans (mul_le_mul_of_nonneg_right hM₁ hd)
    | succ i ih =>
      have he : err (i + 1) = S.t i (err i) + (S.t i (free i) - free (i + 1)) := by
        simp only [err, sourceFlowPropagator_succ, zero_add, ContinuousLinearMap.comp_apply, map_sub]
        abel
      rw [he]
      calc
        _ ≤ ‖S.t i (err i)‖ + ‖S.t i (free i) - free (i + 1)‖ := norm_add_le _ _
        _ ≤ r * (M * d * R ^ i) + C * d * r ^ i :=
          add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul (ht i) ih (norm_nonneg _) hr)) (hdefect i)
        _ ≤ r * (M * d * R ^ i) + (M * (R - r)) * d * R ^ i :=
          add_le_add le_rfl
            (mul_le_mul (mul_le_mul_of_nonneg_right hMR hd) (hpow i)
              (pow_nonneg hr _) (by positivity))
        _ = _ := by rw [pow_succ]; ring
  have he : S.forcing ρ₀ j = S.b j (err j) + S.b j (free j) := by
    simp [forcing, err, map_sub]
  rw [he]
  calc
    _ ≤ ‖S.b j (err j)‖ + ‖S.b j (free j)‖ := norm_add_le _ _
    _ ≤ C * (M * d * R ^ j) + C * d * r ^ j :=
      add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hb j) (herr j) (norm_nonneg _) hC)) (hfree j)
    _ ≤ C * (M * d * R ^ j) + C * d * R ^ j :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpow j) (mul_nonneg hC hd))
    _ = _ := by ring

end TiltedIsing.Impl.RG.SourceFlowBlocks
