-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ShortMemoryExponents
import Mathlib.Tactic

/-!
# The scalar induction in the flow bounds

The actual kernel step must first establish the displayed recurrence.
This helper proves its uniform bound with the exact forcing constant;
it does not replace the kernel recurrence by a source hypothesis.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The nonlinear scalar recurrence of the flow bounds has the claimed
geometric initial term and uniform quadratic forcing term. -/
theorem jetFlowScalar_bound_of_step (u : ℕ → ℝ) (q₀ a b l A q : ℝ)
    (hu : ∀ h, 0 ≤ u h) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hq : 0 ≤ q) (hq1 : q < 1)
    (hsmall : q₀ + a + b * (A + b * l ^ 2 / (1 - q)) ≤ q)
    (hinit : u 0 ≤ A)
    (hstep : ∀ h, u (h + 1) ≤ (q₀ + a + b * u h) * u h + b * l ^ 2) :
    ∀ h, u h ≤ q ^ h * A + b * l ^ 2 / (1 - q) := by
  have hden : 0 < 1 - q := by linarith
  have hB : 0 ≤ b * l ^ 2 / (1 - q) := div_nonneg (mul_nonneg hb (sq_nonneg l)) hden.le
  have hforce : q * (b * l ^ 2 / (1 - q)) + b * l ^ 2 = b * l ^ 2 / (1 - q) := by
    field_simp
    ring
  intro h
  induction h with
  | zero => simpa only [pow_zero, one_mul] using hinit.trans (le_add_of_nonneg_right hB)
  | succ h ih =>
    have hpow : q ^ h ≤ 1 := pow_le_one₀ hq hq1.le
    have hM : u h ≤ A + b * l ^ 2 / (1 - q) :=
      ih.trans (add_le_add (by simpa using mul_le_mul_of_nonneg_right hpow hA) le_rfl)
    have hcoef : q₀ + a + b * u h ≤ q :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM hb)).trans hsmall
    calc
      u (h + 1) ≤ (q₀ + a + b * u h) * u h + b * l ^ 2 := hstep h
      _ ≤ q * u h + b * l ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hcoef (hu h)) le_rfl
      _ ≤ q * (q ^ h * A + b * l ^ 2 / (1 - q)) + b * l ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl
      _ = _ := by rw [mul_add, add_assoc, hforce, pow_succ]; ring

end TiltedIsing.Impl.RG
