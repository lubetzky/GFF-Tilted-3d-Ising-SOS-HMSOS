-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedBudget
import TiltedIsing.Impl.Reference.C3QuarticOccupiedUnaryBudget
import Mathlib.Tactic

/-! # The retained-subset bound for every positive activity arity -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The labelled activity factor for a connected tree with `r+1`
vertices. At a unary vertex there is no tree edge and no branching
factorial. The logarithm's activity factorial is accounted for separately. -/
@[expose] noncomputable def packet7C3OccupiedArityFactor (r : ℕ) (Γ η : ℝ) : ℝ :=
  match r with
  | 0 => 1
  | n+1 => (n.factorial : ℝ) / 2^(n+2) * (η/Γ)^(n+1)

theorem packet7C3OccupiedArityFactor_nonneg (r : ℕ) {Γ η : ℝ} (hΓ : 0 < Γ) (hη : 0 ≤ η) :
    0 ≤ packet7C3OccupiedArityFactor r Γ η := by
  cases r with
  | zero => exact zero_le_one
  | succ n =>
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
      (pow_nonneg (div_nonneg hη hΓ.le) _)

/-- The unary and branching degree-cost bounds on the actual retained
subset carrier, with a common degree weight. -/
theorem packet7C3OccupiedChoiceMass_degree_le_of_arity
    {r t : ℕ} (f : Fin (r+1) → ℕ)
    (Γ η A : ℝ) (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (hA : 1 + 4 * Real.sqrt Γ ≤ A)
    (B M : ℝ≥0∞)
    (hM : M ≤ B * referenceUV_torusRetainedSubsetBudget f t Γ (ENNReal.ofReal η)) :
    M ≤ B * ENNReal.ofReal (packet7C3OccupiedArityFactor r Γ η * A^(∑ i, f i)) := by
  cases r with
  | zero =>
    have hBase : 2 * Real.sqrt Γ ≤ A := by linarith [Real.sqrt_nonneg Γ]
    simp only [packet7C3OccupiedArityFactor, one_mul]
    exact hM.trans (mul_le_mul' le_rfl
      ((packet7C3_retainedSubsetBudget_one_le f t Γ hΓ _).trans
        (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hBase _))))
  | succ n =>
    simpa only [packet7C3OccupiedArityFactor, Nat.add_sub_cancel,
      show n+1+1-1 = n+1 by omega, show n+1+1-2 = n by omega] using
        packet7C3OccupiedChoiceMass_degree_le (by omega : 2 ≤ n+1+1) f Γ η A hΓ hη hA B M hM

end TiltedIsing.Impl.Reference
