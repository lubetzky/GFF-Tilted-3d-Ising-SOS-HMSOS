-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteTorusPrescribedRG
import Mathlib.Tactic

/-! # The exact normalization cancellation in the two retained modes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- Statement for the telescoping factor in the proof of Proposition 5.37 [`prop:last-mode-source-formula`].
The two deleted smooth on-shell contributions at scale `j` multiply
the Gaussian normalization by `(1 + history.z (j+1))⁻²`. The product
through the stopping scale `J` times the retained Berezin Jacobian
`(history.Z J / N)²` is exactly `N⁻²`. The complex identity uses the
prescribed field normalization and is independent of logarithm branches. -/
theorem witnessLastMode_normalizationCancellation
    (history : FiniteTorusPrescribedHistory) (J : ℕ) (N : ℂ) :
    (∏ j ∈ Finset.range J, ((1 + history.z (j+1)) ^ 2)⁻¹) *
      (history.Z J / N)^2 = (N^2)⁻¹ := by
  have hprod (j : ℕ) :
      (∏ k ∈ Finset.range j, ((1 + history.z (k+1)) ^ 2)⁻¹) =
        ((history.Z j)^2)⁻¹ := by
    induction j with
    | zero => simp [history.Z_zero]
    | succ j ih =>
      rw [Finset.prod_range_succ, ih, history.z_recursion, mul_pow, mul_inv_rev, mul_comm]
  rw [hprod J, div_pow, div_eq_mul_inv, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (history.Z_ne_zero J)), one_mul]

end TiltedIsing.Impl.Transfer
