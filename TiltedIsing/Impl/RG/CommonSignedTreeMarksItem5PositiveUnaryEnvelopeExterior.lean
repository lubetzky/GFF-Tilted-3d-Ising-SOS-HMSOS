-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryForward

import Mathlib.Tactic

/-! # Exterior average on the relative unary occurrence envelope -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Keep the normalized exterior permutation as a separate occurrence
at the outgoing degree of the original canonical color. -/
abbrev Item5PositiveUnaryExteriorIndex (m : ℕ) (A : Item5RemainderSlot → Item5AddressFamily) :=
  Σ o : Item5PositiveUnaryColumnIndex m A, Equiv.Perm (Fin o.1.datum.external)

/-- Adding the exterior permutation keeps the same envelope cap.
Its multiplier is the reciprocal factorial of the outgoing field
degree, so it is paid once across all permutations. -/
theorem item5_positiveUnaryExterior_env {m : ℕ} {A : Item5RemainderSlot → Item5AddressFamily}
    {row : Pt → Item5PositiveUnaryColumnIndex m A → ENNReal} {cap : ENNReal}
    (h : Env row cap) :
    Env (fun u (v : Item5PositiveUnaryExteriorIndex m A) =>
      (v.1.1.datum.external.factorial : ENNReal)⁻¹ * row u v.1) cap := by
  classical
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨fun v => (v.1.1.datum.external.factorial : ENNReal)⁻¹ * B v.1,
    fun u v => mul_le_mul_right (hB u v.1) _, ?_⟩
  refine le_trans ?_ hsum
  rw [ENNReal.tsum_sigma']
  apply ENNReal.tsum_le_tsum
  intro o
  let n := o.1.datum.external
  change (∑' _ : Equiv.Perm (Fin n), (n.factorial : ENNReal)⁻¹ * B o) ≤ B o
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp),
    one_mul]

end TiltedIsing.Impl.RG.Packet3
