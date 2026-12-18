-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAllocationCount

/-! # Sum positive branching envelopes over the original arities -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Env

/-- Assemble arity-indexed envelopes on the dependent sum of their
occurrences. The geometric loss for the full-order branch is independent
of source order. The lower-order term may pay the allocation polynomial.
The tag and variation activities stay outside both sums. -/
theorem positiveBranch_tagged_of_arityEnvelopes {P : Type} {I : ℕ → Type}
    (row : P → (Σ r, I r) → ENNReal) (m : ℕ)
    (q d C δ E ET L : ENNReal) :
    let h (r : ℕ) := ENNReal.ofReal ((1 / 2 : ℝ) ^ r)
    let p (r : ℕ) := ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r)
    (∀ r, Env (fun u i => row u ⟨r, i⟩)
      (q * d * (h r * (C * (δ * ET + E)) + p r * L))) →
    Env row (q * d * (2 * (C * (δ * ET + E)) + (∑' r, p r) * L)) := by
  intro h p harity
  choose B hB hsum using harity
  refine ⟨fun v => B v.1 v.2, fun u v => hB v.1 u v.2, ?_⟩
  rw [ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum hsum).trans_eq ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
  have hh : (∑' r, h r) = 2 := by
    have hs : Summable (fun r : ℕ => (1 / 2 : ℝ) ^ r) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [show (∑' r, h r) = ENNReal.ofReal (∑' r : ℕ, (1 / 2 : ℝ) ^ r) from
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs).symm,
      tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
    norm_num
  rw [hh]

/-- The lower-order allocation constant is finite at every fixed source
order. The geometric reserve is fixed before choosing that order. -/
theorem allocationArity_tsum_lt_top (m : ℕ) :
    (∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 2) * (1 / 2 : ℝ) ^ r)) < ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (item5_sourceAllocationArity_summable m)]
  exact ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG.Packet3.Env
