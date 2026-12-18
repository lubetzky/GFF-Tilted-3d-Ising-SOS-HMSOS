-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WeightedChannelEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBranchSeries

import Mathlib.Tactic

/-! # Sum the full-order inherited branch with both tag locations -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- When the changed child receives the entire positive word, the
original marked slot choices and the tag choices sum against the
canonical arity factor. A tagged sibling uses its own activity in
place of one ordinary sibling factor, including at zero activity.
The source-order dimensional gain can be included in the common
coefficient; neither the tag nor the marked activity is divided out. -/
theorem item5_fullOrderBranch_taggedSeries_le
    (marked : (r : ℕ) → Fin (r + 2)) (lam δ E ET : ℝ) (activity d : ENNReal)
    (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) (hE : 0 ≤ E) (hET : 0 ≤ ET) (hsmall : lam * δ ≤ 1) :
    let w (r : ℕ) := ENNReal.ofReal
      (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
        lam ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹)
    (∑' r : ℕ, w r * (((r + 2 : ℕ) : ENNReal) * (activity * d) *
      ∑ i, (if i = marked r then ENNReal.ofReal ET else 1) *
        ∏ j ∈ Finset.univ.erase i, if j = marked r then ENNReal.ofReal E else ENNReal.ofReal δ)) ≤
      activity * d * ENNReal.ofReal (2 * lam * (δ * ET + E)) := by
  intro w
  let own (r : ℕ) := ((r + 2 : ℕ) : ENNReal) *
    (ENNReal.ofReal ET * ENNReal.ofReal δ ^ (r + 1))
  let sibling (r : ℕ) := ((r + 2 : ℕ) : ENNReal) * ((r + 1 : ℕ) : ENNReal) *
    (ENNReal.ofReal E * ENNReal.ofReal (1 : ℝ) * ENNReal.ofReal δ ^ r)
  have h (r : ℕ) :
      w r * (((r + 2 : ℕ) : ENNReal) * (activity * d) *
        ∑ i, (if i = marked r then ENNReal.ofReal ET else 1) *
          ∏ j ∈ Finset.univ.erase i, if j = marked r then ENNReal.ofReal E else ENNReal.ofReal δ) =
      (activity * d) * (w r * own r + w r * sibling r) := by
    rw [Env.fullOrderTagCap]
    simp only [own, sibling, ENNReal.ofReal_one, mul_one, mul_add, add_mul]
    ac_rfl
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_add]
  apply mul_le_mul_right
  have hown : (∑' r, w r * own r) ≤ ENNReal.ofReal (2 * lam * δ * ET) :=
    sineBranch_taggedSeries_le lam δ ET hlam hδ hET hsmall
  have hsibling : (∑' r, w r * sibling r) ≤ ENNReal.ofReal (2 * lam * E * 1) :=
    item5_ordinaryBranch_distinctTag_series_le lam δ E 1 hlam hδ hE zero_le_one hsmall
  refine (add_le_add hown hsibling).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Packet3
