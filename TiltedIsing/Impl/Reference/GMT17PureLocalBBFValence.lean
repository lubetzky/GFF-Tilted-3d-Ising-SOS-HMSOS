-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Trees.RootedTree
import Mathlib.Tactic

/-!
# A common valence weight for successive spatial BBF bounds

The dyadic engineering rescaling leaves room for the Gram factors and
the exponential rooted-tree reserve. This is the scalar valence
comparison for the norm induction.
-/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.SiteCluster

/-- A single large valence weight can be used at every scale. The output
base (7ρ/8) accommodates the dyadic field factor with a ratio error at
most (1/96). The input base (ρ) also pays the rooted-tree exponential. -/
theorem dyadicValenceReserve (γ ρ : ℝ) (hρ : 16 * max 1 γ ≤ ρ) :
    ∃ a : ℝ, 0 < a ∧ 1 ≤ 7 * ρ / 8 ∧ ρ * Real.sqrt (48 / 95) ≤ 7 * ρ / 8 ∧
      ∀ {V : Type} (S : Finset V),
        ENNReal.ofReal ((7 * ρ / 8 + max 1 γ) ^ S.card) *
          rootedTreeExpWeight (ENNReal.ofReal a) S ≤ ENNReal.ofReal (ρ ^ S.card) := by
  have hγ : 1 ≤ max 1 γ := le_max_left _ _
  have hρ0 : 0 ≤ ρ := by linarith
  let a := Real.log (16 / 15)
  have ha : 0 < a := Real.log_pos (by norm_num)
  refine ⟨a, ha, by linarith, ?_, ?_⟩
  · have hs : Real.sqrt (48 / 95) ≤ 7 / 8 :=
      Real.sqrt_le_iff.mpr (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hs hρ0]
  · intro V S
    have ha' : Real.exp a = 16 / 15 := Real.exp_log (by norm_num)
    have hmul : (7 * ρ / 8 + max 1 γ) * (16 / 15) ≤ ρ := by linarith
    have hbase : 0 ≤ 7 * ρ / 8 + max 1 γ := by linarith
    have harg : ENNReal.ofReal a * (S.card : ℝ≥0∞) = ENNReal.ofReal (a * S.card) := by
      rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_natCast]
    rw [rootedTreeExpWeight, harg, EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity : 0 ≤ a * (S.card : ℝ)), EReal.exp_coe,
      ← ENNReal.ofReal_mul (pow_nonneg hbase _), mul_comm a (S.card : ℝ), Real.exp_nat_mul, ha', ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hmul _)

end TiltedIsing.Impl.Reference.SiteCluster
