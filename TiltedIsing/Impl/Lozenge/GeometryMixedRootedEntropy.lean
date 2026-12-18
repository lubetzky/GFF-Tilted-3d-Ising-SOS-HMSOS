-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryRootedSixUnions
public import TiltedIsing.Impl.Lozenge.GeometryMixedEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! # Absorbing planar rooting into a vanishing entropy rate

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: the 2s root choices and the polynomial prefactor
are paid at the minimum size Bβ.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology
noncomputable section

/-- The root factor and any prefactor at most B are absorbed uniformly
for all s ≥ B, rather than only at a single size. -/
theorem rootedPattern_absorb_prefactor (a B s E : ℝ)
    (ha : 0 ≤ a) (haB : 2 * a ≤ B) (hB : Real.exp 1 ≤ B) (hs : B ≤ s) :
    2 * s * (a * Real.exp (E * s)) ≤
      Real.exp ((2 * Real.log B / B + E) * s) := by
  have hB1 : 1 ≤ B := (Real.one_le_exp zero_le_one).trans hB
  have hBp : 0 < B := by linarith
  have hsp : 0 < s := hBp.trans_le hs
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogB : Real.log B ≤ Real.log B / B * s := by
    have h := mul_le_mul_of_nonneg_left ((one_le_div hBp).mpr hs) hlog
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  have hlogs : Real.log s ≤ Real.log B / B * s := by
    have hh := Real.log_div_self_antitoneOn hB (hB.trans hs) hs
    exact (div_le_iff₀ hsp).mp hh
  calc
    _ ≤ (B * s) * Real.exp (E * s) := by
      have hh := mul_le_mul_of_nonneg_right haB (mul_nonneg hsp.le (Real.exp_nonneg (E * s)))
      convert hh using 1 <;> ring
    _ = Real.exp (Real.log B + Real.log s + E * s) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hBp, Real.exp_log hsp]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ 2 * (Real.log B / B * s) + E * s := by linarith
        _ = _ := by ring

/-- The β-only rate from six unions with the mixed remainder. -/
def mixedRootedEntropyRate (C D β : ℝ) : ℝ :=
  2 * Real.log (witnessBudget β) / witnessBudget β + D *
    (1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / witnessRadius β +
      (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) *
        witnessEncodingScale β ^ 2 + sixUnionEntropy (witnessKappa C β))

/-- All terms in the rooted rate vanish, including the root choices. -/
theorem mixedRootedEntropyRate_tendsto (C D : ℝ) :
    Tendsto (mixedRootedEntropyRate C D) atTop (𝓝 0) := by
  have hB : Tendsto witnessBudget atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hlog : Tendsto (fun β => Real.log (witnessBudget β) / witnessBudget β)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hB
  have hκ := (witnessEntropyRate_tendsto C D).2.2.2.2
  have he := continuous_sixUnionEntropy.continuousAt.tendsto.comp hκ
  have hsum := (entropyRate_vanishing_of_witnessScales C).1.add he
  simp only [Function.comp_def, sixUnionEntropy_zero, add_zero] at hsum
  unfold mixedRootedEntropyRate
  simpa only [mul_zero, add_zero, mul_div_assoc] using (hlog.const_mul 2).add (hsum.const_mul D)

/-- Uniform rooted six-union enumeration at the source mixed scales,
the proof of Proposition 3.12 [`prop:mixed-envelopes`]. This is a geometric helper, with no activity premise. -/
theorem mixedRootedSixUnions_entropy (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (s : ℕ+) (root : HexVertex), witnessBudget β ≤ s →
      (rootedSixUnionPatterns (witnessRadius β)
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
        (witnessKappa C β) s root).Finite ∧
      ((rootedSixUnionPatterns (witnessRadius β)
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
        (witnessKappa C β) s root).ncard : ℝ) ≤
          Real.exp (mixedRootedEntropyRate C D β * s) := by
  obtain ⟨D,hD,A,hA,hcount⟩ := sixUnions
  refine ⟨D,hD,?_⟩
  have hB : Tendsto witnessBudget atTop atTop := witnessPowerScale_atTop (by norm_num)
  obtain ⟨_,_,hLB,_,hLBplain,_⟩ := witnessScale_ratios
  have hδl : Tendsto (fun β =>
      (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) *
        witnessEncodingScale β ^ 2) atTop (𝓝 0) := by
    convert thinFraction_encodingScale_tendsto.add (hLB.const_mul C) using 1
    · congr 1
      funext β
      ring
    · simp
  have hpay : Tendsto (fun β => 2 * D * (witnessLength β / witnessBudget β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hLBplain.const_mul (2 * D)
  filter_upwards [witnessScales_eventually hC zero_lt_one (by linarith : 0 < D),
    witnessScales_eventually (C := 1) zero_lt_one zero_lt_one zero_lt_one,
    hB.eventually (eventually_ge_atTop (Real.exp 1)),
    hδl.eventually (eventually_lt_nhds zero_lt_one),
    hpay.eventually (eventually_lt_nhds zero_lt_one)] with β hsc hsc1 hBexp hδl hpay
  obtain ⟨hR,hl,hL,hbudget,hDl,_,hκ0,hκ1,_⟩ := hsc
  have hRp : 0 < witnessRadius β := by linarith
  have hBp : 0 < witnessBudget β := (Real.exp_pos 1).trans_le hBexp
  have hlR : witnessEncodingScale β ^ 2 ≤ witnessRadius β := by
    have hf := Nat.floor_le (Real.sqrt_nonneg (witnessRadius β))
    have hs := Real.sq_sqrt hRp.le
    have hn : 0 ≤ witnessEncodingScale β := by unfold witnessEncodingScale; positivity
    dsimp only [witnessEncodingScale] at hn ⊢
    nlinarith [Real.sqrt_nonneg (witnessRadius β)]
  have hRL : witnessRadius β ≤ witnessLength β := by
    have hh : witnessRadius β ^ 2 ≤ witnessLength β := by simpa only [one_mul] using hsc1.2.2.1
    nlinarith
  have hA2 : 2 * A (witnessEncodingScale β) ≤ witnessBudget β := by
    have hAl := (hA _ hl).2
    have hpay' := (div_le_one hBp).mp (show 2 * D * witnessLength β / witnessBudget β ≤ 1 by
      simpa only [mul_div_assoc] using hpay.le)
    nlinarith
  intro s root hs
  obtain ⟨hf,hb⟩ := hcount _ _ _ _ s hl hDl hδl.le hκ0 hκ1
  obtain ⟨hfin,hroot⟩ := rootedSixUnionPatterns_card_le root hf
  refine ⟨hfin,?_⟩
  have hroot' : ((rootedSixUnionPatterns (witnessRadius β)
      (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
      (witnessKappa C β) s root).ncard : ℝ) ≤
      2 * (s : ℝ) * Nat.card (sixUnionPatternOrbits (witnessRadius β)
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) (witnessKappa C β) s) := by
    exact_mod_cast hroot
  apply hroot'.trans
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans
  exact rootedPattern_absorb_prefactor _ _ _ _ (zero_le_one.trans (hA _ hl).1) hA2 hBexp hs

end
end TiltedIsing.Impl.Lozenge
