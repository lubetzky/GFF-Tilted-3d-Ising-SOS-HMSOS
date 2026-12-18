-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedPartialEntropy

/-! # Vanishing rooted rate for unrestricted merged partial patterns

The proof of Lemma 4.12 [`lem:marked-union-envelopes`], at exactly the history scales. The prefactor
is paid at the minimum fat size, and the torus term is bounded by 1/R.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section

/-- A β-only rate for the unrestricted merged partial-matching count. -/
def partialMarkedUniformRate (C K β : ℝ) : ℝ :=
  |Real.log 729/historyBudget β + C*(1/witnessEncodingScale β^2+
    witnessEncodingScale β/historyRadius β+
    (K+1)*(historyThinThreshold β+historyLength β/historyBudget β)*witnessEncodingScale β^2+
    sixUnionEntropy (12*K*historyRadius β^2/historyLength β)+1/historyRadius β)|

/-- Every term of the partial-matching entropy rate tends to zero. -/
theorem partialMarkedUniformRate_tendsto (C K : ℝ) :
    Tendsto (partialMarkedUniformRate C K) atTop (𝓝 0) := by
  have hB : Tendsto historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1/2)
  have hR : Tendsto historyRadius atTop atTop := by
    unfold historyRadius
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1/100)
  have hp := (tendsto_inv_atTop_zero.comp hB).const_mul (Real.log 729)
  have hi := tendsto_inv_atTop_zero.comp hR
  have hk : Tendsto (fun β => 12*K*historyRadius β^2/historyLength β) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using (entropyRate_vanishing 0).2.const_mul (12*K)
  have he := continuous_sixUnionEntropy.continuousAt.tendsto.comp hk
  have hb := ((markedRemainder_entropy_vanishing (K+1)).add he).add hi
  simp only [Function.comp_def,sixUnionEntropy_zero,add_zero] at hb
  unfold partialMarkedUniformRate
  simpa only [div_eq_mul_inv,one_mul,mul_zero,add_zero,abs_zero,Function.comp_def] using
    (hp.add (hb.const_mul C)).abs

/-- Uniform vanishing rooted entropy for all merged partial patterns at
the source scales. The radius/systole condition is the allowed volume
regime, and no containing reference is imposed on the counted pattern. -/
theorem partialMarkedUnionPatterns_uniformEntropy :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 ≤ K →
      Tendsto (partialMarkedUniformRate C K) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      historyRadius β ≤ flatTorusSystole n Θ₁ Θ₂ →
      historyBudget β ≤ (s : ℝ) →
      Finite (partialMarkedUnionPatterns n Θ₁ Θ₂ (historyRadius β)
        (K*(historyThinThreshold β+historyLength β/historyBudget β))
        (K*historyRadius β^2/historyLength β) (historyThinThreshold β) 2 s root) ∧
      (Nat.card (partialMarkedUnionPatterns n Θ₁ Θ₂ (historyRadius β)
        (K*(historyThinThreshold β+historyLength β/historyBudget β))
        (K*historyRadius β^2/historyLength β) (historyThinThreshold β) 2 s root) : ℝ) ≤
        Real.exp (partialMarkedUniformRate C K β * (s : ℝ)) := by
  obtain ⟨C,hC,hcount⟩ := partialMarkedUnionPatterns_entropy
  refine ⟨C,hC,?_⟩
  intro K hK
  refine ⟨partialMarkedUniformRate_tendsto C K,?_⟩
  have hκ : Tendsto (fun β => 12*K*historyRadius β^2/historyLength β) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using (entropyRate_vanishing 0).2.const_mul (12*K)
  have hB : Tendsto historyBudget atTop atTop := by
    rw [funext markedHistoryBudget_eq]
    unfold witnessBudget
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [witnessScales_eventually (by norm_num : (0 : ℝ) < 64)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 64),
    (markedRemainder_entropy_vanishing (K+1)).eventually
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hκ.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hB.eventually (eventually_ge_atTop 1),eventually_ge_atTop (0 : ℝ)]
      with β hsc hbase hκone hBone hβ
  intro n Θ₁ Θ₂ s root hsys hsize
  let l := witnessEncodingScale β
  let R := historyRadius β
  let d := historyThinThreshold β
  let q := historyLength β/historyBudget β
  let δ := K*(d+q)
  let κ := K*R^2/historyLength β
  have hl : 2 ≤ l := hsc.2.1
  have hR : 2 ≤ R := hsc.1
  have hRp : 0 < R := by linarith
  have hlpos : 0 < l := by linarith
  have hlR : 64*l ≤ R := by
    simpa only [l,R,historyRadius,witnessRadius,witnessPowerScale,mul_comm] using hsc.2.2.2.2.1
  have hlSystole : l ≤ flatTorusSystole n Θ₁ Θ₂ := by
    have hlR' : l ≤ R := by nlinarith
    exact hlR'.trans hsys
  have hd : 0 ≤ d := Real.rpow_nonneg hβ _
  have hq : 0 ≤ q := by dsimp [q]; unfold historyLength historyBudget; positivity
  have hδ : 0 ≤ δ := mul_nonneg hK (add_nonneg hd hq)
  have hκ0 : 0 ≤ κ := by dsimp [κ]; unfold historyLength; positivity
  have hδl : δ*l^2 ≤ 1 := by
    change 1/l^2+l/R+(K+1)*(d+q)*l^2 ≤ 1 at hbase
    dsimp [δ]
    nlinarith [show 0 ≤ 1/l^2 by positivity,show 0 ≤ l/R by positivity,
      mul_nonneg (add_nonneg hd hq) (sq_nonneg l)]
  have hdl : d*l^2 ≤ 1 := by
    change 1/l^2+l/R+(K+1)*(d+q)*l^2 ≤ 1 at hbase
    nlinarith [show 0 ≤ 1/l^2 by positivity,show 0 ≤ l/R by positivity,
      mul_nonneg hK (mul_nonneg (add_nonneg hd hq) (sq_nonneg l)),
      mul_nonneg hq (sq_nonneg l)]
  have hκ1 : 12*κ ≤ 1 := by
    dsimp [κ,R]
    convert hκone using 1 <;> ring
  obtain ⟨hfin,hb⟩ := hcount n Θ₁ Θ₂ l R δ κ d s root hl hlR hlSystole hδ hδl hd hdl hκ0 hκ1
  refine ⟨hfin,hb.trans ?_⟩
  have hlog : 0 ≤ Real.log 729 := Real.log_nonneg (by norm_num)
  have hBp : 0 < historyBudget β := by linarith
  have hpref : Real.log 729 ≤ (Real.log 729/historyBudget β)*(s : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hsize (div_nonneg hlog hBp.le)
    rwa [div_mul_cancel₀ _ hBp.ne'] at hm
  have hinv : (flatTorusSystole n Θ₁ Θ₂)⁻¹ ≤ 1/R := by
    simpa only [one_div] using one_div_le_one_div_of_le hRp hsys
  have hδover : δ+d ≤ (K+1)*(d+q) := by dsimp [δ]; nlinarith
  have hsmall : l⁻¹^2+l/R+(δ+d)*l^2+(flatTorusSystole n Θ₁ Θ₂)⁻¹+sixUnionEntropy (12*κ) ≤
      1/l^2+l/R+(K+1)*(d+q)*l^2+sixUnionEntropy (12*K*R^2/historyLength β)+1/R := by
    have hm := mul_le_mul_of_nonneg_right hδover (sq_nonneg l)
    have hκeq : 12*κ = 12*K*R^2/historyLength β := by dsimp [κ]; ring
    rw [hκeq]
    simp only [one_div,inv_pow] at hinv ⊢
    linarith only [hm,hinv]
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsmall (by linarith : 0 ≤ C)) (Nat.cast_nonneg s)
  have habs := le_abs_self (Real.log 729/historyBudget β + C*(1/l^2+l/R+
    (K+1)*(d+q)*l^2+sixUnionEntropy (12*K*R^2/historyLength β)+1/R))
  have hrate := mul_le_mul_of_nonneg_right habs (Nat.cast_nonneg s)
  have hex : Real.log 729+C*(l⁻¹^2+l/R+(δ+d)*l^2+
      (flatTorusSystole n Θ₁ Θ₂)⁻¹+sixUnionEntropy (12*κ))*(s : ℝ) ≤
      partialMarkedUniformRate C K β*(s : ℝ) := by
    change _ ≤ |Real.log 729/historyBudget β + C*(1/l^2+l/R+
      (K+1)*(d+q)*l^2+sixUnionEntropy (12*K*R^2/historyLength β)+1/R)| * (s : ℝ)
    nlinarith only [hpref,hm,hrate]
  calc
    _ = Real.exp (Real.log 729+C*(l⁻¹^2+l/R+(δ+d)*l^2+
        (flatTorusSystole n Θ₁ Θ₂)⁻¹+sixUnionEntropy (12*κ))*(s : ℝ)) := by
      rw [Real.exp_add,Real.exp_log (by norm_num : (0 : ℝ) < 729)]
    _ ≤ _ := Real.exp_le_exp.mpr hex

end
end TiltedIsing.Impl.RG

