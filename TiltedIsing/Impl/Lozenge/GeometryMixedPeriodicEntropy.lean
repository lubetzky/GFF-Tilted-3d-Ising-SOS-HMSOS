-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFlexibleEnumeration
public import TiltedIsing.Impl.Lozenge.GeometryMixedRootedEntropy

/-! # Uniform periodic mixed-family entropy for every history radius

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. Choose the net scale as the smaller of the planar
encoding scale and the systole. Only C/syst is added to the β-only rate;
the radius Rβ is not required to lie below syst.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology
noncomputable section

/-- Periodic six-class enumeration at the mixed scales, uniformly in
the torus and without a radius-to-systole restriction. -/
theorem mixedPeriodicSixUnions_entropy (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (n Θ₁ Θ₂ : ℕ+) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      2 ≤ flatTorusSystole n Θ₁ Θ₂ → witnessBudget β ≤ s →
      Finite (periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
        (witnessKappa C β) s root) ∧
      (Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ (witnessRadius β)
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β)
        (witnessKappa C β) s root) : ℝ) ≤
          Real.exp ((mixedRootedEntropyRate C D β +
            2 * D / flatTorusSystole n Θ₁ Θ₂) * s) := by
  obtain ⟨D,hD,hcount⟩ := periodicUnions_of_netScale
  have hDp : 0 < D := by linarith
  refine ⟨D,hD,?_⟩
  have hB : Tendsto witnessBudget atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hδl : Tendsto (fun β =>
      (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) *
        witnessEncodingScale β ^ 2) atTop (𝓝 0) := by
    convert thinFraction_encodingScale_tendsto.add (witnessScale_ratios.2.2.1.const_mul C) using 1
    · congr 1
      funext β
      ring
    · simp
  filter_upwards [witnessScales_eventually hC zero_lt_one hDp,
    hB.eventually (eventually_ge_atTop 729),
    hδl.eventually (eventually_lt_nhds zero_lt_one),eventually_gt_atTop (0 : ℝ)]
    with β hsc hB729 hδl hβ
  obtain ⟨hR,hl,_,_,hDl,_,hκ0,hκ1,_⟩ := hsc
  have hRp : 0 < witnessRadius β := by linarith
  have hBp : 0 < witnessBudget β := by linarith
  have hδ0 : 0 ≤ β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β := by
    have hd := Real.rpow_nonneg hβ.le (-(1 / 10 : ℝ))
    have hL0 : 0 ≤ witnessLength β := by unfold witnessLength witnessPowerScale; positivity
    positivity
  intro n Θ₁ Θ₂ s root hsys hs
  let syst := flatTorusSystole n Θ₁ Θ₂
  let l := min (witnessEncodingScale β) syst
  have hsyst : 0 < syst := flatTorusSystole_pos n Θ₁ Θ₂
  have hl2 : 2 ≤ l := le_min hl hsys
  have hlenc : l ≤ witnessEncodingScale β := min_le_left _ _
  have hllambda : l ≤ syst := min_le_right _ _
  have hlnon : 0 ≤ l := by linarith
  have hencnon : 0 ≤ witnessEncodingScale β := by linarith
  have hlsq : l ^ 2 ≤ witnessEncodingScale β ^ 2 := by nlinarith
  have hlR : l ≤ witnessRadius β / D :=
    (le_div_iff₀ hDp).mpr (by simpa only [mul_comm] using
      (mul_le_mul_of_nonneg_left hlenc hDp.le).trans hDl)
  have hδl' : (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) * l ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hlsq hδ0).trans hδl.le
  obtain ⟨hf,hb⟩ := hcount n Θ₁ Θ₂ l _ _ _ s root hl2 hlR hllambda hδl' hκ0 hκ1
  refine ⟨hf,?_⟩
  have hinv : l⁻¹ ^ 2 ≤ (witnessEncodingScale β)⁻¹ ^ 2 + syst⁻¹ := by
    by_cases hh : witnessEncodingScale β ≤ syst
    · dsimp [l]
      rw [min_eq_left hh]
      exact le_add_of_nonneg_right (inv_nonneg.mpr hsyst.le)
    · dsimp [l]
      rw [min_eq_right (le_of_not_ge hh)]
      have hi : 0 ≤ syst⁻¹ := inv_nonneg.mpr hsyst.le
      have hi1 : syst⁻¹ ≤ 1 := (inv_le_one₀ hsyst).mpr (by linarith : 1 ≤ syst)
      nlinarith [sq_nonneg (witnessEncodingScale β)⁻¹]
  have hterm : l⁻¹ ^ 2 + l / witnessRadius β +
      (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) * l ^ 2 + syst⁻¹ +
        sixUnionEntropy (witnessKappa C β) ≤
      1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / witnessRadius β +
      (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) * witnessEncodingScale β ^ 2 +
        sixUnionEntropy (witnessKappa C β) + 2 / syst := by
    have hdiv := div_le_div_of_nonneg_right hlenc hRp.le
    have hδ := mul_le_mul_of_nonneg_left hlsq hδ0
    ring_nf at hinv hdiv hδ ⊢
    linarith
  have hlog : 0 ≤ Real.log (witnessBudget β) := Real.log_nonneg (by linarith)
  have hlogpay : Real.log (witnessBudget β) ≤
      Real.log (witnessBudget β) / witnessBudget β * (s : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left ((one_le_div hBp).mpr hs) hlog
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hh
  apply hb.trans
  calc
    _ ≤ witnessBudget β * Real.exp (D * (l⁻¹ ^ 2 + l / witnessRadius β +
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) * l ^ 2 + syst⁻¹ +
          sixUnionEntropy (witnessKappa C β)) * (s : ℝ)) := by gcongr
    _ = Real.exp (Real.log (witnessBudget β) + D * (l⁻¹ ^ 2 + l / witnessRadius β +
        (β ^ (-(1 / 10 : ℝ)) + C * witnessLength β / witnessBudget β) * l ^ 2 + syst⁻¹ +
          sixUnionEntropy (witnessKappa C β)) * (s : ℝ)) := by
      rw [Real.exp_add,Real.exp_log hBp]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hscale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm hDp.le)
        (show (0 : ℝ) ≤ (s : ℝ) by positivity)
      have hp : 0 ≤ Real.log (witnessBudget β) / witnessBudget β * (s : ℝ) := by positivity
      dsimp [mixedRootedEntropyRate]
      change _ ≤ (2 * Real.log (witnessBudget β) / witnessBudget β + D * _ + 2 * D / syst) * (s : ℝ)
      ring_nf at hscale hlogpay hp ⊢
      linarith

end
end TiltedIsing.Impl.Lozenge
