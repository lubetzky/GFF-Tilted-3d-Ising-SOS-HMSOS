-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryScales
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Vanishing entropy of geometric stack witnesses

The proof of Proposition 3.6 [`prop:stack-witness`] applies the six-union count to the rounded scales of
Proposition 3.6 [`prop:stack-witness`]. All limits below are along real β tending to infinity.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Filter Asymptotics Topology

/-- Remainder fraction at the source scales, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def witnessDelta (C β : ℝ) : ℝ := C * witnessLength β / witnessBudget β

/-- Exceptional-orientation fraction at the source scales, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def witnessKappa (C β : ℝ) : ℝ := C * witnessRadius β ^ 2 / witnessLength β

/-- The actual exponent furnished by six-union enumeration, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def witnessEntropyRate (C D β : ℝ) : ℝ := D *
  (1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / witnessRadius β +
    witnessDelta C β * witnessEncodingScale β ^ 2 + sixUnionEntropy (witnessKappa C β))

/-- A uniform fatness error, absorbing fixed tile-area factors, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def witnessFatnessError (C β : ℝ) : ℝ :=
  48 / witnessRadius β + 32 * witnessDelta C β

/-- The exceptional-edge entropy extends continuously to zero. -/
theorem continuous_sixUnionEntropy : Continuous sixUnionEntropy := by
  have he : sixUnionEntropy = fun κ => κ - κ * Real.log κ := by
    funext κ
    by_cases hκ : κ = 0
    · simp [hκ]
    · rw [sixUnionEntropy, Real.log_div (Real.exp_pos 1).ne' hκ, Real.log_exp]
      ring
  rw [he]
  exact continuous_id.sub Real.continuous_mul_log

/-- All terms in the displayed six-union exponent vanish, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem witnessEntropyRate_tendsto (C D : ℝ) :
    Tendsto (witnessEntropyRate C D) atTop (𝓝 0) ∧
    Tendsto (witnessFatnessError C) atTop (𝓝 0) ∧
    Tendsto (fun β => witnessRadius β / 2) atTop atTop ∧
    Tendsto (fun β => witnessDelta C β * witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
    Tendsto (witnessKappa C) atTop (𝓝 0) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := witnessScale_ratios
  have hδ : Tendsto (witnessDelta C) atTop (𝓝 0) := by
    unfold witnessDelta
    simpa only [mul_div_assoc, mul_zero] using h₅.const_mul C
  have hκ : Tendsto (witnessKappa C) atTop (𝓝 0) := by
    unfold witnessKappa
    simpa only [mul_div_assoc, mul_zero] using h₄.const_mul C
  have hδl : Tendsto (fun β => witnessDelta C β * witnessEncodingScale β ^ 2) atTop (𝓝 0) := by
    simpa [witnessDelta, mul_div_assoc, mul_assoc] using h₃.const_mul C
  have hR : Tendsto witnessRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hi : Tendsto (fun β => 48 / witnessRadius β) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hR).const_mul 48
  refine ⟨?_, ?_, hR.atTop_div_const (by norm_num), hδl, hκ⟩
  · have he := continuous_sixUnionEntropy.continuousAt.tendsto.comp hκ
    unfold witnessEntropyRate
    simpa only [Function.comp_def, sixUnionEntropy_zero, zero_add, add_zero, mul_zero] using (((h₁.add h₂).add hδl).add he).const_mul D
  · unfold witnessFatnessError
    simpa only [mul_zero, add_zero] using hi.add (hδ.const_mul 32)

/-- At sufficiently large β all source scale restrictions, including the
optional area-diameter restriction, hold simultaneously (Proposition 3.6 [`prop:stack-witness`]). -/
theorem witnessScales_eventually {C c D : ℝ} (hC : 0 < C) (hc : 0 < c) (hD : 0 < D) :
    ∀ᶠ β : ℝ in atTop,
      2 ≤ witnessRadius β ∧ 2 ≤ witnessEncodingScale β ∧
      C * witnessRadius β ^ 2 ≤ witnessLength β ∧
      C * witnessLength β ≤ witnessBudget β ∧
      D * witnessEncodingScale β ≤ witnessRadius β ∧
      witnessDelta C β * witnessEncodingScale β ^ 2 ≤ 1 ∧
      0 ≤ witnessKappa C β ∧ witnessKappa C β ≤ 1 ∧
      witnessDelta C β ≤ c / witnessRadius β ^ 2 := by
  obtain ⟨_, h₂, _, h₄, h₅, h₆⟩ := witnessScale_ratios
  obtain ⟨_, _, _, hδl, hκ⟩ := witnessEntropyRate_tendsto C D
  have hδ : Tendsto (witnessDelta C) atTop (𝓝 0) := by
    unfold witnessDelta
    simpa only [mul_div_assoc, mul_zero] using h₅.const_mul C
  have hδR : Tendsto (fun β => witnessDelta C β * witnessRadius β ^ 2) atTop (𝓝 0) := by
    simpa [witnessDelta, mul_div_assoc, mul_assoc] using h₆.const_mul C
  have hDl : Tendsto (fun β => D * (witnessEncodingScale β / witnessRadius β)) atTop (𝓝 0) := by
    simpa using h₂.const_mul D
  have hR : Tendsto witnessRadius atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hL : Tendsto witnessLength atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hB : Tendsto witnessBudget atTop atTop := witnessPowerScale_atTop (by norm_num)
  have hl : Tendsto witnessEncodingScale atTop atTop :=
    witnessEncodingScale_equivalent.symm.tendsto_atTop (tendsto_rpow_atTop (by norm_num))
  filter_upwards [hR.eventually (eventually_ge_atTop 2), hl.eventually (eventually_ge_atTop 2),
    hL.eventually (eventually_gt_atTop 0), hB.eventually (eventually_gt_atTop 0),
    hκ.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    hδ.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    hDl.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    hδl.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)),
    hδR.eventually (eventually_lt_nhds hc)] with β hR hl hL hB hκ hδ hDl hδl hδR
  have hRp : 0 < witnessRadius β := by linarith
  refine ⟨hR, hl, ?_, ?_, ?_, hδl.le, ?_, hκ.le, ?_⟩
  · exact (div_le_one hL).mp hκ.le
  · exact (div_le_one hB).mp hδ.le
  · exact (div_le_one hRp).mp (by simpa [mul_div_assoc] using hDl.le)
  · unfold witnessKappa
    positivity
  · exact (le_div_iff₀ (sq_pos_of_pos hRp)).mpr hδR.le

/-- The explicit powers in the proof of Proposition 3.6 [`prop:stack-witness`], with a constant chosen before β. -/
theorem witnessEntropy_powerBounds (C : ℝ) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop,
      witnessDelta C β * witnessEncodingScale β ^ 2 ≤ K * β ^ (-(39 / 100 : ℝ)) ∧
      witnessKappa C β ≤ K * β ^ (-(8 / 100 : ℝ)) := by
  have hR := witnessPowerScale_equivalent (by norm_num : (0 : ℝ) < 1 / 100)
  have hL := witnessPowerScale_equivalent (by norm_num : (0 : ℝ) < 1 / 10)
  have hB := witnessPowerScale_equivalent (by norm_num : (0 : ℝ) < 1 / 2)
  have hl := witnessEncodingScale_equivalent
  have he₁ : (fun β => witnessLength β / witnessBudget β * witnessEncodingScale β ^ 2)
      ~[atTop] (fun β : ℝ => β ^ (-(39 / 100 : ℝ))) := by
    apply ((hL.div hB).mul (hl.pow 2)).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    rw [← Real.rpow_sub hβ, ← Real.rpow_mul_natCast hβ.le, ← Real.rpow_add hβ]
    norm_num
  have he₂ : (fun β => witnessRadius β ^ 2 / witnessLength β)
      ~[atTop] (fun β : ℝ => β ^ (-(8 / 100 : ℝ))) := by
    apply ((hR.pow 2).div hL).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.div_apply, Pi.pow_apply]
    rw [← Real.rpow_mul_natCast hβ.le, ← Real.rpow_sub hβ]
    norm_num
  obtain ⟨a, ha, h₁⟩ := he₁.isBigO.exists_pos
  obtain ⟨b, hb, h₂⟩ := he₂.isBigO.exists_pos
  refine ⟨C * max a b, mul_pos hC (ha.trans_le (le_max_left _ _)), ?_⟩
  filter_upwards [h₁.bound, h₂.bound, eventually_gt_atTop (0 : ℝ)] with β h₁ h₂ hβ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hβ _)] at h₁ h₂
  constructor
  · have h := (le_abs_self _).trans h₁
    have hmul := mul_le_mul_of_nonneg_left h hC.le
    have hmax := mul_le_mul_of_nonneg_right (le_max_left a b) (Real.rpow_nonneg hβ.le (-(39 / 100 : ℝ)))
    have hmaxC := mul_le_mul_of_nonneg_left hmax hC.le
    unfold witnessDelta
    calc
      _ = C * (witnessLength β / witnessBudget β * witnessEncodingScale β ^ 2) := by ring
      _ ≤ C * (a * β ^ (-(39 / 100 : ℝ))) := hmul
      _ ≤ _ := by simpa only [mul_assoc] using hmaxC
  · have h := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h₂) hC.le
    have hmax := mul_le_mul_of_nonneg_right (le_max_right a b) (Real.rpow_nonneg hβ.le (-(8 / 100 : ℝ)))
    unfold witnessKappa
    calc
      _ = C * (witnessRadius β ^ 2 / witnessLength β) := by ring
      _ ≤ C * (b * β ^ (-(8 / 100 : ℝ))) := h
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmax hC.le

/-- `prop:stack-witness#entropy-exponent`, the proof of Proposition 3.6 [`prop:stack-witness`].
The family consists of actual six-union patterns modulo translations, and its
fatness assertion applies to every presentation of a family member. -/
theorem stackWitness_entropyExponent (C : ℝ) (hC : 0 < C) :
    ∃ (D K : ℝ) (Cβ : ℝ → ℝ), 1 ≤ D ∧ 0 < K ∧
      Tendsto (fun β => 1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / witnessRadius β)
        atTop (𝓝 0) ∧
      Tendsto (witnessEntropyRate C D) atTop (𝓝 0) ∧
      Tendsto (witnessFatnessError C) atTop (𝓝 0) ∧
      Tendsto (fun β => witnessRadius β / 2) atTop atTop ∧
      Tendsto (fun β => witnessDelta C β * witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
      Tendsto (witnessKappa C) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
        witnessDelta C β * witnessEncodingScale β ^ 2 ≤ K * β ^ (-(39 / 100 : ℝ)) ∧
        witnessKappa C β ≤ K * β ^ (-(8 / 100 : ℝ)) ∧
        2 ≤ witnessRadius β ∧ 2 ≤ witnessEncodingScale β ∧
        C * witnessRadius β ^ 2 ≤ witnessLength β ∧
        C * witnessLength β ≤ witnessBudget β ∧
        D * witnessEncodingScale β ≤ witnessRadius β ∧
        witnessDelta C β * witnessEncodingScale β ^ 2 ≤ 1 ∧
        0 ≤ witnessKappa C β ∧ witnessKappa C β ≤ 1 ∧
        1 ≤ Cβ β ∧ Cβ β ≤ D * witnessRadius β ∧
        ∀ s : ℕ+,
          Finite (sixUnionPatternOrbits (witnessRadius β) (witnessDelta C β) (witnessKappa C β) s) ∧
          (Nat.card (sixUnionPatternOrbits (witnessRadius β) (witnessDelta C β)
            (witnessKappa C β) s) : ℝ) ≤ Cβ β * Real.exp (witnessEntropyRate C D β * s) ∧
          ∀ p : SixUnionPresentation (witnessRadius β) (witnessDelta C β) (witnessKappa C β) s,
            ∃ (hε : 0 < witnessFatnessError C β) (hr : 0 < witnessRadius β / 2),
              IsFat (coveredRegion (p.tiles : Set _))
                ⟨witnessFatnessError C β, hε⟩ ⟨witnessRadius β / 2, hr⟩ := by
  obtain ⟨D, hD, A, hA, hcount⟩ := sixUnions
  obtain ⟨K, hK, hpower⟩ := witnessEntropy_powerBounds C hC
  obtain ⟨hl₁, hl₂, _⟩ := witnessScale_ratios
  refine ⟨D, K, fun β => A (witnessEncodingScale β), hD, hK, by simpa using hl₁.add hl₂, ?_⟩
  obtain ⟨hη, hε, hr, hδl, hκ⟩ := witnessEntropyRate_tendsto C D
  refine ⟨hη, hε, hr, hδl, hκ, ?_⟩
  filter_upwards [witnessScales_eventually hC zero_lt_one (by linarith : 0 < D), hpower] with β hβ hpowers
  obtain ⟨hR, hl, hL, hB, hDl, hδl, hκ0, hκ1, _⟩ := hβ
  have hRp : 0 < witnessRadius β := by linarith
  have hδ0 : 0 ≤ witnessDelta C β := by
    unfold witnessDelta witnessLength witnessBudget witnessPowerScale
    positivity
  have hlR : witnessEncodingScale β ^ 2 ≤ witnessRadius β := by
    have hf := Nat.floor_le (Real.sqrt_nonneg (witnessRadius β))
    have hs := Real.sq_sqrt hRp.le
    have hn : 0 ≤ witnessEncodingScale β := by unfold witnessEncodingScale; positivity
    dsimp only [witnessEncodingScale] at hn ⊢
    nlinarith [Real.sqrt_nonneg (witnessRadius β)]
  obtain ⟨hA1, hAb⟩ := hA _ hl
  refine ⟨hpowers.1, hpowers.2, hR, hl, hL, hB, hDl, hδl, hκ0, hκ1, hA1,
    hAb.trans (mul_le_mul_of_nonneg_left hlR (by linarith)), ?_⟩
  intro s
  obtain ⟨hf, hb⟩ := hcount _ _ _ _ s hl hDl hδl hκ0 hκ1
  refine ⟨hf, hb, ?_⟩
  intro p
  exact ⟨by unfold witnessFatnessError; positivity, by linarith, p.isFat hR hδ0⟩

end TiltedIsing.Impl.Lozenge

/-!
## `prop:stack-witness#entropy-exponent`

```lean
theorem stackWitness_entropyExponent (C : ℝ) (hC : 0 < C) :
    ∃ (D K : ℝ) (Cβ : ℝ → ℝ), 1 ≤ D ∧ 0 < K ∧
      Tendsto (fun β => 1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / witnessRadius β)
        atTop (𝓝 0) ∧
      Tendsto (witnessEntropyRate C D) atTop (𝓝 0) ∧
      Tendsto (witnessFatnessError C) atTop (𝓝 0) ∧
      Tendsto (fun β => witnessRadius β / 2) atTop atTop ∧
      Tendsto (fun β => witnessDelta C β * witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
      Tendsto (witnessKappa C) atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop,
        witnessDelta C β * witnessEncodingScale β ^ 2 ≤ K * β ^ (-(39 / 100 : ℝ)) ∧
        witnessKappa C β ≤ K * β ^ (-(8 / 100 : ℝ)) ∧
        2 ≤ witnessRadius β ∧ 2 ≤ witnessEncodingScale β ∧
        C * witnessRadius β ^ 2 ≤ witnessLength β ∧
        C * witnessLength β ≤ witnessBudget β ∧
        D * witnessEncodingScale β ≤ witnessRadius β ∧
        witnessDelta C β * witnessEncodingScale β ^ 2 ≤ 1 ∧
        0 ≤ witnessKappa C β ∧ witnessKappa C β ≤ 1 ∧
        1 ≤ Cβ β ∧ Cβ β ≤ D * witnessRadius β ∧
        ∀ s : ℕ+,
          Finite (sixUnionPatternOrbits (witnessRadius β) (witnessDelta C β) (witnessKappa C β) s) ∧
          (Nat.card (sixUnionPatternOrbits (witnessRadius β) (witnessDelta C β)
            (witnessKappa C β) s) : ℝ) ≤ Cβ β * Real.exp (witnessEntropyRate C D β * s) ∧
          ∀ p : SixUnionPresentation (witnessRadius β) (witnessDelta C β) (witnessKappa C β) s,
            ∃ (hε : 0 < witnessFatnessError C β) (hr : 0 < witnessRadius β / 2),
              IsFat (coveredRegion (p.tiles : Set _))
                ⟨witnessFatnessError C β, hε⟩ ⟨witnessRadius β / 2, hr⟩
```

* Constant scope: `C`, `hC`, then `∃ D K Cβ`, before β and all pattern sizes.
* Rounded source scales: `witnessRadius`, `witnessLength`, `witnessBudget` are ceilings of
  β^(1/100), β^(1/10), β^(1/2); `witnessEncodingScale` is floor(sqrt R).
* β large: `∀ᶠ β : ℝ in atTop`.
* Admissible l: `2 ≤ witnessEncodingScale β`, `D * witnessEncodingScale β ≤ witnessRadius β`.
* Source parameter restrictions: the eventual inequalities `2 ≤ R`, `C * R² ≤ L`, `C * L ≤ B`.
* l^-2 + l/R → 0: the first `Tendsto` conjunct.
* δ = CL/B and κ = CR²/L: definitions `witnessDelta` and `witnessKappa`.
* δ l² ≤ K β^(1/10−1/2+1/100): first eventual power bound; exponent is exactly −39/100.
* κ ≤ K β^(2/100−1/10): second eventual power bound; exponent is exactly −8/100.
* δ l² and κ → 0: their explicit `Tendsto` conjuncts.
* Every entropy term vanishes: `witnessEntropyRate C D` is D times the sum in
  eq. (3.1) [`eq:class-union-count`]; its `Tendsto ... (𝓝 0)` is stated explicitly.
* Family: `sixUnionPatternOrbits`, the actual pattern family modulo translations,
  with parameters Rβ, δβ, κβ; presentations are not counted with multiplicity.
* Count Cβ exp(ηβ s): the final `Nat.card` inequality, where ηβ = `witnessEntropyRate C D β`.
* C_l ≤ CR: `Cβ β ≤ D * witnessRadius β`; also `1 ≤ Cβ β`.
* Fatness: every `SixUnionPresentation` supplies `IsFat` at radius Rβ/2 and error
  `witnessFatnessError C β = 48/Rβ + 32δβ`; fixed area factors are absorbed in constants.
* εβ → 0 and Rβ/2 → infinity: the second and third `Tendsto` conjuncts.
* Nonempty fatness parameters: `hε` and `hr` are conclusions, not extra premises.

-/
