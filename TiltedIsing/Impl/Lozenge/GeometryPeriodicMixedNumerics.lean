-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicActivityPayment

/-! # Uniform thin and fat numerical mixed envelopes on the torus

Eq. (3.11) [`eq:mixed-thin-bound`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The coefficients use the actual
periodic HMSOS activities. All constants and thresholds precede the
torus, reference and pattern. No radius-to-systole assumption is imposed.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set Filter Topology TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
  TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
noncomputable section
open scoped Classical

/-- The source exponent before simplifying the history scales,
valid on every physical transverse torus. -/
theorem periodicMixedThinCoefficient_source_exponent :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≤
      ENNReal.ofReal (Real.exp ((-β * historyThinThreshold β / (4 * historyBudget β) +
        C * Real.exp (-β / 128)) * P.card)) := by
  obtain ⟨C,β₁,hC,hbound⟩ := interfacePositiveBudget_uniformFirstFiber
  refine ⟨C,max (2 * β₁) 1,hC,?_⟩
  intro β hβ n Θ₁ Θ₂ φ hR P
  have hb : 0 < β := by have := (le_max_right (2 * β₁) 1).trans hβ; linarith
  have hB : 0 < historyBudget β := by
    unfold historyBudget
    exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hb)
  let p := β / (4 * historyBudget β)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpay : p * historyBudget β ≤ β / 4 := by
    dsimp [p]
    field_simp
    linarith
  have hhalf : β₁ ≤ β / 2 := by have := (le_max_left (2 * β₁) 1).trans hβ; linarith
  have hbudget := hbound (β / 2) hhalf (periodicFootprintQuotient n Θ₁ Θ₂)
    φ.quotientHeight (periodicPatternBudgetPatch φ P)
  have hbudget' : interfaceFirstBudgetSum (β / 2) (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight (periodicPatternBudgetPatch φ P) ≤
      ENNReal.ofReal (Real.exp (C * Real.exp (-β / 128) * P.card)) := by
    apply hbudget.trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hc : ((periodicPatternBudgetPatch φ P).card : ℝ) ≤ P.card := by
      exact_mod_cast periodicPatternBudgetPatch_card_le φ P
    have he : -(β / 2) / 64 = -β / 128 := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  apply (periodicMixedThinCoefficient_le_extractedBudget φ β
    (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) p hR
    hb.le hp hpay P).trans
  apply (mul_le_mul_right hbudget' _).trans_eq
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  dsimp [p]
  ring

/-- The thin numerical bound in the torus clause of Proposition 3.12 [`prop:mixed-envelopes`]; the proof of Proposition 3.12 [`prop:mixed-envelopes`], including wrapping supports. -/
theorem mixedEnvelopes_torusThinBound :
    ∃ c β₀ : ℝ, 0 < c ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≤
      ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) := by
  obtain ⟨C,β₁,hC,hbound⟩ := periodicMixedThinCoefficient_source_exponent
  have hlin : Tendsto (fun β : ℝ => β / 128) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hlim : Tendsto (fun β : ℝ => C * Real.exp (-(β / 128))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul C
  have hev : ∀ᶠ β : ℝ in atTop, C * Real.exp (-β / 128) < 1 / 16 := by
    simpa only [mul_zero,neg_div] using
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 16))
  obtain ⟨β₂,hβ₂⟩ := eventually_atTop.1 hev
  refine ⟨1 / 16,max (max β₁ β₂) 1,by norm_num,?_⟩
  intro β hβ n Θ₁ Θ₂ φ hR P
  have hb1 : β₁ ≤ β := (le_max_left _ _).trans ((le_max_left _ _).trans hβ)
  have hb2 : β₂ ≤ β := (le_max_right _ _).trans ((le_max_left _ _).trans hβ)
  have hb : 1 ≤ β := (le_max_right _ _).trans hβ
  apply (hbound β hb1 n Θ₁ Θ₂ φ hR P).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hpay := thin_history_payment hb
  have hp : 1 ≤ β ^ (2 / 5 : ℝ) := Real.one_le_rpow hb (by norm_num)
  have he := hβ₂ β hb2
  have hcoef : -β * historyThinThreshold β / (4 * historyBudget β) +
      C * Real.exp (-β / 128) ≤ -(1 / 16) * β ^ (2 / 5 : ℝ) := by
    have hn : -β * historyThinThreshold β / (4 * historyBudget β) =
        -(β * historyThinThreshold β / (4 * historyBudget β)) := by ring
    rw [hn]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hcoef (show (0 : ℝ) ≤ P.card by positivity)]

/-- Both literal numerical estimates of the periodic mixed-envelope
extension, with one set of constants before every physical torus. -/
theorem mixedEnvelopes_torusNumericalBounds :
    ∃ c C β₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (hR : 2 ≤ historyRadius β) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      periodicMixedThinCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≤
        ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
      periodicMixedFatCoefficient φ (periodicHmsosDefectActivity φ β)
        (historyBudget β) (historyLength β) (historyRadius β) (historyThinThreshold β) hR P ≤
        ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) := by
  obtain ⟨c,βt,hc,ht⟩ := mixedEnvelopes_torusThinBound
  obtain ⟨C,βf,hC,hf⟩ := mixedEnvelopes_torusFatBound
  refine ⟨c,C,max βt βf,hc,hC,?_⟩
  intro β hβ n Θ₁ Θ₂ φ hR P
  exact ⟨ht β ((le_max_left _ _).trans hβ) n Θ₁ Θ₂ φ hR P,
    hf β ((le_max_right _ _).trans hβ) n Θ₁ Θ₂ φ _ _ _ _ hR P⟩

end
end TiltedIsing.Impl.Lozenge
