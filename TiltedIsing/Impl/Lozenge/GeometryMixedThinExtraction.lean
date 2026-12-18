-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedActivityDecay

/-!
# Extracting the thin mass before the positive-budget sum

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: multiplicities enter the exponent through q(F),
then the exact thin cutoff extracts payRatedβ|P| from each summand.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section
attribute [local instance] Classical.propDecidable

theorem mixedFamily_goodMass_decay (φ : PlanarFootprintReference) (β payRate : ℝ)
    (hβ : 0 ≤ β) (hpayRate : 0 ≤ payRate) (hpay : payRate * historyBudget β ≤ β / 4)
    (F : Finset (Finset Square)) (hF : ∀ D ∈ F, IsPlanarDefectSupport D) :
    (∏ D ∈ F, hmsosDefectActivity φ β D) ≤
      ENNReal.ofReal (Real.exp (-payRate * mixedGoodMass φ β F)) *
        ∏ D ∈ F, hmsosDefectActivity φ (β / 2) D := by
  calc
    _ ≤ ∏ D ∈ F, (ENNReal.ofReal (Real.exp (-payRate * mixedSupportGoodMass φ β D)) *
        hmsosDefectActivity φ (β / 2) D) := by
      apply Finset.prod_le_prod'
      intro D hD
      exact hmsosDefectActivity_goodMass_decay φ β payRate hβ hpayRate hpay D (hF D hD)
    _ = _ := by
      rw [Finset.prod_mul_distrib,
        ← ENNReal.ofReal_prod_of_nonneg (fun D _ => Real.exp_nonneg (-payRate * mixedSupportGoodMass φ β D)),
        ← Real.exp_sum, ← Finset.mul_sum]
      rfl

/-- The source's extracted exponential times the unrestricted
positive-budget gas at β/2 (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem mixedThinCoefficient_le_extractedBudget (φ : PlanarFootprintReference) (β payRate : ℝ)
    (hR : 2 ≤ historyRadius β) (hβ : 0 ≤ β) (hpayRate : 0 ≤ payRate)
    (hpay : payRate * historyBudget β ≤ β / 4) (P : Finset (HexVertex × HexVertex)) :
    mixedThinCoefficient φ β hR P ≤
      ENNReal.ofReal (Real.exp (-payRate * historyThinThreshold β * P.card)) *
        positiveBudgetSum (β / 2) (TiltedIsing.columnHeight φ.spin) (patternBudgetSet φ P) := by
  rw [positiveBudgetSum_eq_tsum, ← ENNReal.tsum_mul_left]
  unfold mixedThinCoefficient
  apply ENNReal.tsum_le_tsum
  intro F
  by_cases hf : IsPlanarMixedSummand φ β hR P F ∧
      historyThinThreshold β * P.card ≤ mixedGoodMass φ β F
  · have hc : BudgetCompatible F := by
      intro D hD E hE hne x hx y hy
      have hh := hf.1.2.2.1 hD hE hne
      exact ⟨fun he => hh ⟨x,hx,y,hy,Or.inl he⟩,
        fun ha => hh ⟨x,hx,y,hy,Or.inr ha⟩⟩
    have ha := fun D hD => mixedSummand_isBudgetSupport φ β hR P F hf.1 D hD
    simp only [if_pos hf, if_pos (And.intro hc ha)]
    apply (mixedFamily_goodMass_decay φ β payRate hβ hpayRate hpay F hf.1.2.1).trans
    apply mul_le_mul'
    · apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hf.2 hpayRate
      nlinarith
    · apply Finset.prod_le_prod'
      intro D hD
      exact hmsosDefectActivity_le φ (β / 2) D
  · simp only [hf,ite_false]
    exact bot_le

/-- The explicit source exponent before its power simplification
(the proof of Proposition 3.12 [`prop:mixed-envelopes`]). Constants are inherited absolutely from positiveBudget. -/
theorem mixedThinCoefficient_source_exponent :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (φ : PlanarFootprintReference) (hR : 2 ≤ historyRadius β)
        (P : Finset (HexVertex × HexVertex)), (P : Set _) ⊆ φ.tiling →
      mixedThinCoefficient φ β hR P ≤ ENNReal.ofReal (Real.exp
        ((-β * historyThinThreshold β / (4 * historyBudget β) +
          C * Real.exp (-β / 128)) * P.card)) := by
  obtain ⟨C,β₁,hC,hbound⟩ := positiveBudget
  refine ⟨C,max (2 * β₁) 1,hC,?_⟩
  intro β hβ φ hR P hP
  have hb : 0 < β := by have := (le_max_right (2 * β₁) 1).trans hβ; linarith
  have hB : 0 < historyBudget β := by
    unfold historyBudget
    exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hb)
  let payRate := β / (4 * historyBudget β)
  have hpayRate : 0 ≤ payRate := by dsimp [payRate]; positivity
  have hp : payRate * historyBudget β ≤ β / 4 := by
    dsimp [payRate]
    field_simp
    linarith
  have hhalf : β₁ ≤ β / 2 := by have := (le_max_left (2 * β₁) 1).trans hβ; linarith
  apply (mixedThinCoefficient_le_extractedBudget φ β payRate hR hb.le hpayRate hp P).trans
  apply (mul_le_mul_right (hbound (TiltedIsing.columnHeight φ.spin) (patternBudgetSet φ P)
    (β / 2) hhalf) _).trans_eq
  rw [patternBudgetSet_card φ P hP,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  dsimp [payRate]
  ring

end
end TiltedIsing.Impl.Lozenge
