-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredTerminalTuple

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1

/-- Price the area-normalized separate-slot anchor by the common prices
of its incoming words. This is the domination for the moving order limit. -/
theorem p8TerminalAnchoredSeparateTuple_variation_le_of_wordPrices
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j r : ℕ) (L : ℝ) (hL : 0 < L),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D / 2
      let T := c*L
      let R := ((2 : ℝ)^j)⁻¹
      let G := 384 / Real.pi^2
      ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ ρ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      16 * Real.sqrt G ≤ ρ → ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {f src : Fin (r+2) → ℕ} (β : ∀ k, Fin (f k) → Bool × Bool)
        (dirs : ∀ k, Fin (f k) → List (Fin 2)),
      (∀ k l, (dirs k l).length ≤ 2) → (∀ k, Even (f k)) →
      ∀ (keep : Fin 2 ≃ Σ k, Fin (src k)) (U : ∀ k, VM (f k) (src k))
        [∀ k, IsFiniteMeasure (U k).variation] (E : Fin (r+2) → ℝ≥0∞),
      (∀ k, nativeJetMass T κ ρ R R (dirs k) (U k) ≤ E k) →
      (((r.factorial : ℝ)⁻¹ * c^2) •
        p8TerminalAnchoredTuple D g j L β dirs keep U).variation univ ≤
        ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * ∏ k, E k := by
  obtain ⟨B, κ₀, hB, hκ₀, hPrice⟩ := p8TerminalAnchoredTuple_variation_le P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c T R G _ _ κ ρ hκ hk hρ hz f src β dirs hd hf keep U _ E hE
  let row := p8TerminalAnchoredTuple D g j L β dirs keep U
  let a : ℝ := (r.factorial : ℝ)⁻¹
  have hc : c^2 ≤ (4 : ℝ)⁻¹ := by
    have hc' := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.2
    exact (pow_le_pow_left₀ (packet7InitialRadius_half_pos D).le hc' 2).trans_eq (by norm_num)
  have h := hPrice i g j r L hL κ ρ hκ hk hρ hz β dirs hd hf keep U
  change ((a*c^2) • row).variation univ ≤ _
  rw [VectorMeasure.variation_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
  change ‖a*c^2‖ₑ * row.variation univ ≤ _
  rw [← ofReal_norm, Real.norm_of_nonneg (by dsimp [a]; positivity),
    ENNReal.ofReal_mul (by dsimp [a]; positivity), mul_comm (ENNReal.ofReal a), mul_assoc]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) h).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← pow_succ']
  exact mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => hE k)

/-- The separate order prices sum when the ordinary activity is small.
The two marked slots contribute a fixed square of their total price. -/
theorem wardAnchoredSeparateOrder_prices_summable
    (q : ℝ) (hq : 0 ≤ q) (e₀ e₁ : ℝ≥0∞) (h₁ : e₁ ≠ ⊤)
    (hActivity : ENNReal.ofReal q * e₀ ≤ (2 : ℝ≥0∞)⁻¹) :
    (∑' r : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * q^(r+1)) * (e₀^r * e₁^2)) ≠ ⊤ := by
  let a := ENNReal.ofReal q * e₁^2
  have hPrice (r : ℕ) :
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * q^(r+1)) * (e₀^r * e₁^2) ≤
        a * ((2 : ℝ≥0∞)⁻¹)^r := by
    have hQuarter : (4 : ℝ)⁻¹ ^ (r+3) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ ≤ ENNReal.ofReal (q^(r+1)) * (e₀^r * e₁^2) := by
        apply mul_le_mul' (ENNReal.ofReal_le_ofReal _) le_rfl
        exact mul_le_of_le_one_left (pow_nonneg hq _) hQuarter
      _ = a * (ENNReal.ofReal q * e₀)^r := by
        rw [ENNReal.ofReal_pow hq, pow_succ, mul_pow]
        dsimp [a]
        ring
      _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hActivity r)
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hPrice)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.pow_ne_top h₁)) (by norm_num)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
