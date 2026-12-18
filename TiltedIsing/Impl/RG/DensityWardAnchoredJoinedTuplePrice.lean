-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredSeparateTuplePrice

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1

/-- The extra factor for the successor ordinary order preserves the
area-normalized tuple price. Both source slots may lie on the same vertex. -/
theorem p8TerminalAnchoredJoinedTuple_variation_le_of_wordPrices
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
      ((((r+1 : ℕ) : ℝ)⁻¹ * ((r.factorial : ℝ)⁻¹ * c^2)) •
        p8TerminalAnchoredTuple D g j L β dirs keep U).variation univ ≤
        ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * (B/G)^(r+1)) * ∏ k, E k := by
  obtain ⟨B, κ₀, hB, hκ₀, hPrice⟩ := p8TerminalAnchoredSeparateTuple_variation_le_of_wordPrices P
  refine ⟨B, κ₀, hB, hκ₀, ?_⟩
  intro i g j r L hL D c T R G _ _ κ ρ hκ hk hρ hz f src β dirs hd hf keep U _ E hE
  let a : ℝ := ((r+1 : ℕ) : ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos r)
  have h := hPrice i g j r L hL κ ρ hκ hk hρ hz β dirs hd hf keep U E hE
  rw [← smul_smul, VectorMeasure.variation_smul, Measure.smul_apply, Measure.nnreal_smul_coe_apply]
  change ‖a‖ₑ * _ ≤ _
  rw [← ofReal_norm, Real.norm_of_nonneg ha]
  exact (mul_le_mul' (ENNReal.ofReal_le_one.mpr ha₁) h).trans_eq (one_mul _)

/-- One finite joined price and a small ordinary activity give a
summable budget across all successor orders. -/
theorem wardAnchoredJoinedOrder_prices_summable
    (q : ℝ) (hq : 0 ≤ q) (e M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hActivity : ENNReal.ofReal ((4 : ℝ)⁻¹ * q) * e ≤ (2 : ℝ≥0∞)⁻¹) :
    (∑' r : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * q^(r+1)) * (e^(r+1) * M)) ≠ ⊤ := by
  have hPrice (r : ℕ) :
      ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * q^(r+1)) * (e^(r+1) * M) ≤
        M * ((2 : ℝ≥0∞)⁻¹)^r := by
    have hEq :
        ENNReal.ofReal ((4 : ℝ)⁻¹^(r+3) * q^(r+1)) * (e^(r+1) * M) =
          ENNReal.ofReal ((4 : ℝ)⁻¹^2) * (ENNReal.ofReal ((4 : ℝ)⁻¹*q) * e)^(r+1) * M := by
      rw [show r+3 = 2+(r+1) by omega, pow_add]
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_pow, mul_pow]
      ring
    rw [hEq]
    have hQuarter : ENNReal.ofReal ((4 : ℝ)⁻¹^2) ≤ 1 := ENNReal.ofReal_le_one.mpr (by norm_num)
    calc
      _ ≤ 1 * ((2 : ℝ≥0∞)⁻¹)^(r+1) * M :=
        mul_le_mul' (mul_le_mul' hQuarter (pow_le_pow_left' hActivity _)) le_rfl
      _ = ((2 : ℝ≥0∞)⁻¹)^r * (((2 : ℝ≥0∞)⁻¹) * M) := by rw [one_mul, pow_succ, mul_assoc]
      _ ≤ ((2 : ℝ≥0∞)⁻¹)^r * (1 * M) := by gcongr; norm_num
      _ = _ := by rw [one_mul, mul_comm]
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hPrice)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top hM (by norm_num)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
