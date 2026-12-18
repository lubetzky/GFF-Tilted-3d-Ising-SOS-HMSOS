-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedArity
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Joint degree and nonlinear arity budget of the centered pair -/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters

/-- Absolute summation of the nonlinear outgoing pair placements on the
first shell. Each input index can include its degree, ordered colors,
bare coupling order and coefficient type. The original arity factorial
pays the branching factorial before summing the arities. -/
theorem selectedCenteredZeroOccupiedPair_nonlinear_sum_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ μ κ : ℝ, 1 ≤ Γ ∧ 0 < μ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
        {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let t := c/2
        let T := t*L
        ‖nativeStepRatio D g 0‖ ≤ 1/2 → ‖adaptedMode L (0,0)‖ ≤ c →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ [Fact (0 < T)] {I : Type*} (d : I → ℕ) (β : ∀ l, Fin (d l) → Bool × Bool)
          (U : ∀ l, VectorMeasure ((Fin (d l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation],
        ∀ A : ℝ, 1 + 4 * Real.sqrt Γ ≤ A →
          let mass := ∑' l, ENNReal.ofReal (A^(d l)) * (U l).variation Set.univ
          let θ := ENNReal.ofReal (μ/Γ)
          θ * mass ≤ (2 : ℝ≥0∞)⁻¹ →
          let F (n : ℕ) (l : Fin (n+2) → I) : ℝ≥0∞ := by
            classical
            exact ∑ k : {k : (∀ i, Fin (d (l i)) → Option (Fin 2)) // referenceUV_hasUniquePlacementLabels k},
              nativeCenteredRestoredPairPlacementMass D g w L 0 x τ
                (fun i => β (l i)) k (fun i => U (l i))
          let C := ENNReal.ofReal (‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc))
          (∀ n, ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * (∑' l, F n l) ≤
            C * (2 * θ * mass^2) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
          (∑' n, ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * ∑' l, F n l) ≤
            C * (4 * θ * mass^2) := by
  classical
  obtain ⟨Γ, μ, κ, hΓ, hμ, hκ, H⟩ := selectedCenteredZeroOccupiedPair_placements_le P
  refine ⟨Γ, μ, κ, hΓ, hμ, hκ, ?_⟩
  intro i g w L hL x τ D Q c t T hz hp hτ hn _ I d β U _ A hA mass θ hsmall F C
  let K (n : ℕ) : ℝ := 2 * (n.factorial : ℝ) / 4^(n+2) * (μ/Γ)^(n+1)
  let B (l : I) := ENNReal.ofReal (A^(d l)) * (U l).variation Set.univ
  have hθ₀ : 0 ≤ μ/Γ := div_nonneg hμ.le (zero_le_one.trans hΓ)
  have hArity (n : ℕ) : (∑' l, F n l) ≤ C * ENNReal.ofReal (K n) * mass^(n+2) := by
    calc
      _ ≤ ∑' l : Fin (n+2) → I, (C * (∏ j, B (l j))) * ENNReal.ofReal (K n) :=
        ENNReal.tsum_le_tsum fun l => H i g w hL x τ hz hp hτ hn n (d ∘ l)
          (fun j => β (l j)) (fun j => U (l j)) A hA
      _ = C * ENNReal.ofReal (K n) * mass^(n+2) := by
        simp_rw [mul_right_comm C, ENNReal.tsum_mul_left]
        rw [tsum_pi_product (fun _ : Fin (n+2) => B), Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
  have hfactor (n : ℕ) :
      ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * ENNReal.ofReal (K n) ≤ 2 * θ^(n+1) := by
    have hNat : (n.factorial : ℝ) ≤ (n+2).factorial := by
      exact_mod_cast Nat.factorial_le (by omega : n ≤ n+2)
    have hp : 1 ≤ (4 : ℝ)^(n+2) := one_le_pow₀ (by norm_num)
    have hc : 0 < ((n+2).factorial : ℝ) := by positivity
    have h0 : (2 * (n.factorial : ℝ) / 4^(n+2)) ≤ 2 * (n+2).factorial := by
      exact (div_le_self (by positivity) hp).trans (mul_le_mul_of_nonneg_left hNat (by norm_num))
    have h1 : ((↑(n+2).factorial : ℝ)⁻¹) * (2 * (n.factorial : ℝ) / 4^(n+2)) ≤ 2 := by
      rw [inv_mul_le_iff₀ hc, mul_comm _ (2 : ℝ)]
      exact h0
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    have htwo : ENNReal.ofReal 2 = 2 := by norm_num
    rw [← htwo, show θ = ENNReal.ofReal (μ/Γ) from rfl, ← ENNReal.ofReal_pow hθ₀,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [K]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hθ₀ _)
  have hterm (n : ℕ) : ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹) * (∑' l, F n l) ≤
      C * (2 * θ * mass^2) * (2 : ℝ≥0∞)⁻¹ ^ n := by
    let a := ENNReal.ofReal ((↑(n+2).factorial : ℝ)⁻¹)
    calc
      _ ≤ a * (C * ENNReal.ofReal (K n) * mass^(n+2)) :=
        mul_le_mul' le_rfl (hArity n)
      _ = C * ((a * ENNReal.ofReal (K n)) * mass^(n+2)) := by ac_rfl
      _ ≤ C * (2 * θ^(n+1) * mass^(n+2)) :=
        mul_le_mul' le_rfl (mul_le_mul' (hfactor n) le_rfl)
      _ = C * (2 * θ * mass^2) * (θ*mass)^n := by
        rw [pow_succ θ, pow_add mass, mul_pow]
        ring
      _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' hsmall _)
  refine ⟨hterm, ?_⟩
  calc
    _ ≤ ∑' n, C * (2 * θ * mass^2) * (2 : ℝ≥0∞)⁻¹ ^ n := ENNReal.tsum_le_tsum hterm
    _ = _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      have h : (4 : ℝ≥0∞) = 2*2 := by norm_num
      rw [h]
      ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
