-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTwoRootConnectedTuple
import TiltedIsing.Impl.RG.WardTwoRootSeriesBudget
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 Packet7R1 GMT20Parameters TwoBlock

/-- The positive retained rows have the same ordinary-order and
two-root engineering prices as the fully contracted scalar rows. -/
theorem selectedWardTwoRootConnectedTuple_geometricMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 → ∀ L : ℝ, 1 ≤ R*L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {n m : ℕ} {f src : Fin (n+2) → ℕ} (β : ∀ i, Fin (f i) → Bool × Bool)
          (dirs : ∀ i, Fin (f i) → List (Fin 2)), (∀ i l, (dirs i l).length ≤ 2) →
        ∀ (keep : Fin m → Σ i, Fin (src i)) (inputScale : Fin (n+2) → ℂ)
          (ρ A : ℝ), 0 ≤ ρ → ρ*Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        ∀ (U : ∀ i, VectorMeasure (Slots (f i) (src i)) ℂ)
          [∀ i, IsFiniteMeasure (U i).variation],
          let row (K : NativePositionRetainedSubset f β) :=
            wardTwoRootSubsetCoefficient D g j L K dirs keep U inputScale
          let w (i : Fin (n+2)) := ‖inputScale i^(f i/2)‖ₑ *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation
          let b (i : Fin (n+2)) := ENNReal.ofReal
            (A^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) * w i
          let e (i : Fin (n+2)) := ENNReal.ofReal
            (A^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2) * w i
          (∀ K, IsFiniteMeasure (row K).variation) ∧
          (∑' K, rootedJetMass T κ ρ (R/2) (K.directions dirs) (row K)) ≤
            (n+1 : ℝ≥0∞) * ENNReal.ofReal θ^(n+1) * (b 0 * b 1 * ∏ i : Fin n, e i.succ.succ) := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, _, hκ₀, hTuple⟩ := selectedWardTwoRootConnectedTuple_mass_le P
  have hΓ₀ : 0 < Γ := zero_lt_one.trans_le hΓ
  refine ⟨2*(B/Γ), Γ, κ₀, by positivity, hΓ, hκ₀, ?_⟩
  intro i g j D R hz L hrL T _ _ _ κ hκ hcap n m f src β dirs hDirs keep inputScale ρ A hρ hA U _
    row w b e
  obtain ⟨hFin, hMass⟩ := hTuple i g j hz L hrL κ hκ hcap β dirs hDirs keep inputScale ρ A hρ hA U
  refine ⟨hFin, hMass.trans ?_⟩
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hA₀ : 0 ≤ A := (add_nonneg (mul_nonneg hρ (Real.sqrt_nonneg _)) (by positivity)).trans hA
  let M (i : Fin (n+2)) := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ
    (fun l => R • y l) ∂(U i).variation
  have h := wardTwoRoot_engineeringWeight_le f (fun i => ordinaryJetOrder (dirs i))
    R A (B/Γ) hR hA₀ (div_nonneg hB.le hΓ₀.le) M ((n+1 : ℕ) : ℂ) inputScale
  have hFact : ((n+1 : ℕ) : ℂ) * (((n+1).factorial : ℕ) : ℂ)⁻¹ = (n.factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, ← mul_assoc,
      mul_comm ((n+1 : ℕ) : ℂ) ((n.factorial : ℂ)⁻¹), mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), mul_one]
  have hNorm : ‖((n+1 : ℕ) : ℂ)‖ₑ = (n+1 : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  dsimp only at h
  rw [hFact, hNorm] at h
  refine Eq.trans_le ?_ h
  generalize (∏ i, M i) = M₀
  generalize ENNReal.ofReal (R^2) = A₀
  generalize ‖(n.factorial : ℂ)⁻¹ * ∏ i, inputScale i^(f i/2)‖ₑ = B₀
  generalize ENNReal.ofReal ((Real.sqrt R)^(∑ i, f i) * R^(∑ i, ordinaryJetOrder (dirs i)) /
    R^(2*(n+1))) = C₀
  generalize ENNReal.ofReal ((n.factorial : ℝ) / 4^((n+1)+1) * (B/Γ)^(n+1) * A^(∑ i, f i)) = D₀
  ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
