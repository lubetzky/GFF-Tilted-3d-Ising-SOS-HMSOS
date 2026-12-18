-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneKineticDecay
public import TiltedIsing.Impl.Reference.PositionPlanePureSeed
public import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import Mathlib.Tactic

/-! # The scalar endpoint estimate from signed plane readouts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Once the two kinetic readouts are identified, the common-history plane
difference estimate controls the scalar endpoint on the prescribed prefix.
The coefficient is fixed by the shell constants, degree weight and mass bound. -/
theorem selectedPositionPlaneTrack_scalarEndpoint_le_of_kineticReadouts
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ N κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 ≤ N ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
    ENNReal.ofReal (512 * Γ / ρ^2 * nativePositionPlaneTrimConstant κ) ≤ 1/25 →
    ∀ B : ℝ, 0 ≤ B →
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ)
      (seed : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2),
      let D := packet7C3SelectedChart P i
      let base := nativePositionOrdinaryTrackSeedLabels
      let labels (j : ℕ) := (nativePositionTrackLabels base j).2
      let R (j : ℕ) : ℝ := ((2 : ℝ)^j)⁻¹
      let U := nativePositionPlaneTrack base D g w 0 seed
      let V := nativePositionPlaneTrack base D g w 0 (nativePositionPlanePureQuarticSeed D g)
      let mass (j : ℕ) (Y : NativePositionWords (labels j)) :=
        nativeJetPlaneFamilyMass ((labels j).degree 0) κ ρ (R j) (R j)
          ((labels j).directions 0) (Y 0)
      let M := ENNReal.ofReal (B * ‖g‖)
      let S (j : ℕ) := criticalComplexPrefixScalar D j
        (fun k => packet7C3ComplexQuartic D k.val g, fun k => nativeStepRatio D g k.val)
      ENNReal.ofReal θ * M ≤ 1/2 →
      320 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * M ≤ 1/25 →
      (∀ j, ‖nativeStepRatio D g j‖ ≤ 1/2) →
      (∀ j, ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 201/200) →
      (∀ j, mass j (U j) + mass j (V j) ≤ M) →
      (∀ j l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(U j 1 l).variation) < ⊤) →
      (∀ j l, (∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂(V j 1 l).variation) < ⊤) →
      (∀ j, nativeStepRatio D g (j+1) =
        -(Complex.I * nativePositionKineticContactSeriesP (labels j) D g j (U j))) →
      (∀ j, S j = -(Complex.I * nativePositionKineticContactSeriesP (labels j) D g j (V j))) →
      ∀ j, ‖nativeStepRatio D g (j+1) - S j‖ ≤
        (72 * ((ρ/2)^2)⁻¹ * (N + 20) * B / decay (3/4)) * ‖g‖ * decay (3/4)^j := by
  obtain ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, hTrack⟩ :=
    selectedPositionPlaneTrack_kineticDifference_le_of_mass P
  refine ⟨θ, Γ, N, κ₀, hθ, hΓ, hN, hκ₀, ?_⟩
  intro κ hκ hcap ρ hρ hρΓ htrim B hB i g w seed D base labels R U V mass M S
    hsmall hcouple hz hDiv hmass hU hV hactual hpure j
  have hdirs m l k : (base.2.directions m l k).length ≤ 2 := Nat.zero_le _
  have hM : M < ⊤ := ENNReal.ofReal_lt_top
  have h := hTrack κ hκ hcap ρ hρ hρΓ htrim M hM hsmall hcouple i g w base seed
    (nativePositionPlanePureQuarticSeed D g) hdirs hz hDiv hmass hU hV j
  let σ := decay (3/4)
  let C : ℝ := 72 * ((ρ/2)^2)⁻¹ * (N + 20)
  have hσ : 0 < σ := decay_pos _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have he : ‖nativePositionKineticContactSeriesP (labels j) D g j (U j) -
      nativePositionKineticContactSeriesP (labels j) D g j (V j)‖ₑ ≤
      ENNReal.ofReal (C * (B * ‖g‖ * σ ^ (j-1))) := by
    have hρ' : 0 ≤ ((ρ/2)^2)⁻¹ := by positivity
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (mul_nonneg hB (norm_nonneg g)),
      ENNReal.ofReal_pow hσ.le]
    unfold C
    rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hρ'),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 72),
      ENNReal.ofReal_add hN (by norm_num)]
    simpa [M] using h
  have hr : ‖nativePositionKineticContactSeriesP (labels j) D g j (U j) -
      nativePositionKineticContactSeriesP (labels j) D g j (V j)‖ ≤
      C * (B * ‖g‖ * σ ^ (j-1)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rwa [ofReal_norm]
  rw [hactual j, hpure j]
  simp only [← neg_mul, ← mul_sub, norm_mul, norm_neg, Complex.norm_I, one_mul]
  refine hr.trans ?_
  change C * (B * ‖g‖ * σ ^ (j-1)) ≤ C * B / σ * ‖g‖ * σ ^ j
  cases j with
  | zero =>
    simp only [Nat.zero_sub, pow_zero, mul_one]
    have hσ₁ : σ ≤ 1 := (decay_lt_one (by norm_num)).le
    rw [div_mul_eq_mul_div, le_div_iff₀ hσ]
    calc
      C * (B * ‖g‖) * σ ≤ C * (B * ‖g‖) * 1 :=
        mul_le_mul_of_nonneg_left hσ₁ (by positivity)
      _ = C * B * ‖g‖ := by ring
  | succ j =>
    rw [Nat.add_sub_cancel, pow_succ]
    apply le_of_eq
    field_simp [hσ.ne']

end TiltedIsing.Impl.Reference.Packet7R1
