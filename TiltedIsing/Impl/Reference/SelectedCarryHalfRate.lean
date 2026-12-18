-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeScalarEndpoint
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.PrescribedScalarAdjacent
import TiltedIsing.Impl.Reference.JointStepGuards
import Mathlib.Tactic

/-! # Adjacent native carries from the prepared kinetic endpoint estimate -/

public section

open Metric

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The signed endpoint error, quartic half-rate and pure coordinate marks
give the quantitative carry bounds on one smaller complex disc. -/
theorem selectedNativeCarry_halfRate_of_scalarEndpoint (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (d F Q H : ℝ), 0 < d → 0 ≤ F → 0 ≤ Q → 0 ≤ H →
        let D := packet7C3SelectedChart P
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖nativeStepRatio (D i) g j‖ ≤ H * ‖g‖) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖packet7C3ComplexQuartic (D i) j g‖ ≤ Q * ‖g‖) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖packet7C3ComplexQuartic (D i) (j+1) g -
          packet7C3ComplexQuartic (D i) j g‖ ≤ Q * ‖g‖ * decay (1/2)^j) →
        (∀ i g, g ∈ ball (0 : ℂ) d → ∀ j, ‖nativeStepRatio (D i) g (j+1) -
          criticalComplexPrefixScalar (D i) j
            (fun k => packet7C3ComplexQuartic (D i) k.val g, fun k => nativeStepRatio (D i) g k.val)‖ ≤
              F * ‖g‖ * decay (3/4)^j) →
        ∃ δ A : ℝ, 0 < δ ∧ δ ≤ d ∧ 0 < A ∧
          ∀ i g, g ∈ ball (0 : ℂ) δ → ∀ j,
            ‖nativeDivisor (D i) g j - 1‖ < 1 ∧
            ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
            ‖nativeCarry (D i) (j+1) g - nativeCarry (D i) j g‖ ≤
              A * ‖g‖ * decay (1/2)^j := by
  obtain ⟨S, r, η, Kq, Kz, hS, hr, hη, hKq, hKz, hMarks⟩ :=
    selectedPrescribedScalar_adjacent_le support hsupport
  let σ := decay (3/4)
  let gap := 1 - decay (1/4)
  have hσ : 0 < σ := decay_pos _
  have hgap : 0 < gap := sub_pos.mpr (decay_lt_one (by norm_num))
  let e := min r (Real.sqrt (σ * gap / (2*Kz)))
  have he : 0 < e := lt_min hr (Real.sqrt_pos.2 (by positivity))
  let B := Kq * e
  let C := Kz * e^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hFeedback : (C/σ)/gap ≤ 1/2 := by
    have hsq : e^2 ≤ σ * gap / (2*Kz) := by
      have h := pow_le_pow_left₀ he.le (min_le_right r (Real.sqrt (σ * gap / (2*Kz)))) 2
      rwa [Real.sq_sqrt (by positivity)] at h
    have hh := (le_div_iff₀ (show 0 < 2*Kz by positivity)).mp hsq
    rw [div_le_iff₀ hgap, div_le_iff₀ hσ]
    dsimp [C]
    linarith only [hh, show e^2 * (2*Kz) = 2 * (Kz * e^2) by ring,
      show 1/2 * gap * σ = σ * gap / 2 by ring]
  refine ⟨S, hS, ?_⟩
  intro W b s P hcap d F Q H hd hF hQ hH D hz hq hqInc hEnd
  let δ := min d (min (e/(Q+1)) ((min η (1/2))/(H+1)))
  have hδ : 0 < δ := lt_min hd (lt_min (by positivity)
    (div_pos (lt_min hη (by norm_num)) (by positivity)))
  let J := F*(1+σ) + B*σ*Q + C*(2*H)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  let A := 1 + 2*H + 8*(J + B*Q/gap)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨δ, A, hδ, min_le_left .., hA, ?_⟩
  intro i g hg j
  have hg' := mem_ball_zero_iff.mp hg
  have hgd : g ∈ ball (0 : ℂ) d := mem_ball_zero_iff.mpr (hg'.trans_le (min_le_left ..))
  let q k := packet7C3ComplexQuartic (D i) k g
  let z := nativeStepRatio (D i) g
  let U := nativeDivisor (D i) g
  have hqSmall k : ‖q k‖ ≤ e :=
    (hq i g hgd k).trans (by
      have h := (lt_div_iff₀ (show 0 < Q+1 by positivity)).1
        (hg'.trans_le ((min_le_right ..).trans (min_le_left ..)))
      nlinarith only [h, norm_nonneg g, mul_add ‖g‖ Q 1, mul_one ‖g‖])
  have hzSmall k : ‖z k‖ ≤ min η (1/2) :=
    (hz i g hgd k).trans (by
      have h := (lt_div_iff₀ (show 0 < H+1 by positivity)).1
        (hg'.trans_le ((min_le_right ..).trans (min_le_right ..)))
      nlinarith only [h, norm_nonneg g, mul_add ‖g‖ H 1, mul_one ‖g‖])
  have hDiff : ‖z 1 - z 0‖ ≤ (2*H) * ‖g‖ := by
    have h := (norm_sub_le (z 1) (z 0)).trans (add_le_add (hz i g hgd 1) (hz i g hgd 0))
    linarith only [h]
  have hU k : nativeDivisor (D i) g k = 1 + z k := nativeDivisor_eq_one_add_stepRatio _ _ _
  have hNear k : ‖U k - 1‖ = ‖z k‖ := by
    change ‖nativeDivisor (D i) g k - 1‖ = _
    rw [hU, add_sub_cancel_left]
  have hLow k : 1/2 ≤ ‖U k‖ := by
    have ht := norm_sub_le (U k) (U k - 1)
    rw [sub_sub_cancel, norm_one, hNear] at ht
    linarith only [ht, (hzSmall k).trans (min_le_right ..)]
  have hPure k := hMarks W s b P hcap i e he (min_le_left ..) q z k
    (fun l _ => hqSmall l) (fun l _ => (hzSmall l).trans (min_le_left ..))
  have hKinetic := nativeDivisor_adjacent_le_of_scalarEndpoint_and_pureComparison q z
    (criticalComplexPrescribedScalar (D i) q z) F B C Q (2*H) ‖g‖ hB hC
    (hq i g hgd 0) hDiff
    (fun k => by rw [prescribed_eq_prefix]; exact hEnd i g hgd k) hPure
  have hInc := nativeCarry_increment_le_of_kinetic_history_comparison hJ hB
    (div_nonneg hC hσ.le) hQ hFeedback (fun k => hLow (k+1)) (hqInc i g hgd)
    (fun k => by simpa only [hU] using hKinetic k) j
  have hPos k : 0 < ‖U k‖ := (by norm_num : (0 : ℝ) < 1/2).trans_le (hLow k)
  have hClose : ‖nativeCarry (D i) j g - 1‖ ≤ 2*H*‖g‖ := by
    change ‖(U (j+1))⁻¹ - 1‖ ≤ _
    have hEq : ‖(U (j+1))⁻¹ - (1 : ℂ)‖ = ‖z (j+1)‖ / ‖U (j+1)‖ := by
      calc
        _ = ‖(U (j+1))⁻¹ - (1 : ℂ)⁻¹‖ := by rw [inv_one]
        _ = _ := by
          rw [inv_sub_inv (norm_pos_iff.mp (hPos _)) one_ne_zero,
            mul_one, norm_div, norm_sub_rev, hNear]
    rw [hEq]
    apply (div_le_iff₀ (hPos _)).mpr
    exact (hz i g hgd _).trans (by
      have h := mul_le_mul_of_nonneg_left (hLow (j+1)) (show 0 ≤ 2*H*‖g‖ by positivity)
      linarith only [h])
  refine ⟨?_, hClose.trans ?_, hInc.trans ?_⟩
  · rw [hNear]
    exact ((hzSmall j).trans (min_le_right ..)).trans_lt (by norm_num)
  · apply mul_le_mul_of_nonneg_right _ (norm_nonneg g)
    dsimp [A]
    linarith only [show 0 ≤ 8*(J + B*Q/gap) by positivity]
  · apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ (norm_nonneg g))
      (pow_nonneg (decay_pos _).le _)
    dsimp [A]
    linarith only [hH]

end TiltedIsing.Impl.Reference.Packet7R1
