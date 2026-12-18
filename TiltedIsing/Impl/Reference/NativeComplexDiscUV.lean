-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeComplexDisc
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.Reference.NativeUVProbeLimit
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic

/-! # The one-source complex disc with the UV restart supplied -/

public section

open Finset Metric Set

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 Packet7R1

/-- The UV density calibration has a common bound on the selected disc. -/
theorem selectedNativeUVRestart_close
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A : ℝ, 0 < d ∧ 0 < A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) w g, g ∈ ball (0 : ℂ) d →
        ‖packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 w - 1‖ ≤
          A * ‖g‖ := by
  obtain ⟨d₀, A, hd₀, hA, hUV⟩ := selectedNativeUVInteraction_probe_tendsto_uniform P
  obtain ⟨d₁, B, hd₁, hB, hKin⟩ := selectedNativeUV_kinetic_le P
  let d := min d₀ (min d₁ (1 / (2 * B)))
  refine ⟨d, 2 * (A+B), lt_min hd₀ (lt_min hd₁ (by positivity)), by positivity, ?_⟩
  intro i w g hg
  have hg' := mem_ball_zero_iff.mp hg
  obtain ⟨H, p, hInt, hp, hBound⟩ := hUV i g
    (mem_ball_zero_iff.mpr (hg'.trans_le (min_le_left ..))) w
  have hRatio := (hKin i g (hg'.trans_le ((min_le_right ..).trans (min_le_left ..)))).1
  refine nativeComplexOutgoingDensity_zero_close_of_uvInteractionLimit
    (packet7C3SelectedChart P i) g w H hInt hp hBound ?_ ?_
  · change ‖1 + nativeStepRatio (packet7C3SelectedChart P i) g 0 - 1‖ ≤ B * ‖g‖
    simpa only [add_sub_cancel_left] using hRatio
  · have h := hg'.le.trans ((min_le_right ..).trans (min_le_right ..))
    calc
      B * ‖g‖ ≤ B * (1 / (2 * B)) := mul_le_mul_of_nonneg_left h hB.le
      _ = 1 / 2 := by field_simp

/-- The native initial column can use both UV divisions on one common disc.
The inverse calibration costs at most two. -/
theorem selectedNativeUVRestart_initialColumn_guards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) w g, g ∈ ball (0 : ℂ) d →
        let D := packet7C3SelectedChart P i
        nativeDivisor D g 0 ≠ 0 ∧
        packet7C3ComplexOutgoingDensity D g 0 w ≠ 0 ∧
        ‖(packet7C3ComplexOutgoingDensity D g 0 w)⁻¹‖ ≤ 2 := by
  obtain ⟨d₀, C, hd₀, hC, hClose⟩ := selectedNativeUVRestart_close P
  obtain ⟨d₁, B, hd₁, hB, hKin⟩ := selectedNativeUV_kinetic_le P
  let d := min d₀ (min d₁ ((1 / 2) / C))
  refine ⟨d, lt_min hd₀ (lt_min hd₁ (by positivity)), ?_⟩
  intro i w g hg D
  have hg' := mem_ball_zero_iff.mp hg
  have h₀ := hClose i w g (mem_ball_zero_iff.mpr (hg'.trans_le (min_le_left ..)))
  have h₁ := hKin i g (hg'.trans_le ((min_le_right ..).trans (min_le_left ..)))
  have hsmall : C * ‖g‖ ≤ 1 / 2 := by
    rw [mul_comm, ← le_div_iff₀ hC]
    exact hg'.le.trans ((min_le_right ..).trans (min_le_right ..))
  let q := packet7C3ComplexOutgoingDensity D g 0 w
  have hnorm : 1 / 2 ≤ ‖q‖ := by
    have h := norm_add_le (1 - q) q
    rw [sub_add_cancel, norm_one, norm_sub_rev] at h
    have hdist : ‖q - 1‖ ≤ 1 / 2 := h₀.trans hsmall
    linarith only [h, hdist]
  have hpos : 0 < ‖q‖ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hnorm
  refine ⟨h₁.2.2, norm_pos_iff.mp hpos, ?_⟩
  rw [norm_inv, inv_le_iff_one_le_mul₀ hpos]
  linarith only [hnorm]

/-- On the selected charts, the signed-lag export uses the common UV
restart estimate and the remaining ordinary and signed path inputs. -/
theorem packet7C3NativeOneSourceComplexDisc_of_selected_signed_lags
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    let ι := W.weights × DressedSourceParameter s.val b
    let D : ι → AdaptedInfraredCutoffData := packet7C3SelectedChart P
    ∀ (K : ι → ℤˣ → ℕ → ℕ → ℂ → ℂ) {d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    (hAllDepthComparison : ∀ i,
      (∀ g : ℝ, |g| < d → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
        ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
      (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 d)) ∧
      ∀ j g, g ∈ ball (0 : ℂ) d →
        ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
        ‖nativeCarry (D i) (j + 1) g - nativeCarry (D i) j g‖ ≤
          A * ‖g‖ * decay (1 / 2) ^ j)
    (hSignedRows : ∀ i w g, g ∈ ball (0 : ℂ) d → ∀ j,
      packet7C3ComplexDensity (D i) g (j + 1) w =
        nativeCarry (D i) j g * packet7C3ComplexDensity (D i) g j w +
          ∑ l ∈ range (j + 1), K i w j l g * packet7C3ComplexDensity (D i) g (j - l) w)
    (hLagHolomorphic : ∀ i w j l, l ≤ j → DifferentiableOn ℂ (K i w j l) (ball 0 d))
    (hOneSourcePath : ∀ i w j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i w j l g‖ ≤ A * ‖g‖ * decay (3 / 4) ^ l)
    (hShiftedPaths : ∀ i w j l, l ≤ j → ∀ g ∈ ball (0 : ℂ) d,
      ‖K i w (j + 1) l g - K i w j l g‖ ≤
        A * ‖g‖ * decay (1 / 8) ^ l *
          (decay (5 / 8) ^ j +
            ∑ h ∈ range (j + 1), decay (5 / 8) ^ (j - h) * decay (1 / 2) ^ h))
    (hLagReflection : ∀ i w j l, l ≤ j → ∀ g : ℝ, |g| < d → (K i w j l g).im = 0),
    ∃ r rho, r ≤ d ∧ Packet7C3NativeOneSourceComplexDisc D r rho := by
  intro ι D K d A hd hA hAllDepthComparison hSignedRows hLagHolomorphic hOneSourcePath
    hShiftedPaths hLagReflection
  obtain ⟨dUV, AUV, hdUV, hAUV, hUVRestart⟩ := selectedNativeUVRestart_close P
  let δ := min d dUV
  let C := max A AUV
  have hδ : 0 < δ := lt_min hd hdUV
  have hC : 0 < C := hA.trans_le (le_max_left ..)
  have hd₁ : δ ≤ d := min_le_left ..
  have hd₂ : δ ≤ dUV := min_le_right ..
  have hsub : ball (0 : ℂ) δ ⊆ ball 0 d := ball_subset_ball hd₁
  have hscale (g : ℂ) : A * ‖g‖ ≤ C * ‖g‖ :=
    mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _)
  obtain ⟨r, rho, hr, h⟩ := packet7C3NativeOneSourceComplexDisc_of_signed_lags D K hδ hC
    (fun i w g hg => (hUVRestart i w g (ball_subset_ball hd₂ hg)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)))
    (fun i => ⟨fun g hg => (hAllDepthComparison i).1 g (hg.trans_le hd₁),
      fun j => ((hAllDepthComparison i).2.1 j).mono hsub, fun j g hg =>
        let ⟨hnear, hdiff⟩ := (hAllDepthComparison i).2.2 j g (hsub hg)
        ⟨hnear.trans (hscale g), hdiff.trans
          (mul_le_mul_of_nonneg_right (hscale g) (pow_nonneg (decay_pos _).le _))⟩⟩)
    (fun i w g hg => hSignedRows i w g (hsub hg))
    (fun i w j l hlj => (hLagHolomorphic i w j l hlj).mono hsub)
    (fun i w j l hlj g hg => (hOneSourcePath i w j l hlj g (hsub hg)).trans
      (mul_le_mul_of_nonneg_right (hscale g) (pow_nonneg (decay_pos _).le _)))
    (fun i w j l hlj g hg => (hShiftedPaths i w j l hlj g (hsub hg)).trans (by
      have h₁ : 0 ≤ decay (1 / 8) ^ l := pow_nonneg (decay_pos _).le _
      have h₂ : 0 ≤ decay (5 / 8) ^ j +
          ∑ h ∈ range (j + 1), decay (5 / 8) ^ (j - h) * decay (1 / 2) ^ h := by
        exact add_nonneg (pow_nonneg (decay_pos _).le _)
          (Finset.sum_nonneg fun h _ => mul_nonneg (pow_nonneg (decay_pos _).le _)
            (pow_nonneg (decay_pos _).le _))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hscale g) h₁) h₂))
    (fun i w j l hlj g hg => hLagReflection i w j l hlj g (hg.trans_le hd₁))
  exact ⟨r, rho, hr.trans hd₁, h⟩

end TiltedIsing.Impl.Reference
