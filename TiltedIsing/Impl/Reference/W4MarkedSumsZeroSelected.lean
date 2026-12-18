-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4OrdinaryBulkCap
public import TiltedIsing.Impl.Reference.SelectedMarkedUVEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeKernelRootReassembly
import Mathlib.Tactic

/-! # Shell-zero marked sums of the selected physical endpoints -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The divisor at the first step is close to one on the disc of small
first ratio. -/
theorem nativeDivisor_zero_inv_norm_le (G : AdaptedInfraredCutoffData) (g : ℂ)
    (h : ‖packet7C3SelectedNativeRatios G g 0‖ ≤ 1 / 96) :
    ‖(nativeDivisor G g 0)⁻¹‖ ≤ 17 / 16 := by
  have hd : nativeDivisor G g 0 = 1 + packet7C3SelectedNativeRatios G g 0 := rfl
  have hlow : (95 / 96 : ℝ) ≤ ‖nativeDivisor G g 0‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (-packet7C3SelectedNativeRatios G g 0)
    rw [sub_neg_eq_add, norm_neg, norm_one, ← hd] at h1
    linarith
  rw [norm_inv]
  calc
    (‖nativeDivisor G g 0‖)⁻¹ ≤ (95 / 96 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ ≤ 17 / 16 := by norm_num

/-- The numerical reserve of the one-step marked estimate, for the degree
weight `16 √cΓ + 1`. -/
theorem packet7W4_reserve_of_degreeWeight (cΓ : ℝ) (hcΓ : 0 < cΓ) :
    (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / (16 * Real.sqrt cΓ + 1)) ≤ 1 := by
  have hs : 0 < Real.sqrt cΓ := Real.sqrt_pos.mpr hcΓ
  have h2 : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
    rw [norm_one, mul_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_eq_rpow]
    have h : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      exact (Real.le_sqrt' (by norm_num)).mpr (by norm_num)
    calc
      (Real.sqrt 2)⁻¹ ≤ (4 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = 3 / 4 := by norm_num
  have h3 : Real.sqrt cΓ / (16 * Real.sqrt cΓ + 1) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- The marked seed of the selected endpoint has a finite norm uniformly on a
coupling disc, at every degree weight and for every spatial exponent below a
threshold. This is the single marked input of the shell-zero marked sums. -/
@[expose] def MarkedSeedNormBound (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η r M : ℝ, 0 < η ∧ 0 < r ∧ 0 ≤ M ∧
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ η → ∀ g ∈ ball (0 : ℂ) r,
      (markedUVRaw (packet7C3SelectedChart P i) g w).normAt κ ρ
        (infraredScale (packet7C3SelectedChart P i).shell 0) ≤ ENNReal.ofReal M

/-- The shell-zero marked sums of the selected physical endpoints follow from
the marked seed norm bound; the ordinary input bound is proved above. -/
theorem packet7W4_markedSums_zero_selected_of_markedSeedNormBound
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ)
    (hMarked : MarkedSeedNormBound P i w) :
    ∃ r > 0, ∀ g ∈ ball (0 : ℂ) r,
      MarkedSums (packet7C3SelectedChart P i)
        (fun z => selectedOrdinaryUVEndpoint P i z)
        (packet7C3SelectedMarkedUVEndpoint (packet7C3SelectedChart P i)) g w 0 := by
  classical
  let G := packet7C3SelectedChart P i
  let σ := infraredScale G.shell 0
  have hσ : 0 < σ := div_pos G.shell.dStar.property (by positivity)
  obtain ⟨r₁, κ₁, c₁, cΓ, hr₁, hκ₁, hc₁, hcΓ, hShell⟩ :=
    packet7W4_selectedSourceShellBounds_on_disc P i
  obtain ⟨r₂, hr₂, hratio⟩ := packet7W4_selectedInitialRatio_le_on_disc G
  let ρ := 16 * Real.sqrt cΓ + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨ηo, ro, Co, hηo, hro, hCo, hOrd⟩ := packet7W4_ordinaryBulkZero_normAt_le P i ρ hρ
  obtain ⟨ηm, rm, Mm, hηm, hrm, hMm, hMk⟩ := hMarked (ρ * (17 / 16)) (by positivity)
  have hrad : 0 < cΓ / (c₁ * Co) := by positivity
  refine ⟨min (min (min r₁ r₂) (min ro rm)) (cΓ / (c₁ * Co)),
    lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hro hrm)) hrad, ?_⟩
  intro g hg
  have hg1 : g ∈ ball (0 : ℂ) r₁ := ball_subset_ball
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) hg
  have hg2 : g ∈ ball (0 : ℂ) r₂ := ball_subset_ball
    (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)) hg
  have hgo : g ∈ ball (0 : ℂ) ro := ball_subset_ball
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)) hg
  have hgm : g ∈ ball (0 : ℂ) rm := ball_subset_ball
    (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)) hg
  have hgle : ‖g‖ ≤ cΓ / (c₁ * Co) := (mem_ball_zero_iff.mp hg).le.trans (min_le_right _ _)
  let κ := min κ₁ (min ηo ηm)
  have hκ : 0 < κ := lt_min hκ₁ (lt_min hηo hηm)
  have hκ₁' : κ ≤ κ₁ := min_le_left _ _
  have hκo : κ ≤ ηo := (min_le_right _ _).trans (min_le_left _ _)
  have hκm : κ ≤ ηm := (min_le_right _ _).trans (min_le_right _ _)
  have hζ : ‖(nativeDivisor G g 0)⁻¹‖ ≤ 17 / 16 :=
    nativeDivisor_zero_inv_norm_le G g (hratio g hg2)
  refine packet7W4_markedSums_zero_of_actualInputBounds G
    (fun z => selectedOrdinaryUVEndpoint P i z) (packet7C3SelectedMarkedUVEndpoint G) g w
    κ ρ c₁ cΓ (Co * ‖g‖) (‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹‖ * Mm)
    (packet7W4_reserve_of_degreeWeight cΓ hcΓ) hκ.le hρ (div_nonneg hc₁.le hcΓ.le)
    (sourceRGShellBounds_kappa_mono (hShell g hg1) hκ.le hκ₁') ?_ ?_
    (mul_nonneg hCo.le (norm_nonneg _)) (mul_nonneg (norm_nonneg _) hMm) ?_
  · simpa only [tsum_fintype, Fintype.sum_unique] using hOrd κ hκ.le hκo g hgo
  · simp only [tsum_fintype, Fintype.sum_unique]
    change ((packet7C3SelectedMarkedUVEndpoint G g w).normalize (nativeDivisor G g 0)).normAt
      κ ρ σ ≤ _
    refine (normalize_normAt_le_of_degree_reserve _ _ hρ.le hσ.le (by norm_num) hζ).trans ?_
    change ((markedUVRaw G g w).smul (packet7C3ComplexOutgoingDensity G g 0 w)⁻¹).normAt
      κ (ρ * (17 / 16)) σ ≤ _
    rw [JetKernel.smul_normAt, ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' le_rfl (hMk κ hκ.le hκm g hgm)
  · rw [div_mul_eq_mul_div, div_le_one hcΓ]
    have h := (le_div_iff₀ (by positivity : 0 < c₁ * Co)).mp hgle
    nlinarith [h]

end TiltedIsing.Impl.Reference.Packet7R1
