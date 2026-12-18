-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1UniformMarkedSumsZero
public import TiltedIsing.Impl.Reference.W1MarkedRawSeedNormUniform
public import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import Mathlib.Tactic

/-! # Shell-zero marked sums for the raw marked endpoint, uniform in the chart

`Packet7W4MarkedSumsZero` reads `MarkedSums` with the raw marked endpoint `markedUVRaw`, whereas
the `packet7W1_markedSums_zero_uniform_of_memberCaps` is stated for the calibrated endpoint
`packet7C3SelectedMarkedUVEndpoint`, the raw endpoint scaled by the inverse outgoing density. The
proof is the same with the marked cap `m₀ := Mm` and without the density factor. -/

public section

open Filter MeasureTheory Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- **Shell-zero marked sums, raw endpoint, one disc for every chart** (adaptation of the 
`packet7W1_markedSums_zero_uniform_of_memberCaps`, whose proof is reused verbatim except that the
marked cap carries no density factor). -/
theorem packet7W1_markedSums_zero_raw_uniform_of_memberCaps
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) r →
        MarkedSums (packet7C3SelectedChart P i)
          (fun z => selectedOrdinaryUVEndpoint P i z)
          (fun z w => markedUVRaw (packet7C3SelectedChart P i) z w) g 1 0 := by
  classical
  obtain ⟨rS, κS, c₁, cΓ, hrS, hκS, hc₁, hcΓ, hShell⟩ :=
    packet7W1_selectedSourceShellBounds_on_disc_uniform P
  let ρ := 16 * Real.sqrt cΓ + 1
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨rRatio, hrRatio, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  obtain ⟨ηo, ro, Co, hηo, hro, hCo, hOrd⟩ :=
    packet7W4_ordinaryBulkZero_normAt_le_uniform P ρ hρ
  obtain ⟨ηm, rm, Mm, hηm, hrm, hMm, hMarked⟩ :=
    markedUVRaw_normAt_bound_uniform P hsupport 1 (ρ * (17 / 16))
      (mul_pos hρ (by norm_num))
  have hradius : 0 < cΓ / (c₁ * Co) := by positivity
  let r := min (min rS rRatio) (min (min ro rm) (cΓ / (c₁ * Co)))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (lt_min hrS hrRatio) (lt_min (lt_min hro hrm) hradius)
  refine ⟨r, hr, ?_⟩
  intro i g hg
  have hgS : g ∈ Metric.ball (0 : ℂ) rS :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hg
  have hgRatio : g ∈ Metric.ball (0 : ℂ) rRatio :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hg
  have hgo : g ∈ Metric.ball (0 : ℂ) ro :=
    Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hg
  have hgm : g ∈ Metric.ball (0 : ℂ) rm :=
    Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hg
  have hgle : ‖g‖ ≤ cΓ / (c₁ * Co) :=
    (mem_ball_zero_iff.mp hg).le.trans
      ((min_le_right _ _).trans (min_le_right _ _))
  let κ := min κS (min ηo ηm)
  have hκ : 0 < κ := lt_min hκS (lt_min hηo hηm)
  have hκS' : κ ≤ κS := min_le_left _ _
  have hκo : κ ≤ ηo := (min_le_right _ _).trans (min_le_left _ _)
  have hκm : κ ≤ ηm := (min_le_right _ _).trans (min_le_right _ _)
  let G := packet7C3SelectedChart P i
  have hRatio : ‖packet7C3SelectedNativeRatios G g 0‖ ≤ 1 / 96 := hratio i g hgRatio
  have hDiv : ‖(nativeDivisor G g 0)⁻¹‖ ≤ 17 / 16 :=
    nativeDivisor_zero_inv_norm_le G g hRatio
  have hShell' : SourceRGShellBounds G 0 κ c₁ cΓ
      (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0) := by
    exact sourceRGShellBounds_kappa_mono (hShell i g hgS) hκ.le hκS'
  have hV : (∑' _ : Unit, (bulk G (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt
      κ ρ (infraredScale G.shell 0)) ≤ ENNReal.ofReal (Co * ‖g‖) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hOrd i κ hκ.le hκo g hgo
  have hRaw := hMarked i κ hκ.le hκm g hgm
  let m₀ := Mm
  have hM : (∑' _ : Unit,
      ((markedFlow G (fun z => selectedOrdinaryUVEndpoint P i z)
        (fun z w => markedUVRaw G z w) g 1 0).normalize (nativeDivisor G g 0)).normAt
        κ ρ (infraredScale G.shell 0)) ≤ ENNReal.ofReal m₀ := by
    simp only [tsum_fintype, Fintype.sum_unique]
    have hσ : 0 < infraredScale G.shell 0 :=
      div_pos G.shell.dStar.property (by norm_num)
    change ((markedUVRaw G g 1).normalize
      (nativeDivisor G g 0)).normAt κ ρ (infraredScale G.shell 0) ≤ _
    exact (normalize_normAt_le_of_degree_reserve
      (markedUVRaw G g 1) (nativeDivisor G g 0)
      hρ.le hσ.le (by norm_num) hDiv).trans hRaw
  have hx : 0 ≤ Co * ‖g‖ := mul_nonneg hCo.le (norm_nonneg _)
  have hm : 0 ≤ m₀ := hMm
  have hsmall : (c₁ / cΓ) * (Co * ‖g‖) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hcΓ]
    have h := (le_div_iff₀ (by positivity : 0 < c₁ * Co)).mp hgle
    nlinarith [h]
  exact packet7W4_markedSums_zero_of_actualInputBounds G
    (fun z => selectedOrdinaryUVEndpoint P i z)
    (fun z w => markedUVRaw G z w) g 1 κ ρ c₁ cΓ (Co * ‖g‖) m₀
    (packet7W4_reserve_of_degreeWeight cΓ hcΓ) hκ.le hρ
    (div_nonneg hc₁.le hcΓ.le) hShell' hV hM hx hm hsmall

/-- **`Packet7W4MarkedSumsZero` for all small radii, uniformly in the chart.** -/
theorem packet7W4_markedSumsZero_uniform (P : VacuumPacketOneMember W support s b)
    (hsupport : 0 < support) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (R ε : ℝ), R ≤ r →
      Packet7W4MarkedSumsZero P i R ε := by
  obtain ⟨r, hr, H⟩ := packet7W1_markedSums_zero_raw_uniform_of_memberCaps P hsupport
  refine ⟨r, hr, fun i R ε hR g hpre => H i g ?_⟩
  exact Metric.ball_subset_ball hR hpre.1

end TiltedIsing.Impl.Reference.Packet7R1
