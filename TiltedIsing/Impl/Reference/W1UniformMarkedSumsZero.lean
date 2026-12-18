-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartStoppedSampledCap
public import TiltedIsing.Impl.Reference.W1MarkedMassRecurrence
public import TiltedIsing.Impl.Reference.W1MarkedRawSeedNormUniform
public import TiltedIsing.Impl.Reference.W4UniformFirstShell
public import TiltedIsing.Impl.Reference.W4MarkedSumsZeroSelected
import TiltedIsing.Impl.Reference.C3WardShellGevrey
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
import Mathlib.Tactic

/-! # Common-disc shell-zero marked summability -/

public section

open Filter MeasureTheory Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The selected charts of one packet member have common shell-calculus constants
on one coupling disc. The chart profile is fixed, the first scale is `s/2`,
and the chart and inverse-chart norms are bounded by the member support. -/
theorem packet7W1_selectedSourceShellBounds_on_disc_uniform
    (P : VacuumPacketOneMember W support s b) :
    ∃ r κ c₁ cΓ : ℝ, 0 < r ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) r →
        SourceRGShellBounds (packet7C3SelectedChart P i) 0 κ c₁ cΓ
          (criticalComplexShells (packet7C3SelectedChart P i)
            (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g) true 0) := by
  classical
  have hsupport : 0 < support := by
    by_contra h
    have hs : support ≤ 0 := le_of_not_gt h
    have hprod : support * s.val ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs s.property.le
    rw [← P.d_eq] at hprod
    exact (not_lt_of_ge hprod) P.d_pos
  let χ : ℝ × ℝ → ℝ := fun q => GMT17Native.chartProfile (momentumNorm q)
  have hχ : IsGevreyTwo χ := by
    unfold χ
    convert TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey using 1
    funext q
    rw [GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg q)]
    rfl
  let D : W.weights × DressedSourceParameter s.val b → AdaptedInfraredCutoffData :=
    fun i => packet7C3SelectedChart P i
  have hprofile (i : W.weights × DressedSourceParameter s.val b) :
      (D i).shell.chi = χ := by
    funext q
    exact packet7C3SelectedChart_profile P i q
  let M := 1 + 2 * support
  let I := 1 + 8 * support
  let S := 1 + s.val
  have hM : 0 < M := by dsimp [M]; positivity
  have hI : 0 < I := by dsimp [I]; positivity
  have hS : 0 < S := by dsimp [S]; linarith [s.property]
  have hmap (i : W.weights × DressedSourceParameter s.val b) :
      ‖(D i).A.toContinuousLinearMap‖ ≤ M := by
    obtain ⟨_, hA⟩ := packet7C3SelectedChart_A_norm_le P i
    exact hA.trans (by dsimp [M]; linarith)
  have hinv (i : W.weights × DressedSourceParameter s.val b) :
      ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I := by
    obtain ⟨hA, _⟩ := packet7C3SelectedChart_A_norm_le P i
    exact hA.trans (by dsimp [I]; linarith)
  have hscale (i : W.weights × DressedSourceParameter s.val b) :
      (D i).shell.dStar.val ≤ S := by
    have h := packet7W4_selectedChart_infraredScale_zero P i
    unfold infraredScale at h
    have hstar : (D i).shell.dStar.val = s.val / 2 := by linarith
    rw [hstar]
    dsimp [S]
    linarith
  obtain ⟨r, hr, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hBounds⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart D χ hχ hprofile M I S
      hM hI hS hmap hinv hscale
  refine ⟨r, κ, c₁, cΓ, hr, hκ, hc₁, hcΓ, ?_⟩
  intro i g hg
  exact hBounds i (packet7C3SelectedNativeRatios (D i) g) 0 (hratio i g hg)

/-- The selected member's shell-zero marked coefficient sums hold on one
coupling disc for every chart. The raw marked seed cap is spent at the
enlarged price `ρ·17/16`; the first divisor returns the normalized seed
to the common price `ρ`. -/
theorem packet7W1_markedSums_zero_uniform_of_memberCaps
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support) :
    ∃ r : ℝ, 0 < r ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) r →
        MarkedSums (packet7C3SelectedChart P i)
          (fun z => selectedOrdinaryUVEndpoint P i z)
          (packet7C3SelectedMarkedUVEndpoint (packet7C3SelectedChart P i)) g 1 0 := by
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
  let m₀ := ‖(packet7C3ComplexOutgoingDensity G g 0 1)⁻¹‖ * Mm
  have hM : (∑' _ : Unit,
      ((markedFlow G (fun z => selectedOrdinaryUVEndpoint P i z)
        (packet7C3SelectedMarkedUVEndpoint G) g 1 0).normalize (nativeDivisor G g 0)).normAt
        κ ρ (infraredScale G.shell 0)) ≤ ENNReal.ofReal m₀ := by
    simp only [tsum_fintype, Fintype.sum_unique]
    have hσ : 0 < infraredScale G.shell 0 :=
      div_pos G.shell.dStar.property (by norm_num)
    change ((packet7C3SelectedMarkedUVEndpoint G g 1).normalize
      (nativeDivisor G g 0)).normAt κ ρ (infraredScale G.shell 0) ≤ _
    refine (normalize_normAt_le_of_degree_reserve
      (packet7C3SelectedMarkedUVEndpoint G g 1) (nativeDivisor G g 0)
      hρ.le hσ.le (by norm_num) hDiv).trans ?_
    change ((markedUVRaw G g 1).smul
      (packet7C3ComplexOutgoingDensity G g 0 1)⁻¹).normAt κ (ρ * (17 / 16))
        (infraredScale G.shell 0) ≤ _
    rw [JetKernel.smul_normAt, ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' le_rfl hRaw
  have hx : 0 ≤ Co * ‖g‖ := mul_nonneg hCo.le (norm_nonneg _)
  have hm : 0 ≤ m₀ := mul_nonneg (norm_nonneg _) hMm
  have hsmall : (c₁ / cΓ) * (Co * ‖g‖) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hcΓ]
    have h := (le_div_iff₀ (by positivity : 0 < c₁ * Co)).mp hgle
    nlinarith [h]
  exact packet7W4_markedSums_zero_of_actualInputBounds G
    (fun z => selectedOrdinaryUVEndpoint P i z)
    (packet7C3SelectedMarkedUVEndpoint G) g 1 κ ρ c₁ cΓ (Co * ‖g‖) m₀
    (packet7W4_reserve_of_degreeWeight cΓ hcΓ) hκ.le hρ
    (div_nonneg hc₁.le hcΓ.le) hShell' hV hM hx hm hsmall

/-- The common shell-zero data used by the physical W4 base.  The spatial and degree
weights, shell constants, ordinary mass coefficient, and coupling disc are chosen before the
chart; the conclusion keeps the shell estimate, ordinary input cap, and marked summability
together at those same choices. -/
theorem packet7W1_markedShellZeroData_uniform_of_memberCaps
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support) :
    ∃ r κ ρ c₁ cΓ Co : ℝ,
      0 < r ∧ 0 < κ ∧ 1 ≤ ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < Co ∧
      16 * Real.sqrt cΓ ≤ ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) r →
        SourceRGShellBounds (packet7C3SelectedChart P i) 0 κ c₁ cΓ
          (criticalComplexShells (packet7C3SelectedChart P i)
            (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g) true 0) ∧
        (bulk (packet7C3SelectedChart P i)
          (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt κ ρ
            (infraredScale (packet7C3SelectedChart P i).shell 0) ≤
          ENNReal.ofReal (Co * ‖g‖) ∧
        MarkedSums (packet7C3SelectedChart P i)
          (fun z => selectedOrdinaryUVEndpoint P i z)
          (packet7C3SelectedMarkedUVEndpoint (packet7C3SelectedChart P i)) g 1 0 := by
  classical
  obtain ⟨rS, κS, c₁, cΓ, hrS, hκS, hc₁, hcΓ, hShell⟩ :=
    packet7W1_selectedSourceShellBounds_on_disc_uniform P
  let ρ := 16 * Real.sqrt cΓ + 1
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρone : 1 ≤ ρ := by dsimp [ρ]; linarith [Real.sqrt_nonneg cΓ]
  have hPrice : 16 * Real.sqrt cΓ ≤ ρ := by dsimp [ρ]; linarith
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
  let κ := min κS (min ηo ηm)
  have hκ : 0 < κ := lt_min hκS (lt_min hηo hηm)
  refine ⟨r, κ, ρ, c₁, cΓ, Co, hr, hκ, hρone, hc₁, hcΓ, hCo, hPrice, ?_⟩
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
  let G := packet7C3SelectedChart P i
  have hRatio : ‖packet7C3SelectedNativeRatios G g 0‖ ≤ 1 / 96 := hratio i g hgRatio
  have hDiv : ‖(nativeDivisor G g 0)⁻¹‖ ≤ 17 / 16 :=
    nativeDivisor_zero_inv_norm_le G g hRatio
  have hκS : κ ≤ κS := min_le_left _ _
  have hκo : κ ≤ ηo := (min_le_right _ _).trans (min_le_left _ _)
  have hκm : κ ≤ ηm := (min_le_right _ _).trans (min_le_right _ _)
  have hShell' : SourceRGShellBounds G 0 κ c₁ cΓ
      (criticalComplexShells G (packet7C3SelectedNativeRatios G g) true 0) := by
    exact sourceRGShellBounds_kappa_mono (hShell i g hgS) hκ.le hκS
  have hV : (∑' _ : Unit, (bulk G (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt
      κ ρ (infraredScale G.shell 0)) ≤ ENNReal.ofReal (Co * ‖g‖) := by
    simpa only [tsum_fintype, Fintype.sum_unique] using hOrd i κ hκ.le hκo g hgo
  have hRaw := hMarked i κ hκ.le hκm g hgm
  let m₀ := ‖(packet7C3ComplexOutgoingDensity G g 0 1)⁻¹‖ * Mm
  have hM : (∑' _ : Unit,
      ((markedFlow G (fun z => selectedOrdinaryUVEndpoint P i z)
        (packet7C3SelectedMarkedUVEndpoint G) g 1 0).normalize (nativeDivisor G g 0)).normAt
        κ ρ (infraredScale G.shell 0)) ≤ ENNReal.ofReal m₀ := by
    simp only [tsum_fintype, Fintype.sum_unique]
    have hσ : 0 < infraredScale G.shell 0 :=
      div_pos G.shell.dStar.property (by norm_num)
    change ((packet7C3SelectedMarkedUVEndpoint G g 1).normalize
      (nativeDivisor G g 0)).normAt κ ρ (infraredScale G.shell 0) ≤ _
    refine (normalize_normAt_le_of_degree_reserve
      (packet7C3SelectedMarkedUVEndpoint G g 1) (nativeDivisor G g 0)
      hρ.le hσ.le (by norm_num) hDiv).trans ?_
    change ((markedUVRaw G g 1).smul
      (packet7C3ComplexOutgoingDensity G g 0 1)⁻¹).normAt κ (ρ * (17 / 16))
        (infraredScale G.shell 0) ≤ _
    rw [JetKernel.smul_normAt, ENNReal.ofReal_mul (norm_nonneg _)]
    exact mul_le_mul' le_rfl hRaw
  have hx : 0 ≤ Co * ‖g‖ := mul_nonneg hCo.le (norm_nonneg _)
  have hm : 0 ≤ m₀ := mul_nonneg (norm_nonneg _) hMm
  have hsmall : (c₁ / cΓ) * (Co * ‖g‖) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hcΓ]
    have h := (le_div_iff₀ (by positivity : 0 < c₁ * Co)).mp hgle
    nlinarith [h]
  refine ⟨hShell', ?_, ?_⟩
  · simpa only [tsum_fintype, Fintype.sum_unique] using hV
  · exact packet7W4_markedSums_zero_of_actualInputBounds G
      (fun z => selectedOrdinaryUVEndpoint P i z)
      (packet7C3SelectedMarkedUVEndpoint G) g 1 κ ρ c₁ cΓ (Co * ‖g‖) m₀
      (packet7W4_reserve_of_degreeWeight cΓ hcΓ) hκ.le hρ
      (div_nonneg hc₁.le hcΓ.le) hShell' hV hM hx hm hsmall

/-- The ordinary receiving seed data and shell-zero marked sums share one
small-member disc and one pair of weights across all selected charts. -/
theorem packet7W1_selectedOrdinaryAndMarkedSeedData_uniform
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support) :
    ∃ r κ ρ c₁ cΓ Co Cseed : ℝ,
      0 < r ∧ 0 < κ ∧ 1 ≤ ρ ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < Co ∧ 0 < Cseed ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        g ∈ Metric.ball (0 : ℂ) r →
        ∃ seedT : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
          ∃ seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
            Packet7W1SelectedOrdinarySeedData P i κ ρ Cseed g seedT seedP ∧
            SourceRGShellBounds (packet7C3SelectedChart P i) 0 κ c₁ cΓ
              (criticalComplexShells (packet7C3SelectedChart P i)
                (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g) true 0) ∧
            (bulk (packet7C3SelectedChart P i)
              (fun z => selectedOrdinaryUVEndpoint P i z) g 0).normAt κ ρ
                (infraredScale (packet7C3SelectedChart P i).shell 0) ≤
              ENNReal.ofReal (Co * ‖g‖) ∧
            MarkedSums (packet7C3SelectedChart P i)
              (fun z => selectedOrdinaryUVEndpoint P i z)
              (packet7C3SelectedMarkedUVEndpoint (packet7C3SelectedChart P i)) g 1 0 := by
  classical
  obtain ⟨rM, κM, ρ, c₁, cΓ, Co, hrM, hκM, hρ, hc₁, hcΓ, hCo, hPrice, hData⟩ :=
    packet7W1_markedShellZeroData_uniform_of_memberCaps P hsupport
  obtain ⟨d, Cseed, κSeed, hd, hCseed, hκSeed, hSeed⟩ :=
    packet7W4_selectedOrdinarySeedData_of_uv P ρ hρ
  have hρone : 1 ≤ ρ := hρ
  let r := min rM d
  let κ := min κM κSeed
  have hr : 0 < r := lt_min hrM hd
  have hκ : 0 < κ := lt_min hκM hκSeed
  have hκM' : κ ≤ κM := min_le_left _ _
  have hκSeed' : κ ≤ κSeed := min_le_right _ _
  refine ⟨r, κ, ρ, c₁, cΓ, Co, Cseed, hr, hκ, hρone, hc₁, hcΓ, hCo,
    hCseed, ?_⟩
  intro i g hg
  have hgM : g ∈ Metric.ball (0 : ℂ) rM :=
    Metric.ball_subset_ball (min_le_left _ _) hg
  have hgSeed : ‖g‖ < d := by
    exact lt_of_lt_of_le (mem_ball_zero_iff.mp hg) (min_le_right _ _)
  obtain ⟨seedT, seedP, hSeedData⟩ := hSeed i g hgSeed κ hκ hκSeed'
  obtain ⟨hShell, hBulk, hMarked⟩ := hData i g hgM
  have hShell' := sourceRGShellBounds_kappa_mono hShell hκ.le hκM'
  let G := packet7C3SelectedChart P i
  let V := bulk G (fun z => selectedOrdinaryUVEndpoint P i z) g 0
  have hs0 : 0 ≤ infraredScale G.shell 0 :=
    (div_pos G.shell.dStar.property (by norm_num)).le
  have hBulk' : V.normAt κ ρ (infraredScale G.shell 0) ≤
      V.normAt κM ρ (infraredScale G.shell 0) :=
    JetKernel.normAt_le_of_spatialWeight_le V hs0 hκM'
  exact ⟨seedT, seedP, hSeedData, hShell', hBulk'.trans hBulk, hMarked⟩

end TiltedIsing.Impl.Reference.Packet7R1
