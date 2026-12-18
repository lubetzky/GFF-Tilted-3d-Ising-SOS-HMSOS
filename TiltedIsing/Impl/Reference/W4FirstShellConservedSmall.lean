-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstShellAnalyticData
public import TiltedIsing.Impl.Reference.W4B1SlopeLocal
public import TiltedIsing.Impl.Reference.W4UniformBulkOne
public import TiltedIsing.Impl.Reference.W4DepthOneUniform
public import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import Mathlib.Tactic

/-! # `FirstShellConservedSums` on small members

Composition of `packet7W4_firstShellConservedSums_of_depthZeroInvariant` with the depth-zero
label-sum invariant `packet7W4_B1_small` and the analytic data of
`W4FirstShellAnalyticData` and `W4FirstShellPretrimFinite`: for small members, on a
coupling disc independent of the chart, the first-shell conserved sums hold, granted the
first-shell quartic guard of `Prefix`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

/-- **`FirstShellConservedSums` on small members.**  For members with `s.val ≤ S` there are a
quartic guard `ε` and a coupling radius `r`, both before the chart, such that for every chart and
every coupling of modulus below `r` whose first-shell quartic is at most `ε` (the shell-one
conjunct of `Prefix`), the conserved-sums identity of the first shell holds for the first plane
successor of the seed words and for `bulk` at shell one. -/
theorem packet7W4_firstShellConservedSums_small (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
        ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
        FirstShellConservedSums nativePositionOrdinaryTrackSeedLabels
          (packet7C3SelectedChart P i) (selectedOrdinaryUVFirstSuccessor P i g)
          (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1) := by
  classical
  obtain ⟨S₁, hS₁, H₁⟩ := packet7W4_B1_small support 1 hsupport one_pos
  obtain ⟨S₂, hS₂, H₂⟩ := selectedOrdinaryUVSeed_exactMomentumSupport support 1 hsupport one_pos
  obtain ⟨S₃, hS₃, H₃⟩ := selectedSeedWords_sizeData_small support hsupport
  obtain ⟨S₄, hS₄, H₄⟩ := selectedSeedWords_planeHintAt_small support hsupport
  refine ⟨min (min S₁ S₂) (min S₃ S₄), lt_min (lt_min hS₁ hS₂) (lt_min hS₃ hS₄), ?_⟩
  intro W s b P hs
  obtain ⟨R₁, hR₁, h₁⟩ := H₁ W s b P (hs.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨η₂, R₂, C₂, hη₂, hR₂, hC₂, h₂⟩ :=
    H₂ W s b P (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨R₃, hR₃, h₃⟩ := H₃ W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨R₄, hR₄, h₄⟩ := H₄ W s b P (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨c₁, cΓ, hc₁, hcΓ, HM⟩ := packet7W4_bulkOne_shellBounds_uniform P
  have hρ : 0 < 16 * Real.sqrt cΓ + 1 := by positivity
  obtain ⟨η', hη', HM'⟩ := HM (16 * Real.sqrt cΓ + 1) le_rfl
  obtain ⟨cf, hcf, Hfin⟩ := bulkZero_integration_finiteAt_one
  obtain ⟨ηs, Rs, Cs, hηs, hRs, hCs, hSeed⟩ :=
    selectedOrdinarySeed_normAt_le_uniform P (16 * Real.sqrt cΓ + 1) hρ
  have hκ : 0 < min η' (min cf ηs) := lt_min hη' (lt_min hcf hηs)
  obtain ⟨ε, r, hε, hr, hreserve, HM''⟩ := HM' (min η' (min cf ηs)) hκ (min_le_left _ _)
  obtain ⟨rz, hrz, hratio⟩ := packet7W4_selectedInitialRatio_uniform P
  obtain ⟨r1, hr1, hM1⟩ := packet7W4_selectedNativeRatios_one_le_uniform P
  have ha : 1 ≤ 2 * planeSizeConst support ^ 2 := by
    have := one_le_planeSizeConst support
    nlinarith
  obtain ⟨κM, dM, hκM, hdM, HMass⟩ := selectedSeedWords_planeMass_lt_top P _ ha
  refine ⟨ε, min r (min R₁ (min R₂ (min Rs (min R₃ (min R₄ (min rz (min r1 dM))))))), hε, ?_, ?_⟩
  · simp only [lt_min_iff]; exact ⟨hr, hR₁, hR₂, hRs, hR₃, hR₄, hrz, hr1, hdM⟩
  intro i g hg hq
  simp only [lt_min_iff] at hg
  obtain ⟨hgr, hg1, hg2, hgs, hg3, hg4, hgz, hg5, hgM⟩ := hg
  have hgball : g ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hgr
  have hgzball : g ∈ Metric.ball (0 : ℂ) rz := by
    rw [Metric.mem_ball, dist_zero_right]; exact hgz
  have hz1 : ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 1‖ ≤ 1 / 96 :=
    hM1 i g hg5
  obtain ⟨x, hx, hsmall, hz, hSh, hV⟩ := HM'' i g hgball hq hz1
  have hz0 : ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 96 :=
    hratio i g hgzball
  have hζ0 : ‖(1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0) - 1‖ ≤ 1 / 2 := by
    rw [add_sub_cancel_left]; exact hz0.trans (by norm_num)
  have hσ : 0 < infraredScale (packet7C3SelectedChart P i).shell 0 :=
    div_pos (packet7C3SelectedChart P i).shell.dStar.property (by positivity)
  have hseed : (packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
      (selectedOrdinaryUVEndpoint P i g)
      (1 + packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0)).normAt
        (min η' (min cf ηs)) (16 * Real.sqrt cΓ + 1)
        (infraredScale (packet7C3SelectedChart P i).shell 0) ≤ ENNReal.ofReal (Cs * ‖g‖) := by
    obtain ⟨_, hS'⟩ := hSeed i g hgs.le _ hζ0
    exact ((packet7C3SampledOrdinarySeed (packet7C3SelectedChart P i)
      (selectedOrdinaryUVEndpoint P i g) _).normAt_le_of_spatialWeight_le hσ.le
        ((min_le_right _ _).trans (min_le_right _ _))).trans hS'
  have hfin := Hfin (min η' (min cf ηs)) hκ ((min_le_right _ _).trans (min_le_left _ _))
    (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z) g
    (16 * Real.sqrt cΓ + 1) c₁ cΓ (Cs * ‖g‖) x hρ hc₁ hcΓ (mul_nonneg hCs.le (norm_nonneg _)) hx
    hz1 hreserve (hSh 0 (Nat.zero_le _)) hseed (hV 0 (Nat.zero_le _)) hsmall
  have hI := (h₂ i g hg2.le).2.2.1
  have hExact := bulk_exactMomentumSupport_zero_of_shellBounds (packet7C3SelectedChart P i)
    (fun z => selectedOrdinaryUVEndpoint P i z) g hκ hρ hx hsmall hI
    (hz 0 (Nat.zero_le _)) hreserve (hSh 0 (Nat.zero_le _)) (hV 0 (Nat.zero_le _))
  have hρP : 0 < 2 * planeSizeConst support ^ 2 := by linarith
  have hCsc : 1 ≤ planeSizeConst support := one_le_planeSizeConst support
  have hsc1 : infraredScale (packet7C3SelectedChart P i).shell 1 =
      infraredScale (packet7C3SelectedChart P i).shell 0 / 2 :=
    infraredScale_succ (packet7C3SelectedChart P i).shell 0
  have hsc0 : infraredScale (packet7C3SelectedChart P i).shell 0 =
      (packet7C3SelectedChart P i).shell.dStar.val := by simp [infraredScale]
  have hRs' : planeSlotConst (packet7C3SelectedChart P i) *
      (2 * infraredScale (packet7C3SelectedChart P i).shell 1) ≤
        planeSizeConst support * (1 / 2) := by
    have h := planeSlotConst_selected_le P i
    have h2 : 64 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 *
        support ^ 2 ≤ planeSizeConst support := le_max_right _ _
    rw [hsc1, hsc0]
    nlinarith
  have hρC : planeSizeConst support ^ 2 ≤ (2 * planeSizeConst support ^ 2) / 2 := by linarith
  have hR0 : 0 ≤ 2 * infraredScale (packet7C3SelectedChart P i).shell 1 := by
    have : 0 < infraredScale (packet7C3SelectedChart P i).shell 1 :=
      div_pos (packet7C3SelectedChart P i).shell.dStar.property (by positivity)
    positivity
  have hz00 : ‖nativeStepRatio (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 2 := by
    rw [nativeStepRatio_zero_eq]; exact hz0.trans (by norm_num)
  have hNeutSeed := selectedOrdinaryUVSeedWords_planeRowsNeutral P i g
  have hNeutRows : ∀ l, PlaneFlavourNeutral (packet7C3SelectedChart P i)
      (nativePositionOrdinaryTrackSeedLabels.2.colors 0 l) ∨
      selectedOrdinaryUVSeedWords P i g 0 l = 0 := fun l => hNeutSeed 0 l
  have hHint := h₄ i g hg4.le
  haveI : ∀ l, IsFiniteMeasure (selectedOrdinaryUVSeedWords P i g 0 l).variation :=
    fun _ => complexMeasure_isFiniteMeasure_variation _
  obtain ⟨hMU, hMW⟩ := HMass i g hgM κM hκM le_rfl
  have hmass := untrimmedRows_planeMass_lt_top (packet7C3SelectedChart P i) g 0
    (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
    (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
    (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
    (selectedOrdinaryUVSeedWords P i g 0) κM (2 * planeSizeConst support ^ 2) 1 hMU hMW
  have hNeutF := untrimmedRows_flavourNeutral P i g 0 hz00
    (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
    (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
    (nativePositionOrdinaryTrackSeedLabels.2.directions 0)
    (selectedOrdinaryUVSeedWords P i g 0) hNeutRows hHint
  have hdirs : ∀ l k, (nativePositionOrdinaryUntrimmedDirections
      (nativePositionOrdinaryTrackSeedLabels.2.degree 0)
      (nativePositionOrdinaryTrackSeedLabels.2.colors 0)
      (nativePositionOrdinaryTrackSeedLabels.2.directions 0) l k).length ≤ 2 := by
    intro l k
    cases l <;> exact Nat.zero_le 2
  have hζn : (95 / 96 : ℝ) ≤ ‖nativeDivisor (packet7C3SelectedChart P i) g 1‖ := by
    have hz' : ‖nativeStepRatio (packet7C3SelectedChart P i) g 1‖ ≤ 1 / 96 := hz1
    have h1 : nativeDivisor (packet7C3SelectedChart P i) g 1 =
        1 + nativeStepRatio (packet7C3SelectedChart P i) g 1 := rfl
    rw [h1]
    have := norm_sub_norm_le (1 : ℂ) (-(nativeStepRatio (packet7C3SelectedChart P i) g 1))
    rw [sub_neg_eq_add, norm_neg, norm_one] at this
    linarith
  have hζne : nativeDivisor (packet7C3SelectedChart P i) g 1 ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hζn)
  have hζinv : ‖(nativeDivisor (packet7C3SelectedChart P i) g 1)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hKN := sourceRGGaussianStep_referenceFlavorNeutral (packet7C3SelectedChart P i)
    (criticalComplexShells (packet7C3SelectedChart P i)
      (packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g) true) 0
    (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g 0)
  have hres : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / (16 * Real.sqrt cΓ + 1)) ≤ 1 := by
    simpa using hreserve 1 (by simp)
  have hsmall' : c₁ / cΓ * ((bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 0).normAt
      (min η' (min cf ηs)) (16 * Real.sqrt cΓ + 1)
      (infraredScale (packet7C3SelectedChart P i).shell 0)).toReal ≤ 1 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hV 0 (Nat.zero_le _))
    rw [ENNReal.toReal_ofReal hx] at h1
    exact (mul_le_mul_of_nonneg_left h1 (div_nonneg hc₁.le hcΓ.le)).trans hsmall
  have hmain := packet7W4_firstShellConservedSums_of_depthZeroInvariant P i g
    (κ := min η' (min cf ηs)) (ρ := 16 * Real.sqrt cΓ + 1) (κP := κM)
    (ρP := 2 * planeSizeConst support ^ 2)
    (rs := infraredScale (packet7C3SelectedChart P i).shell 0) (c₁ := c₁) (cΓ := cΓ) (r := 1)
    (Cscale := planeSizeConst support) (R := 2 * infraredScale (packet7C3SelectedChart P i).shell 1)
    (κK := min η' (min cf ηs)) (ρK := 16 * Real.sqrt cΓ + 1)
    hκ hρ hκM hρP one_pos hR0 hCsc hRs' hρC le_rfl hκ hρ
  exact hmain (h₁ i g hg1.le) (hSh 0 (Nat.zero_le _)).some
    ((hV 0 (Nat.zero_le _)).trans_lt ENNReal.ofReal_lt_top) hExact
    (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g 0)
    (h₃ i g hg3.le).1 (h₃ i g hg3.le).2 hz00 hHint hNeutRows hres hsmall' hζne hζinv hKN
    hfin.1 hfin.2.1 hfin.2.2 hdirs hNeutF hmass

end TiltedIsing.Impl.Reference.Packet7R1
