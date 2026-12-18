-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedFirstCenteredReadout
public import TiltedIsing.Impl.Reference.W4UniformBulkOne
public import TiltedIsing.Impl.Reference.W4UniformFirstShell
public import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
public import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
public import TiltedIsing.Impl.Reference.W1Interface
import Mathlib.Tactic

/-! # The depth-one read of the physical seed on a chart-uniform disc

The bound `‖nativeStepRatio G g 1‖ ≤ 1/96` on one coupling disc common to all charts of the
member, follows from the chart-uniform kinetic bound `selectedNativeFirstSuccessor_kinetic_limit`:
the ratio reads only `gmt20NativePotential`, so the marked receiving rows are not needed. The bound
removes the ratio hypothesis of `bulk_exactMomentumSupport_one_of_ratioOne_uniform` (F4), and F2
(uniform), F3 and F4 give the depth-one read from the single remaining premise
`FirstShellConservedSums`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **The depth-one kinetic ratio bound, uniformly in the chart.** There is a coupling radius, chosen before the chart index of
the member, on which the first-shell kinetic ratio of the selected native potential is at most
`1 / 96` for every chart. -/
theorem packet7W4_selectedNativeStepRatio_one_le_uniform (P : VacuumPacketOneMember W support s b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
      ‖nativeStepRatio (packet7C3SelectedChart P i) g 1‖ ≤ 1 / 96 := by
  obtain ⟨d, C, hd, hC, H⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  refine ⟨min d ((1 / 96) / C), lt_min hd (by positivity), ?_⟩
  intro i g hg
  obtain ⟨_, _, hz⟩ := H i g (lt_min_iff.mp hg).1
  exact hz.trans (by simpa only [mul_comm C] using
    ((lt_div_iff₀ hC).mp (lt_min_iff.mp hg).2).le)

/-- The depth-one ratio bound in the form consumed by `bulk_exactMomentumSupport_one_of_ratioOne_uniform`: the selected
native ratio at depth one is bounded by `1 / 96`, uniformly in the chart. -/
theorem packet7W4_selectedNativeRatios_one_le_uniform (P : VacuumPacketOneMember W support s b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r →
      ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 1‖ ≤ 1 / 96 :=
  packet7W4_selectedNativeStepRatio_one_le_uniform P

/-- **F4, unconditional for small members.**  For members with `s.val ≤ S` (`S` depending only on
the support constant) there are a quartic guard `ε` and a coupling radius `r`, both before the
chart, such that for every chart and every coupling of modulus below `r` whose first-shell quartic
is at most `ε` the actual input `bulk` of the selected endpoint has exact momentum support on the
plateau of depth one.  The shell-one quartic guard is the `k = 1` conjunct of `Prefix`. -/
theorem packet7W4_bulkExactMomentumSupport_one_uniform (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b), ∀ g ∈ Metric.ball (0 : ℂ) r,
          ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          (bulk (packet7C3SelectedChart P i) (fun z => selectedOrdinaryUVEndpoint P i z) g
            1).ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart P i) 1) := by
  obtain ⟨S, hS, H⟩ := bulk_exactMomentumSupport_one_of_ratioOne_uniform support hsupport
  refine ⟨S, hS, fun W s b P hsS => ?_⟩
  obtain ⟨ε, r, hε, hr, H'⟩ := H W s b P hsS
  obtain ⟨r₁, hr₁, hM⟩ := packet7W4_selectedNativeRatios_one_le_uniform P
  refine ⟨ε, min r r₁, hε, lt_min hr hr₁, fun i g hg hq => ?_⟩
  exact H' i g (Metric.ball_subset_ball (min_le_left _ _) hg) hq
    (hM i g (by simpa using (Metric.mem_ball.mp hg).trans_le (min_le_right _ _)))

/-- **The depth-one read from the conserved sums, uniformly in the chart.**  For members with
`s.val ≤ S` (`S` depending only on the support constant) there are a quartic guard `ε` and a
coupling radius `r`, both before the chart, such that for every chart and every coupling of modulus
below `r` whose first-shell quartic is at most `ε`, the depth-one read `ordinaryUVDepthOneRead`
follows from the single premise `FirstShellConservedSums` for the first plane successor and the
bulk input at shell one of the selected endpoint. -/
theorem packet7W4_depthOneRead_of_conservedSums_uniform (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
          ‖g‖ < r → ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ ε →
          FirstShellConservedSums nativePositionOrdinaryTrackSeedLabels
            (packet7C3SelectedChart P i) (selectedOrdinaryUVFirstSuccessor P i g)
            (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1) →
          ordinaryUVDepthOneRead P i g := by
  obtain ⟨S, hS, H⟩ := packet7W4_bulkExactMomentumSupport_one_uniform support hsupport
  refine ⟨S, hS, fun W s b P hsS => ?_⟩
  obtain ⟨ε, r, hε, hr, H'⟩ := H W s b P hsS
  obtain ⟨d, hd, hNeut⟩ := selectedOrdinaryUVFirstSuccessor_rowsNeutral_uniform P
  refine ⟨ε, min r d, hε, lt_min hr hd, fun i g hg hq hCons => ?_⟩
  have hgr : g ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hg.trans_le (min_le_left _ _)
  exact ordinaryUVDepthOneRead_of_conservedSums P i g
    (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g 1)
    (H' i g hgr hq)
    (hNeut i g (hg.trans_le (min_le_right _ _))) hCons

/-- The previous theorem in the form the consumer `Packet7W1SelectedPhysical` supplies: with
`Prefix` at depth zero (the ball of radius `R ≤ r` and the quartic guard `ε' ≤ ε` for all shells
`k ≤ 1`). -/
theorem packet7W4_depthOneRead_of_conservedSums_prefix (support : ℝ) (hsupport : 0 < support) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∃ ε r : ℝ, 0 < ε ∧ 0 < r ∧ ∀ (R ε' : ℝ), R ≤ r → ε' ≤ ε →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
          Prefix (packet7C3SelectedChart P i) R ε' g 0 →
          FirstShellConservedSums nativePositionOrdinaryTrackSeedLabels
            (packet7C3SelectedChart P i) (selectedOrdinaryUVFirstSuccessor P i g)
            (bulk (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i) g 1) →
          ordinaryUVDepthOneRead P i g := by
  obtain ⟨S, hS, H⟩ := packet7W4_depthOneRead_of_conservedSums_uniform support hsupport
  refine ⟨S, hS, fun W s b P hsS => ?_⟩
  obtain ⟨ε, r, hε, hr, H'⟩ := H W s b P hsS
  refine ⟨ε, r, hε, hr, fun R ε' hR hε' i g hpre hCons => ?_⟩
  have hgR : ‖g‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using hpre.1
  exact H' i g (hgR.trans_le hR) ((hpre.2 1 (le_refl _)).trans hε') hCons

end TiltedIsing.Impl.Reference.Packet7R1
