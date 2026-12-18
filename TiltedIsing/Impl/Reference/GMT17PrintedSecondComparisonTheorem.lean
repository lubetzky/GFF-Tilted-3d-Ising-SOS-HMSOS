-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJetProof
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJetComparison
public import TiltedIsing.Impl.Reference.GMT17NativeChartProductTopControl
import Mathlib.Tactic

/-! # Outgoing comparison at the actual second shell -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Checkerboard raw quartic in cell units at the second output. -/
noncomputable def chartCalibratedSecondCellQuartic
    (D : InfraredShellData) (a : ℝ) (h : Hist 1) : ℂ :=
  let C := chartTwoStartUnitCandidate D
  let B := C.step (fun _ : Fin 1 => ((0 : JetFlowLocalVector), 0)) (chartCellBare a)
  (C.read h (C.step h (C.next (j := 0) h B))).1.quartic

/-- The second checkerboard raw quartic has the prescribed carry and
a quadratic error, with the product-top controls constructed here. -/
theorem chartCalibratedSecond_rawQuartic_le (D : InfraredShellData) :
    ∃ r J : ℝ, 0 < r ∧ 0 ≤ J ∧ ∀ (a : ℝ) (h : Hist 1) (η : ℝ),
      0 ≤ η → η ≤ r → |bareCoordinate a| / 4 ≤ η →
      ‖KernelChart.z h‖ ≤ 1 / 2 →
      (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
      (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
      ‖(h (Fin.last 1)).1.2.2‖ ≤ 2 * η →
      ‖chartCalibratedSecondCellQuartic D a h / 2 -
        (h (Fin.last 1)).1.2.2 / 2‖ ≤ J * η ^ 2 := by
  let v : JetFlowLocalVector := 0
  obtain ⟨κ₀, hκ₀, HChart⟩ :=
    chartCalibratedSecond_actual_quartic_le_of_topShellControl_at_small_rate D
  obtain ⟨κTop, c₁, cΓ, hκTop, _, _, HTop⟩ := chartTwoStartUnit_productTopShellControl D
  let κ := min κ₀ (κTop / Real.sqrt 2)
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hκ : 0 < κ := lt_min hκ₀ (div_pos hκTop hsqrt)
  obtain ⟨top⟩ := HTop v
  have hrate : Real.sqrt 2 * κ ≤ κTop := by
    rw [mul_comm]
    exact (le_div_iff₀ hsqrt).mp (min_le_right _ _)
  have top' := top.lowerRate (mul_nonneg hsqrt.le hκ.le) hrate
  exact HChart κ hκ (min_le_left _ _) v c₁ cΓ top'

/-- The joint inequalities on the measured second printed successor, in
per-site units. The checkerboard top uses the zero local vector. -/
def ChartCalibratedSecondComparisonAt (D : AdaptedInfraredCutoffData) (a : ℝ)
    (h : Hist 1) (w : ℕ → ℝ) (η A Q J : ℝ) : Prop :=
  ∃ (U : Action 2) (z₁ ell₂ z₂ : ℝ),
    Functional.Step a 1 ![(bareCoordinate a, 0), (w 1, z₁)] U ∧
    (z₁ : ℂ) = planeRatio (secondIncomingPoint a) ∧
    Jets 2 U ell₂ z₂ ∧ 1 + z₂ ≠ 0 ∧ w 2 = ell₂ / (1 + z₂)^2 ∧
    let L := chartCalibratedSecondCellQuartic D.shell a h
    let ρ := (criticalCausalNormalization
      (criticalCanonicalNormalizationJet D (fun k => w k / 4))).z 2
    ‖(ρ : ℂ) - (z₂ : ℂ)‖ ≤ (Real.sqrt 2 * A) * η * (2 : ℝ)^(-(1 / 2 : ℝ)) ∧
    ‖quarticIncrement L (ρ : ℂ) (h (Fin.last 1)).1.2.2 / 2 -
        ((w 2 : ℂ) - (w 1 : ℂ)) / 4‖ ≤
      (Real.sqrt 2 * (4 * (J + Q) + 16 * (1 + Q) * A)) * η ^ 2 *
        (2 : ℝ)^(-(1 / 2 : ℝ))

/-- The order-`j = 1` outgoing comparison for the calibrated checkerboard
prefix and a genuine printed trajectory. The ratio on the chart side is
the Taylor reference scalar. Each quartic uses its own outgoing divisor
as in GMT17 (6.49), p. 54.

This is the fixed-chart, second-shell comparison in canonical units
(the proof of Lemma 5.23 [`lem:reference-localization-comparison`]), specialized to the genuine history
of the proof of Lemma 5.23 [`lem:reference-localization-comparison`]. The bare and prescribed quartics are bounded in
per-site units by `η`. The guarded first-inner-shell entries describe
the checkerboard restart. The printed `Step` and `Jets` return the
native outgoing ratio and quartic at scale two. The two bounds use
`2 ^ (-(1 / 2 : ℝ))` with the displayed ratio and quartic constants. -/
theorem chartCalibratedSecond_comparison (D : AdaptedInfraredCutoffData) :
    ∃ r A Q J : ℝ, 0 < r ∧ 0 ≤ A ∧ 0 ≤ Q ∧ 0 ≤ J ∧
    ∀ (a : ℝ) (h : Hist 1) (w : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
      |bareCoordinate a| / 4 ≤ η → (∀ k ≤ 1, |w k / 4| ≤ η) →
      ‖KernelChart.z h‖ ≤ 1 / 2 →
      (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
      (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
      (h (Fin.last 1)).1.2.2 = (w 1 : ℂ) / 2 →
      Functional.HasPrintedTrajectory a w →
      ChartCalibratedSecondComparisonAt D a h w η A Q J := by
  obtain ⟨r₁, A, Q, hr₁, hA, hQ, HOut⟩ :=
    chartCalibratedSecond_comparison_of_pointJets_and_chartQuartic D
  obtain ⟨r₂, hr₂, HNative⟩ :=
    Functional.HasPrintedTrajectory.second_jets_of_identities secondJetIdentities.1 secondJetIdentities.2
  obtain ⟨r₃, J, hr₃, hJ, HChart⟩ := chartCalibratedSecond_rawQuartic_le D.shell
  refine ⟨min r₁ (min (r₂ / 4) r₃), A, Q, J, lt_min hr₁ (lt_min (by positivity) hr₃),
    hA, hQ, hJ, ?_⟩
  intro a h w η hη hηr ha hHist hzh hν hv hu hw
  have hη₂ := (hηr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη₃ := (hηr.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hs : |bareCoordinate a| ≤ r₂ := by linarith only [ha, hη₂]
  obtain ⟨U, z₁, ell₂, z₂, hStep, hz₁, hJets, hZ₂, hw₂, hratio, hell⟩ := HNative a hs w hw
  refine ⟨U, z₁, ell₂, z₂, hStep, hz₁, hJets, hZ₂, hw₂, ?_⟩
  let C := chartTwoStartUnitCandidate D.shell
  let B := C.step (fun _ : Fin 1 => ((0 : JetFlowLocalVector), 0)) (chartCellBare a)
  let L := (C.read h (C.step h (C.next (j := 0) h B))).1.quartic
  have hu' : ‖(h (Fin.last 1)).1.2.2‖ ≤ 2 * η := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hh := hHist 1 le_rfl
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at hh
    linarith only [hh]
  have hL : ‖L / 2 - (w 1 : ℂ) / 4‖ ≤ J * η ^ 2 := by
    have hh := HChart a h η hη hη₃ ha hzh hν hv hu'
    change ‖L / 2 - (h (Fin.last 1)).1.2.2 / 2‖ ≤ J * η ^ 2 at hh
    simpa only [hu, div_div, show (2 : ℂ) * 2 = 4 by norm_num] using hh
  exact HOut a h B w ell₂ z₂ η J hη (hηr.trans (min_le_left _ _)) hJ ha hHist hw₂ hu
    ⟨hratio, hell⟩ hL

end TiltedIsing.Impl.Reference.GMT17Printed
