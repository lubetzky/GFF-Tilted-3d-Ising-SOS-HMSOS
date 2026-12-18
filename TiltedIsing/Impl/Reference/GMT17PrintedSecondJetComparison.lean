-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJetIdentities
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondOutgoingBridge
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondActualQuartic
import TiltedIsing.Impl.Reference.GMT17PrintedDressingDomain
import Mathlib.Tactic

/-! # The outgoing comparison as a consumer of the two jet identities

The two exact jet identifications suffice for the outgoing estimates.
Equality of the full conserving germs would also compare the all-slow
remainders away from their readout momenta.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Recover the functional step on the measured prefix from its nontrivial
tree sum. The isolated quartic in (6.47), p. 53, is restored exactly once. -/
theorem secondStep_of_explicit_carry {a w z : ℝ} {U : Action 2}
    (hz : ‖(z : ℂ)‖ ≤ 1 / 2)
    (hTrees : ∀ d q, HasSum (fun τ : ShellTree 1 =>
      Functional.treeValue a 1 ![(bareCoordinate a, 0), (w, z)] d (Sum.inr τ) q)
      (U d q - localQuartic 2 w d q)) :
    Functional.Step a 1 ![(bareCoordinate a, 0), (w, z)] U := by
  let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
  have hz₀ : |z| ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hz
  have hZ : ∀ i : Fin 2, 1 + (s i).2 ≠ 0 := by
    intro i
    fin_cases i
    · norm_num [s]
    · change 1 + z ≠ 0
      linarith only [(abs_le.mp hz₀).1]
  have hD : ∀ i : Fin 2, dressingDefined i.val (s i).2 := by
    intro i
    fin_cases i
    · intro p hp
      change 1 + 0 * cutoffLift 0 p ≠ 0
      simp
    · intro p hp
      change 1 + z * cutoffLift 1 p ≠ 0
      exact (dressedDenominator_pos_of_positive_divisor
        (show 0 < 1 + z by linarith only [(abs_le.mp hz₀).1]) p).ne'
  apply (Functional.step_iff_relational hZ).mpr
  apply Step.inner_iff_explicit_carry.mpr
  intro d q
  exact ⟨_, fun τ => Functional.treeValue_correct hZ hD, hTrees d q⟩

/-- On the actual printed trajectory, the two scalar identities fit the
same measured incoming prefix and the outgoing square divisor. -/
theorem Functional.HasPrintedTrajectory.second_jets_of_identities
    (hDiagonal : SecondDiagonalIdentity) (hQuartic : SecondQuarticIdentity) :
    ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ w : ℕ → ℝ, Functional.HasPrintedTrajectory a w →
      ∃ (U : Action 2) (z₁ ell₂ z₂ : ℝ),
        Functional.Step a 1 ![(bareCoordinate a, 0), (w 1, z₁)] U ∧
        (z₁ : ℂ) = planeRatio (secondIncomingPoint a) ∧
        Jets 2 U ell₂ z₂ ∧ 1 + z₂ ≠ 0 ∧ w 2 = ell₂ / (1 + z₂)^2 ∧
        (z₂ : ℂ) = planeRatio (secondOutgoingPoint a) ∧
        (ell₂ : ℂ) = (w 1 : ℂ) + planeEll (secondOutgoingPoint a) := by
  obtain ⟨r₁, hr₁, H₁⟩ := Functional.HasPrintedTrajectory.second_point_prefix
  obtain ⟨r₂, hr₂, H₂⟩ := hDiagonal
  obtain ⟨r₃, hr₃, H₃⟩ := hQuartic
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro a ha w h
  obtain ⟨U, z₁, ell₂, z₂, hz₁, hhalf, hw₁, hTrees, hJets, hZ, hw₂⟩ :=
    H₁ a (ha.trans (min_le_left _ _)) w h
  have hStep : Functional.Step a 1 ![(bareCoordinate a, 0), (w 1, z₁)] U :=
    secondStep_of_explicit_carry hhalf hTrees
  have ha₂ : |bareCoordinate a| ≤ r₂ :=
    (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₃ : |bareCoordinate a| ≤ r₃ :=
    (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hratio := H₂ a ha₂ (w 1) z₁ U ell₂ z₂ hz₁ hw₁ hStep hJets
  have hell := H₃ a ha₃ (w 1) z₁ U ell₂ z₂ hz₁ hw₁ hStep hJets
  exact ⟨U, z₁, ell₂, z₂, hStep, hz₁, hJets, hZ, hw₂, hratio, hell⟩

/-- The first-moment bound for the printed second ratio consumes only
the diagonal identity and the measured incoming prefix. -/
theorem Functional.HasPrintedTrajectory.second_ratio_le_of_diagonalIdentity
    (hDiagonal : SecondDiagonalIdentity) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ w : ℕ → ℝ, Functional.HasPrintedTrajectory a w →
      ∃ (U : Action 2) (z₁ ell₂ z₂ : ℝ),
        Functional.Step a 1 ![(bareCoordinate a, 0), (w 1, z₁)] U ∧
        Jets 2 U ell₂ z₂ ∧ ‖(z₂ : ℂ)‖ ≤ 8 * C * |bareCoordinate a| := by
  obtain ⟨r₁, hr₁, H₁⟩ := Functional.HasPrintedTrajectory.second_point_prefix
  obtain ⟨r₂, hr₂, H₂⟩ := hDiagonal
  obtain ⟨r₃, C, C₆, G, hr₃, hC, _, _, H₃⟩ := secondPreparedPoint_full_readouts_le
  refine ⟨min r₁ (min r₂ r₃), C, lt_min hr₁ (lt_min hr₂ hr₃), hC, ?_⟩
  intro a ha w h
  obtain ⟨U, z₁, ell₂, z₂, hz₁, hhalf, hw₁, hTrees, hJets, _, _⟩ :=
    H₁ a (ha.trans (min_le_left _ _)) w h
  have hStep : Functional.Step a 1 ![(bareCoordinate a, 0), (w 1, z₁)] U :=
    secondStep_of_explicit_carry hhalf hTrees
  have ha₂ : |bareCoordinate a| ≤ r₂ :=
    (ha.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ha₃ : |bareCoordinate a| ≤ r₃ :=
    (ha.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hratio := H₂ a ha₂ (w 1) z₁ U ell₂ z₂ hz₁ hw₁ hStep hJets
  refine ⟨U, z₁, ell₂, z₂, hStep, hJets, ?_⟩
  rw [hratio]
  exact (H₃ a ha₃).1

/-- On the actual checkerboard and printed prefixes, the second outgoing
comparison follows from the two scalar identifications. The ratio on the
chart side is the Taylor reference scalar. Each raw quartic is divided by
its own outgoing field factor squared, as in (6.49), p. 54. -/
theorem chartCalibratedSecond_comparison_of_identities_and_topShellControl
    (D : AdaptedInfraredCutoffData)
    (hDiagonal : SecondDiagonalIdentity) (hQuartic : SecondQuarticIdentity) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (v : JetFlowLocalVector) (c₁₀ cΓ₀ : ℝ),
      JetKernelTreeShellControl ((chartTwoStartUnitCandidate D.shell).pair
        (fun _ : Fin 1 => (v, 0))) (Real.sqrt 2 * κ) (infraredScale D.shell 0) c₁₀ cΓ₀ →
      ∃ r A Q J : ℝ, 0 < r ∧ 0 ≤ A ∧ 0 ≤ Q ∧ 0 ≤ J ∧
      ∀ (a : ℝ) (h : Hist 1) (w : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
        |bareCoordinate a| / 4 ≤ η → (∀ k ≤ 1, |w k / 4| ≤ η) →
        ‖KernelChart.z h‖ ≤ 1 / 2 →
        (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
        (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
        (h (Fin.last 1)).1.2.2 = (w 1 : ℂ) / 2 →
        Functional.HasPrintedTrajectory a w →
        ∃ (U : Action 2) (z₁ ell₂ z₂ : ℝ),
          Functional.Step a 1 ![(bareCoordinate a, 0), (w 1, z₁)] U ∧
          Jets 2 U ell₂ z₂ ∧ w 2 = ell₂ / (1 + z₂)^2 ∧
          let C := chartTwoStartUnitCandidate D.shell
          let B := C.step (fun _ : Fin 1 => (v, 0)) (chartCellBare a)
          let L := (C.read h (C.step h (C.next (j := 0) h B))).1.quartic
          let ρ := (criticalCausalNormalization
            (criticalCanonicalNormalizationJet D (fun k => w k / 4))).z 2
          ‖(ρ : ℂ) - (z₂ : ℂ)‖ ≤ (Real.sqrt 2 * A) * η * (2 : ℝ)^(-(1 / 2 : ℝ)) ∧
          ‖quarticIncrement L (ρ : ℂ) (h (Fin.last 1)).1.2.2 / 2 -
              ((w 2 : ℂ) - (w 1 : ℂ)) / 4‖ ≤
            (Real.sqrt 2 * (4 * (J + Q) + 16 * (1 + Q) * A)) * η ^ 2 *
              (2 : ℝ)^(-(1 / 2 : ℝ)) := by
  obtain ⟨κ, hκ, HChart⟩ := chartCalibratedSecond_actual_quartic_le_of_topShellControl D.shell
  obtain ⟨r₁, A, Q, hr₁, hA, hQ, HOut⟩ :=
    chartCalibratedSecond_comparison_of_pointJets_and_chartQuartic D
  obtain ⟨r₂, hr₂, HNative⟩ :=
    Functional.HasPrintedTrajectory.second_jets_of_identities hDiagonal hQuartic
  refine ⟨κ, hκ, fun v c₁₀ cΓ₀ top => ?_⟩
  obtain ⟨r₃, J, hr₃, hJ, HChart⟩ := HChart v c₁₀ cΓ₀ top
  refine ⟨min r₁ (min (r₂ / 4) r₃), A, Q, J, lt_min hr₁ (lt_min (by positivity) hr₃),
    hA, hQ, hJ, ?_⟩
  intro a h w η hη hηr ha hHist hzh hν hv hu hw
  have hη₂ := (hηr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη₃ := (hηr.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hs : |bareCoordinate a| ≤ r₂ := by linarith only [ha, hη₂]
  obtain ⟨U, z₁, ell₂, z₂, hStep, _, hJets, _, hw₂, hratio, hell⟩ := HNative a hs w hw
  refine ⟨U, z₁, ell₂, z₂, hStep, hJets, hw₂, ?_⟩
  let C := chartTwoStartUnitCandidate D.shell
  let B := C.step (fun _ : Fin 1 => (v, 0)) (chartCellBare a)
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
