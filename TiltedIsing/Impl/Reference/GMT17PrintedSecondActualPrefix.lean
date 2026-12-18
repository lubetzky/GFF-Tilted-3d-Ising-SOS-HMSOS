-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalChecks
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedFibers
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import Mathlib.Tactic

/-! # The generated first-inner-shell prefix in the native point units -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem secondIncomingPoint_ratio (a : ℝ) :
    planeRatio (secondIncomingPoint a) = planeRatio (planeFastContribution 0 (planeBare a)) := by
  unfold planeRatio planeKineticA
  congr 1
  apply tsum_congr
  intro r
  simp only [secondIncomingPoint, planeSineTerm, planeRootedQuadratic, Pi.add_apply, planeBare, zero_add]

private theorem secondIncomingPoint_ell_of_summable {a : ℝ}
    (h : PlaneReadoutsSummable (planeFastContribution 0 (planeBare a))) :
    planeEll (secondIncomingPoint a) =
      (bareCoordinate a : ℂ) + planeEll (planeFastContribution 0 (planeBare a)) := by
  rw [← planeEll_bare]
  unfold planeEll
  rw [← (planeReadoutsSummable_bare a).1.tsum_add h.1]
  apply tsum_congr
  intro x
  unfold planeQuarticTerm
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [secondIncomingPoint, Pi.add_apply]
  ring

/-- The actual printed second prefix has the point predecessor's incoming
ratio and its normalized quartic. In particular the local endpoint used
in (6.47), p. 53, has exactly the incoming square divisor of (6.49).
The tested second tree sum and the actual outgoing square divisor
are retained for the comparison. -/
theorem Functional.HasPrintedTrajectory.second_point_prefix :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r → ∀ w : ℕ → ℝ,
      Functional.HasPrintedTrajectory a w →
      ∃ (U : Action 2) (z₁ ell₂ z₂ : ℝ),
        (z₁ : ℂ) = planeRatio (secondIncomingPoint a) ∧ ‖(z₁ : ℂ)‖ ≤ 1 / 2 ∧
        (w 1 : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) ∧
        (∀ d q, HasSum (fun τ : ShellTree 1 =>
          Functional.treeValue a 1 ![(bareCoordinate a, 0), (w 1, z₁)] d (Sum.inr τ) q)
          (U d q - localQuartic 2 (w 1) d q)) ∧
        Jets 2 U ell₂ z₂ ∧ 1 + z₂ ≠ 0 ∧ w 2 = ell₂ / (1 + z₂)^2 := by
  obtain ⟨r₁, hr₁, H₁⟩ := Functional.printed_top_jets
  obtain ⟨r₂, hr₂, H₂⟩ := planeFastContribution_top_readoutsSummable
  obtain ⟨r₃, C, hr₃, _, H₃⟩ := secondPreparedKernel_pinned_support_mass_le 1 le_rfl 0
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), ?_⟩
  intro a ha w hW
  obtain ⟨U₁, U₂, ell₁, z₁, ell₂, z₂, hStep, hJets, hQuartic, hTrees, hJets₂, hZ₂, hBeta⟩ :=
    hW.second_readout
  obtain ⟨hell, hz⟩ := H₁ a (ha.trans (min_le_left _ _)) hStep hJets
  have hRatio : (z₁ : ℂ) = planeRatio (secondIncomingPoint a) :=
    hz.trans (secondIncomingPoint_ratio a).symm
  have hhalf : ‖(z₁ : ℂ)‖ ≤ 1 / 2 := by
    rw [hRatio]
    exact (H₃ a ((ha.trans (min_le_right _ _)).trans (min_le_right _ _))).1
  have hEll : (ell₁ : ℂ) = planeEll (secondIncomingPoint a) :=
    hell.trans (secondIncomingPoint_ell_of_summable
      (H₂ a ((ha.trans (min_le_right _ _)).trans (min_le_left _ _)))).symm
  have hNorm : (w 1 : ℂ) = planeNormalizedQuartic (secondIncomingPoint a) := by
    rw [hQuartic, planeNormalizedQuartic]
    push_cast
    rw [hEll, hRatio]
  have hOut : w 2 = ell₂ / (1 + z₂)^2 := by
    rw [show ((ell₂ - w 1) - w 1 * (2 * z₂ + z₂^2)) / (1 + z₂)^2 =
      ell₂ / (1 + z₂)^2 - w 1 by field_simp [hZ₂]; ring] at hBeta
    linarith only [hBeta]
  exact ⟨U₂, z₁, ell₂, z₂, hRatio, hhalf, hNorm, hTrees, hJets₂, hZ₂, hOut⟩

end TiltedIsing.Impl.Reference.GMT17Printed
