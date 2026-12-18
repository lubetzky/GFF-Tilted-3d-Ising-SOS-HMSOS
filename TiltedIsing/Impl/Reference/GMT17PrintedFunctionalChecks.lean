-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
public import TiltedIsing.Impl.Reference.GMT17NativePlaneReadoutChecks
import TiltedIsing.Impl.Reference.GMT17PrintedSecondReadout
import TiltedIsing.Impl.Reference.GMT17PrintedTopGermReadouts
import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import Mathlib.Tactic

/-! # First and second readouts of the functional printed flow -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed.Functional

open GMT17Native

/-- The top shell of (6.52), p. 54, has a tested successor on the
bare interaction interval. -/
theorem topStep_exists :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∃ U : Action 1, Step a 0 (fun _ => (bareCoordinate a, 0)) U := by
  obtain ⟨r, hr, h⟩ := GMT17Printed.topStep_exists
  refine ⟨r, hr, fun a ha => ?_⟩
  obtain ⟨U, hU⟩ := h a ha
  exact ⟨U, (step_iff_relational (fun _ => by norm_num)).mpr hU⟩

/-- The first normalized readout in (6.49)–(6.53), pp. 53–54,
is the readout of the same successor of the functional tree sum. -/
theorem HasPrintedTrajectory.first_readout {a w} (h : HasPrintedTrajectory a w) :
    w 0 = bareCoordinate a ∧
    ∃ (U : Action 1) (ell z : ℝ),
      Step a 0 (fun _ => (bareCoordinate a, 0)) U ∧
      Jets 1 U ell z ∧ 1 + z ≠ 0 ∧ w 1 = ell / (1 + z)^2 := by
  obtain ⟨h₀, U, ell, z, hs, hJ, hZ, hw⟩ := (hasPrintedTrajectory_iff_relational.mp h).first_readout
  exact ⟨h₀, U, ell, z, (step_iff_relational (fun _ => by norm_num)).mpr hs, hJ, hZ, hw⟩

/-- The second successor with the explicit unary carry removed from
the outer sum. Both measured jets use the full tested action, as in
(6.47), (6.49), and (6.52)–(6.53), pp. 53–54. -/
theorem HasPrintedTrajectory.second_readout {a w} (h : HasPrintedTrajectory a w) :
    ∃ (U₁ : Action 1) (U₂ : Action 2) (ell₁ z₁ ell₂ z₂ : ℝ),
      Step a 0 (fun _ => (bareCoordinate a, 0)) U₁ ∧
      Jets 1 U₁ ell₁ z₁ ∧ w 1 = ell₁ / (1 + z₁)^2 ∧
      (let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w 1, z₁)]
       ∀ d q, HasSum (fun τ : ShellTree 1 => treeValue a 1 s d (Sum.inr τ) q)
         (U₂ d q - localQuartic 2 (w 1) d q)) ∧
      Jets 2 U₂ ell₂ z₂ ∧ 1 + z₂ ≠ 0 ∧
      w 2 - w 1 = ((ell₂ - w 1) - w 1 * (2 * z₂ + z₂^2)) / (1 + z₂)^2 := by
  obtain ⟨U₁, U₂, ell₁, z₁, ell₂, z₂, hs, hj, hw, ht, hj₂, hz₂, hβ⟩ :=
    (hasPrintedTrajectory_iff_relational.mp h).second_readout
  refine ⟨U₁, U₂, ell₁, z₁, ell₂, z₂, (step_iff_relational (fun _ => by norm_num)).mpr hs,
    hj, hw, ?_, hj₂, hz₂, hβ⟩
  dsimp only
  intro d q
  obtain ⟨t, ht', hs'⟩ := ht d q
  exact hs'.congr_fun fun τ => (treeValue_eq_of_relational (ht' τ)).symm

/-- Both conserving first jets of (6.17), (6.21) and (6.33),
pp. 49–51, computed from the functional first step. -/
theorem printed_top_jets :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∀ {w : ℝ} {U : Action 1} {ell z : ℝ},
      Step a 0 (fun _ => (w, 0)) U → Jets 1 U ell z →
      (ell : ℂ) = (bareCoordinate a : ℂ) + planeEll (planeFastContribution 0 (planeBare a)) ∧
      (z : ℂ) = planeRatio (planeFastContribution 0 (planeBare a)) := by
  obtain ⟨r, hr, h⟩ := GMT17Printed.printed_top_jets
  exact ⟨r, hr, fun a ha _ _ _ _ hs hj =>
    h a ha ((step_iff_relational (fun _ => by norm_num)).mp hs) hj⟩

/-- The first normalized quartic differs from the bare value on the
punctured interval, now for the functional trajectory. -/
theorem first_ne_initial :
    ∃ r > 0, ∀ a : ℝ, 0 < |a| → |a| < r → ∀ w,
      HasPrintedTrajectory a w → w 1 ≠ w 0 := by
  obtain ⟨r, hr, h⟩ := GMT17Printed.first_ne_initial
  exact ⟨r, hr, fun a ha hb w hw => h a ha hb w (hasPrintedTrajectory_iff_relational.mp hw)⟩

end TiltedIsing.Impl.Reference.GMT17Printed.Functional
