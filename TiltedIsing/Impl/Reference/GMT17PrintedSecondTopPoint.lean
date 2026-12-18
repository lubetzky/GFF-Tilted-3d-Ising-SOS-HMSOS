-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
public import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementMass
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import Mathlib.Tactic

/-! # Signed reassembly of rooted top coefficients used by a second-shell parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The fiber of the first fast shell over a fixed complete retained
word. It retains ordered retained legs, signs, the contour placements,
and the entire connected Pfaffian before taking the sum. -/
abbrev TopRetainedPlacement {d : ℕ} (w : RootedTopWord d) :=
  {u : TopCanonicalPlacement d // (topContourPlacementDatum u.1.2 u.2).1 = w}

/-- A parent can consume the full signed rooted coefficient of a
first-shell successor. This is the point-word form of the top
reindexing, with the external Fermi phases restored. -/
theorem topRetainedPlacement_hasSum_of_rootedMass {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (w : RootedTopWord d) :
    HasSum (fun u : TopRetainedPlacement w => topPlacedCoefficient a u.val)
      ((∏ j, fermiPhase (w.val j).2 (w.val j).1) *
        planeFastContribution 0 (planeBare a) d w.val) := by
  classical
  let proj (u : TopCanonicalPlacement d) := (topContourPlacementDatum u.1.2 u.2).1
  let W (v : RootedTopWord d) : ℂ := if v = w then 1 else 0
  have hW (v : RootedTopWord d) : ‖W v‖ ≤ ‖rootedTopWeight v‖ := by
    rw [norm_rootedTopWeight]
    by_cases hv : v = w
    · simp [W, hv]
    · simpa only [W, ite_eq_right hv, norm_zero] using (by positivity : 0 ≤ 1 + ‖realPosition (v.val 1).1‖)
  have hsum := topPlacedCoefficient_tsum_eq_native h W hW
  have hs : Summable (fun u : TopCanonicalPlacement d => topPlacedCoefficient a u) :=
    (topPlacedCoefficient_weighted_norm_summable h).of_norm_bounded fun u => by
      rw [norm_mul, norm_rootedTopWeight]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  have he : (∑' u : TopRetainedPlacement w, topPlacedCoefficient a u.val) =
      (∏ j, fermiPhase (w.val j).2 (w.val j).1) * planeFastContribution 0 (planeBare a) d w.val := by
    calc
      _ = ∑' u : TopCanonicalPlacement d, W (proj u) * topPlacedCoefficient a u := by
        change (∑' u : {u // proj u = w}, topPlacedCoefficient a u.val) = _
        refine (tsum_subtype (s := {u | proj u = w}) (f := topPlacedCoefficient a)).trans ?_
        apply tsum_congr
        intro u
        by_cases hu : proj u = w <;> simp [Set.indicator, W, hu, proj] at *
      _ = _ := hsum.trans (by rw [tsum_eq_single w (fun v hv => by simp [W, hv])]; simp [W])
  rw [← he]
  exact (hs.subtype {u | proj u = w}).hasSum

/-- One radius supplies the signed child reassembly in every fixed
degree used by a first-inner-shell parent. -/
theorem topRetainedPlacement_hasSum :
    ∃ r > 0, ∀ (a : ℝ), |bareCoordinate a| ≤ r →
      ∀ d (w : RootedTopWord d),
        HasSum (fun u : TopRetainedPlacement w => topPlacedCoefficient a u.val)
          ((∏ j, fermiPhase (w.val j).2 (w.val j).1) *
            planeFastContribution 0 (planeBare a) d w.val) := by
  obtain ⟨r, hr, H⟩ := rootedTopWick_norm_summable_allDegrees
  exact ⟨r, hr, fun a ha d => topRetainedPlacement_hasSum_of_rootedMass (H a ha d)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
