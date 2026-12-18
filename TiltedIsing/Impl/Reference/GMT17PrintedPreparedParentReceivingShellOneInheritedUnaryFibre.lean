-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourNestedFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquetteHigher
import Mathlib.Tactic

/-! # The shell-one inherited unary fibre of every bare endpoint -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- On one activity interval, the complete shell-one inherited unary
fibre of any bare endpoint agrees with its printed fibre in every even
external degree. Both the onsite plaquette and the longer bare contours
use the packet factorial on the same slow tests. -/
theorem printedPreparedShellOneInheritedUnary_output_hasSum (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (e : BareEndpoint) (d : ℕ), ∀ q : Probe 2 (2 * (d + 1)),
        let R := printedPreparedShellOneSeed D a z
        let τ : ShellTree 0 := ⟨0, fun _ => e⟩
        let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
        let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
        let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
        let O := (R.insert K).contract g
        HasSum (fun i :
          {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
            (O.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * preparedParentSampledForestFibre D a 0 s d q (.inr (.inl τ))) := by
  obtain ⟨rP, hrP, hP⟩ := printedPreparedShellOnePlaquette_output_hasSum_allDegrees D
  obtain ⟨rC, hrC, hC⟩ := printedPreparedShellOneContour_output_hasSum D
  refine ⟨min rP rC, lt_min hrP hrC, ?_⟩
  intro a w z ha hz e d q
  cases e with
  | plaquette => exact hP a w z (ha.trans_le (min_le_left _ _)) hz d q
  | contour b k =>
    exact hC a w z (ha.trans_le (min_le_right _ _)) hz (.contour b k) d (by simp [BareEndpoint.degree]) q

end TiltedIsing.Impl.Reference.GMT17Printed
