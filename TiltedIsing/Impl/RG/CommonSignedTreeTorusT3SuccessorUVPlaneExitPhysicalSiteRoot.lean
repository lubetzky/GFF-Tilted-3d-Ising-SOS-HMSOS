-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPhysicalSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalCanonicalCell
import Mathlib.Tactic

/-! # The matched site lift fixes the primitive sites near the root

If a plane coordinate lies strictly within a quarter of the systole of the root, the root-based
canonical lift of its class is the coordinate itself. Hence the site assignment `hs` of the section
theorem gives `site (loc x) = torusFirstStepModeCoordinates x.1` on the support of every input
supported near the root.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The root-based lift of the class of a coordinate within a quarter systole of the root is the
coordinate. -/
theorem physicalT3UVMatchedSiteLift_of_short (T : RGTorusShape) (root x : HexCoord)
    (h : momentumNorm (rgIntegerDisplacement (x - root)) < vacuumTreeSystole T / 4) :
    physicalT3UVMatchedSiteLift T root (x : X[T]) = x := by
  unfold physicalT3UVMatchedSiteLift
  rw [torusFirstStepModeQuotientEquiv_mk]
  have hs : momentumNorm (rgIntegerDisplacement (torusFirstStepModeCoordinates.symm
      ((torusFirstStepModeCoordinates x) - torusFirstStepModeCoordinates root))) <
        vacuumTreeSystole T / 4 := by
    rw [← map_sub, AddEquiv.symm_apply_apply]
    exact h
  have h2 := physicalT3CanonicalWindowLeg_of_short T (torusFirstStepModeCoordinates root)
    ((jetBlackLabel 0, JetMultiIndex.zero), torusFirstStepModeCoordinates x) hs
  have h3 := congrArg Prod.snd h2
  change (physicalT3CanonicalWindowLeg T (torusFirstStepModeCoordinates root)
    ((jetBlackLabel 0, JetMultiIndex.zero), (torusFirstStepModeCoordinates x : Pt ⧸
      torusFirstStepModePeriodLattice T))).2 = torusFirstStepModeCoordinates x at h3
  rw [h3, AddEquiv.symm_apply_apply]

/-- The site assignment of the section theorem gives the primitive sites of every input supported
within a quarter systole of the root. -/
theorem uvPlane_hsite_of_matchedSiteLift (T : RGTorusShape) (root : HexCoord)
    (inputs : Finset TorusFirstTreesPlanarInput) {a : ℕ} (s : Fin a → Pt) (loc : HexVertex → Fin a)
    (hs : ∀ q : X[T], ∀ b : Bool,
      s (loc (physicalT3UVMatchedSiteLift T root q, b)) =
        torusFirstStepModeCoordinates (physicalT3UVMatchedSiteLift T root q))
    (hroot : ∀ P ∈ inputs, ∀ x ∈ P.support,
      momentumNorm (rgIntegerDisplacement (x.1 - root)) < vacuumTreeSystole T / 4) :
    ∀ P ∈ inputs, ∀ x ∈ P.support, s (loc x) = torusFirstStepModeCoordinates x.1 := by
  intro P hP x hx
  have h := hs (x.1 : X[T]) x.2
  rw [physicalT3UVMatchedSiteLift_of_short T root x.1 (hroot P hP x hx)] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
