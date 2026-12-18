-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalKernelAddGram
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedSection

/-! # Read the selected family kernel on matched torus sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- On the original matched site lift, the physical covariance of the
selected family kernel is its plane kernel between the lifted mode
coordinates, multiplied by the two unit endpoint gauges. -/
theorem uvPrincipalMatchedSiteCovariance_eq_familyKernel
    {T : RGTorusShape} {ι : Type*} {C : FirstStepFamilyGramConstants}
    (D : FirstStepFamilyCovariance ι C) (member : ι)
    (y : Fin 3 → ℂ) (o : Q[T] → HexCoord) {n : ℕ}
    (loc : HexVertex → Fin n) (s : Fin n → ℤ × ℤ)
    (hs : ∀ q : Q[T], ∀ b : Bool,
      s (loc (o q,b)) = torusFirstStepModeCoordinates (o q)) :
    let fast : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      D.kernel member (s a-s b)
    ∀ i j : Fin (Fintype.card Q[T]),
      physicalT3MatchedSiteCovariance y o loc fast i j =
        torusFirstTreesWhiteSiteGauge y (o (rgBerezinCoordinateIndex T i)) *
          D.kernel member
            (torusFirstStepModeCoordinates (o (rgBerezinCoordinateIndex T i)) -
              torusFirstStepModeCoordinates (o (rgBerezinCoordinateIndex T j))) *
          torusFirstTreesBlackSiteGauge y (o (rgBerezinCoordinateIndex T j)) := by
  intro fast i j
  simp [physicalT3MatchedSiteCovariance, fast, whiteVertex, blackVertex, hs]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

