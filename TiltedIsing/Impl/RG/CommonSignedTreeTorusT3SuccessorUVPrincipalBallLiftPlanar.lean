-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalBallLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPhysicalSection
import Mathlib.Tactic

/-! # The root-ball mask from planar lifts of the pattern

If every vertex of a quotient pattern has a planar lift in the open quarter-systole ball around a
planar root, then every vertex has its `o`-lift in that ball for the root-based matched site lift
`o`, and the centre `o root` of the ball mask is the planar root. This is the form in which the
planar parent hypothesis `hroot` of the principal parent theorem gives the root-ball mask.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The systole of a torus is positive. -/
theorem uvVacuumTreeSystole_pos (T : RGTorusShape) : 0 < vacuumTreeSystole T := by
  obtain ⟨p,hp,h⟩ := (vacuumTreeSystole_spec T).1
  have hn : p.val ≠ 0 := fun hz => hp (Subtype.ext hz)
  rw [h]
  unfold momentumNorm rgIntegerDisplacement
  apply Real.sqrt_pos.mpr
  by_contra hle
  have h1 : ((p.val.1 : ℤ) : ℝ) ^ 2 + ((p.val.2 : ℤ) : ℝ) ^ 2 ≤ 0 := not_lt.mp hle
  have h2 : ((p.val.1 : ℤ) : ℝ) = 0 := by nlinarith [sq_nonneg ((p.val.1 : ℤ) : ℝ), sq_nonneg ((p.val.2 : ℤ) : ℝ)]
  have h3 : ((p.val.2 : ℤ) : ℝ) = 0 := by nlinarith [sq_nonneg ((p.val.1 : ℤ) : ℝ), sq_nonneg ((p.val.2 : ℤ) : ℝ)]
  exact hn (Prod.ext (by exact_mod_cast h2) (by exact_mod_cast h3))

/-- The root-based matched site lift fixes the planar root. -/
theorem uvMatchedSiteLift_root (T : RGTorusShape) (rootHex : HexCoord) :
    physicalT3UVMatchedSiteLift T rootHex (rootHex : X[T]) = rootHex := by
  apply physicalT3_uvMatchedSiteLift_eq_of_short
  have h0 : rgIntegerDisplacement (rootHex - rootHex) = 0 := by
    simp [rgIntegerDisplacement]
  rw [h0]
  have : momentumNorm (0 : ℝ × ℝ) = 0 := by simp [momentumNorm]
  rw [this]
  exact div_pos (uvVacuumTreeSystole_pos T) (by norm_num)

/-- A pattern all of whose vertices have a planar lift in the open quarter-systole ball around a
planar root has all its vertices in the ball mask of the root-based matched site lift, centred at
the lift of the root. -/
theorem uvPatternInBall_of_planarLifts (T : RGTorusShape) (rootHex : HexCoord)
    (P : RGTorusPattern T)
    (h : ∀ x ∈ rgTorusPatternSupport P, ∃ x' : HexCoord, (x' : X[T]) = x.1 ∧
      momentumNorm (rgIntegerDisplacement (x' - rootHex)) < vacuumTreeSystole T / 4) :
    UVPatternInBall (physicalT3UVMatchedSiteLift T rootHex) rootHex P := by
  unfold UVPatternInBall
  intro x hx
  obtain ⟨x',hx',hn⟩ := h x hx
  rw [← hx', physicalT3_uvMatchedSiteLift_eq_of_short T rootHex x' hn]
  exact hn

/-- The centre of the ball mask for the root-based matched site lift at the quotient class of the
planar root is the planar root. -/
theorem uvPatternInBall_center (T : RGTorusShape) (rootHex : HexCoord) :
    physicalT3UVMatchedSiteLift T rootHex (rootHex : X[T]) = rootHex :=
  uvMatchedSiteLift_root T rootHex

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
