-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionExcess
public import TiltedIsing.Impl.Interface.HistorySymmetricDifference
import TiltedIsing.Impl.Tetris.SortingPeriodic

/-! # The three-surface projection estimate

The proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`] applies the projected-excess bound to three reconstructed
surfaces and takes their union. This module proves that geometric sum
step for actual periodic surfaces. Its hypotheses are the removed-face
conditions of the individual projected-excess theorem. Applying it to
isolated histories still requires their admissibility, removed-face
containment, and the per-defect excess allocation.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos

variable {n Θ₁ Θ₂ : ℕ+}

/-- The elementary triangle orbits covered by actual changed cubes,
eq. (3.33) [`eq:interface-perturbed-expanded-footprint`]. -/
def interfaceChangedTriangleOrbits (L reference : PeriodicTorusSurface n Θ₁ Θ₂) :
    Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  quotientHex (diagonalLattice n Θ₁ Θ₂) '' projectCubeSet {c | L.1 c ≠ reference.1 c}

/-- The union step of the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`], before identifying the three
actual surface excesses with the allocated component excesses. This is
a helper, not the full expanded-footprint source node. -/
theorem interfaceChangedTriangleOrbits_three_le_of_removed
    (H S I reference : PeriodicTorusSurface n Θ₁ Θ₂)
    (href : IsMonotoneSurface reference.1)
    (P : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hH : interfaceQuotientFaces n Θ₁ Θ₂ reference.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ H.1 ⊆ P)
    (hS : interfaceQuotientFaces n Θ₁ Θ₂ reference.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ S.1 ⊆ P)
    (hI : interfaceQuotientFaces n Θ₁ Θ₂ reference.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ I.1 ⊆ P) :
    (((interfaceChangedTriangleOrbits H reference ∪
      interfaceChangedTriangleOrbits S reference ∪
      interfaceChangedTriangleOrbits I reference) \
        interfaceQuotientPatternTriangles P).ncard : ℤ) ≤
      ((TiltedIsing.isingEnergy n H.1 : ℤ) - torusArea n Θ₁ Θ₂) +
      ((TiltedIsing.isingEnergy n S.1 : ℤ) - torusArea n Θ₁ Θ₂) +
      ((TiltedIsing.isingEnergy n I.1 : ℤ) - torusArea n Θ₁ Θ₂) := by
  have h₁ := interfaceProjectionExcess.1 H reference href P hH
  have h₂ := interfaceProjectionExcess.1 S reference href P hS
  have h₃ := interfaceProjectionExcess.1 I reference href P hI
  rw [Set.union_sdiff_distrib, Set.union_sdiff_distrib]
  have hu := (Set.ncard_union_le
    ((interfaceChangedTriangleOrbits H reference \ interfaceQuotientPatternTriangles P) ∪
      (interfaceChangedTriangleOrbits S reference \ interfaceQuotientPatternTriangles P))
    (interfaceChangedTriangleOrbits I reference \ interfaceQuotientPatternTriangles P)).trans
      (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  have hu' := Int.ofNat_le.mpr hu
  simp only [Nat.cast_add] at hu'
  exact hu'.trans (add_le_add (add_le_add h₁ h₂) h₃)

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Removed reference faces at either lower stage belong to the same
old base footprints as the complete history (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem CompleteInterfaceHistory.lowerRemovedFaces_subset
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : X.FootprintsIn W) :
    (interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ X.lower.intermediate ⊆ W) ∧
    (interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ X.lower.finalSurface ⊆ W) := by
  have hcover (d : HistoryDefect X.lower) (q : OrientedReferenceFace)
      (hq : q ∈ historyAssignedFootprint X.lower d) :
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ W := by
    apply X.assignedFootprint_subset W hW
      (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk d))
    exact ⟨q, Set.mem_iUnion₂.mpr ⟨d,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hq⟩, rfl⟩
  constructor
  · rintro q ⟨⟨r, hr, rfl⟩, hn⟩
    have hrn : r ∉ orientedReferenceFaces X.lower.intermediate :=
      fun h => hn ⟨r, h, rfl⟩
    rw [X.lower.intermediateIsPatch] at hrn
    obtain ⟨a, ha, hra⟩ := combineAxisDefectFamily_removed_face
      X.lower.outerDefects X.lower.outerSeparated r ⟨hr, hrn⟩
    exact hcover (Sum.inl ⟨a, ha⟩) r (axisDefectRemovedFaces_subset a hra)
  · rintro q ⟨⟨r, hr, rfl⟩, hn⟩
    have hrn : r ∉ orientedReferenceFaces X.lower.finalSurface :=
      fun h => hn ⟨r, h, rfl⟩
    obtain ⟨d, hd⟩ := history_removed_face_mem_assigned X.lower r ⟨hr, hrn⟩
    exact hcover d r hd

/-- All three actual stages together add at most three times the
history's excess in projected triangles outside the old footprint patch
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). This applies to a complete admissible history; no
claim about the admissibility of raw isolated reconstructions is made. -/
theorem interfaceHistory_threeStageProjectionBound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : X.FootprintsIn W) :
    ((((quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | X.lower.intermediate c ≠ φ.1 c}) ∪
      (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | X.lower.finalSurface c ≠ φ.1 c}) ∪
      (quotientHex (diagonalLattice n Θ₁ Θ₂) ''
        projectCubeSet {c | X.interface c ≠ φ.1 c})) \
      interfaceQuotientPatternTriangles W).ncard : ℝ) ≤ 3 * X.excess := by
  let H : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨X.lower.intermediate, X.lower.intermediatePeriodic⟩
  let S : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨X.lower.finalSurface, X.lower.finalPeriodic⟩
  let I : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨X.interface, X.interfaceAdmissible.choose,
      X.interfaceAdmissible.choose_spec.1⟩
  have hr := X.lowerRemovedFaces_subset W hW
  have hc := interfaceChangedTriangleOrbits_three_le_of_removed H S I φ hφ W
    hr.1 hr.2 (X.removedFaces_subset W hW)
  have hs := isingEnergy_tetris_le n Θ₁ Θ₂ X.lower.finalPeriodic.choose
    X.lower.finalSurface X.lower.finalPeriodic.choose_spec 1
  rw [X.lower.innerTetris] at hs
  have hi := isingEnergy_tetris_le n Θ₁ Θ₂ X.interfaceAdmissible.choose
    X.interface X.interfaceAdmissible.choose_spec.1 2
  rw [X.verticalTetris] at hi
  have href := interfaceMonotoneReference_area φ hφ
  dsimp [H, S, I, interfaceChangedTriangleOrbits] at hc
  have hcR := (show (_ : ℝ) ≤ _ from Int.cast_le.mpr hc)
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast] at hcR
  unfold CompleteInterfaceHistory.excess
  have hsR : (TiltedIsing.isingEnergy n X.lower.intermediate : ℝ) ≤
      TiltedIsing.isingEnergy n X.lower.finalSurface := by exact_mod_cast hs
  have hiR : (TiltedIsing.isingEnergy n X.lower.finalSurface : ℝ) ≤
      TiltedIsing.isingEnergy n X.interface := by exact_mod_cast hi
  have hrefR : (TiltedIsing.isingEnergy n φ.1 : ℝ) = torusArea n Θ₁ Θ₂ := by
    exact_mod_cast href
  linarith

end TiltedIsing.Impl.Interface
