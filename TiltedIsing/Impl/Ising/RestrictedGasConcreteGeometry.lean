-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.RestrictedGasLimit
import Mathlib

/-!
# Concrete height cutoffs for contour clusters

The boundary and exhaustion clauses in the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`],
§6.6.1 [`sec:ising-bubbles`]. The cluster carrier is the ordered tuple carrier of the
Ursell expansion; its support is the union of the plaquette supports of its contours.
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open Filter

/-- Ordered contour tuples indexing a Ursell cluster (§6.6.1 [`sec:ising-bubbles`]). -/
abbrev MatchingSectorUrsellTuple (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
  Σ k : ℕ, Fin (k + 1) → MatchingSectorContour n Θ₁ Θ₂ M

/-- The height-`N` subcarrier of contours whose canonical zero-end fillings vanish outside
the cylinder (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] def matchingSectorHeightCylinderContours {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :
    Set (MatchingSectorContour n Θ₁ Θ₂ M) :=
  {γ | (∀ c, TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c →
        filling γ (QuotientAddGroup.mk c) = false) ∧
      ∀ c, TiltedIsing.InTopSlab n Θ₁ Θ₂ N c →
        filling γ (QuotientAddGroup.mk c) = false}

/-- The finite-height contour carrier as a subtype of the common contour carrier. -/
@[expose] abbrev MatchingSectorFiniteHeightContour {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :=
  {γ : MatchingSectorContour n Θ₁ Θ₂ M // γ ∈ matchingSectorHeightCylinderContours M N}

/-- Inclusion of the finite-height carrier into the common contour carrier. -/
@[expose] def matchingSectorFiniteHeightContourInclusion {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :
    MatchingSectorFiniteHeightContour M N → MatchingSectorContour n Θ₁ Θ₂ M := Subtype.val

/-- Ordered Ursell tuples over the finite-height contour carrier. -/
@[expose] abbrev MatchingSectorFiniteHeightUrsellTuple {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :=
  Σ k : ℕ, Fin (k + 1) → MatchingSectorFiniteHeightContour M N

/-- Apply the finite-height inclusion componentwise to an ordered Ursell tuple. -/
@[expose] def matchingSectorFiniteHeightTupleInclusion {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :
    MatchingSectorFiniteHeightUrsellTuple M N → MatchingSectorUrsellTuple n Θ₁ Θ₂ M :=
  fun K => ⟨K.1, fun i => matchingSectorFiniteHeightContourInclusion M N (K.2 i)⟩

/-- A tuple is admitted at height `N` exactly when it is in the image of the finite-height
inclusion `ι_N` (§6.6.1 [`sec:ising-bubbles`]). -/
@[expose] noncomputable def matchingSectorUrsellTupleAdmitted {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ)
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) : Bool := by
  classical
  exact decide (∃ K₀ : MatchingSectorFiniteHeightUrsellTuple M N,
    matchingSectorFiniteHeightTupleInclusion M N K₀ = K)

/-- The plaquette support of all contours in an ordered Ursell tuple. -/
@[expose] noncomputable def matchingSectorUrsellTupleSupport {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M) :
    Finset (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) := by
  classical
  exact Finset.univ.biUnion fun i => (K.2 i).val

/-- Plaquette incidence for an ordered Ursell tuple. -/
@[expose] noncomputable def matchingSectorUrsellTupleTouches {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)} :
    MatchingSectorUrsellTuple n Θ₁ Θ₂ M →
      Plaquette (contourSectorLattice n Θ₁ Θ₂ M) → Bool := by
  classical
  exact fun K p => decide (∃ q ∈ matchingSectorUrsellTupleSupport K,
    q = p ∨ (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj q p)

/-- A tuple touches a plaquette when one of its contours overlaps it or shares an edge with it,
matching the source incompatibility convention (eq. (6.41) [`eq:ising-anchored-clusters`]). -/
theorem matchingSectorUrsellTupleTouches_iff {n Θ₁ Θ₂ : ℕ+}
    {M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)}
    (K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :
    matchingSectorUrsellTupleTouches K p = true ↔
      ∃ q ∈ matchingSectorUrsellTupleSupport K,
        q = p ∨ (graph (contourSectorLattice n Θ₁ Θ₂ M)).Adj q p := by
  simp [matchingSectorUrsellTupleTouches]

/-- The exterior plaquettes of the finite-height slab `Λ_N`. -/
@[expose] def matchingSectorUrsellTupleBoundary {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (N : ℕ) :
    Set (Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :=
  {p | ∃ c, p.1 = QuotientAddGroup.mk c ∧
    (TiltedIsing.InBottomSlab n Θ₁ Θ₂ N c ∨ TiltedIsing.InTopSlab n Θ₁ Θ₂ N c)}

/-- Translation by an element of the matching-sector period lattice is the identity on quotient
plaquettes, the base fact for translation covariance on the cylinder
(§6.6.1 [`sec:ising-bubbles`]).

Statement
* Matching-sector period lattice: `contourSectorLattice n Θ₁ Θ₂ M`.
* Period translation: `v ∈ contourSectorLattice n Θ₁ Θ₂ M`.
* Plaquette: `p`.
* Conclusion: translation of the cube coordinate by the quotient class of `v` fixes `p`.
-/
theorem matchingSectorPeriodTranslation_plaquette_eq_self
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (v : Cube) (hv : v ∈ contourSectorLattice n Θ₁ Θ₂ M)
    (p : Plaquette (contourSectorLattice n Θ₁ Θ₂ M)) :
    (p.1 + QuotientAddGroup.mk v, p.2) = p := by
  have hzero : (QuotientAddGroup.mk v :
      CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) = 0 := by
    change QuotientAddGroup.mk v = QuotientAddGroup.mk (0 : Cube)
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa using hv
  rcases p with ⟨x, i⟩
  simp [hzero]

end TiltedIsing.Impl.Ising

end
