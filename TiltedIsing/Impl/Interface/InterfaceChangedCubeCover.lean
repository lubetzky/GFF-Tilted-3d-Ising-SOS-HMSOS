-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceVerticalSupportSheet
public import TiltedIsing.Impl.Interface.InterfaceGroupCubeLocality

/-! # Every changed cube of a window history is covered by a translate of a box face

The proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], the sentence "Their projections connect it to the same component of the expanded footprint" (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]), and the covering `eq:interface-perturbed-expanded-
footprint` (§3.3.6 [`sec:interface-perturbed-projected-history`]).

For a complete history `K` all of whose atoms have their expanded pattern in a window `W` covered by a finite
set `A` of reference faces, every cube `a` with `K.interface a ≠ φ a` has the diagonal projection
`diagProj a` within sup-distance one of `diagProj r.1.1 + diagonalPeriods p` for some `r ∈ A` and some
period `p`. This is the quotient-level covering by the expanded footprint of the atom owning the column
of `a`; it determines `diagProj a` only modulo the diagonal period lattice.

PROVEN here: `interface_changedCube_cover`. Inputs used: `interfaceHistory_interface_eq_of_owner`,
`interfaceHistory_interface_eq_of_no_owner`, `interfaceAtom_changedCube_projection`. The hypothesis `hexp`
(every atom's expanded pattern lies in `W`) is discharged for a window history by the enlargement's `cover`
clause and the window condition (`InterfaceWindowHistoryLocalization`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Both honeycomb vertices of a projected plaquette lie within sup-distance one of the diagonal
projection of the base cube. -/
theorem plaquetteEdge_diag_near (b : Cube) (i : Fin 3) (v : HexVertex)
    (hv : v = (plaquetteEdge b i).1 ∨ v = (plaquetteEdge b i).2) :
    |v.1.1 - (diagProj b).1| ≤ 1 ∧ |v.1.2 - (diagProj b).2| ≤ 1 := by
  fin_cases i <;> rcases hv with rfl | rfl <;>
    simp [plaquetteEdge, blackVertex, whiteVertex]

/-- The diagonal projection is equivariant for the period maps. -/
theorem diagProj_add_physicalPeriods (n Θ₁ Θ₂ : ℕ+) (b : Cube) (p : HexCoord) :
    diagProj (b + physicalPeriods n Θ₁ Θ₂ p) = diagProj b + diagonalPeriods n Θ₁ Θ₂ p :=
  (diagonalProjection).map_add b (physicalPeriods n Θ₁ Θ₂ p)

/-- Two oriented faces with the same physical orbit differ by a physical period. -/
theorem faceOrbit_exists_period (n Θ₁ Θ₂ : ℕ+) (q r : OrientedReferenceFace)
    (he : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r) :
    ∃ p : HexCoord, q.1.1 = r.1.1 + physicalPeriods n Θ₁ Θ₂ p := by
  have hc := congrArg (fun x => x.1.1) he
  have hp : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    rw [← interface_quotientPhysicalPeriods]
    exact QuotientAddGroup.eq_iff_sub_mem.mp hc
  obtain ⟨p, hp⟩ := hp
  exact ⟨p, by rw [hp]; abel⟩

section Cover

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- **Covering of changed cubes by box faces, modulo the diagonal periods.**  Let `K` be a complete
history, `A` a finite set of reference faces, `W` a window of faces each the quotient of a face of `A`, and
suppose the expanded pattern of every atom of `K` lies in `W`.  Then every cube `a` where the interface
differs from the reference has `diagProj a` within sup-distance one of `diagProj r.1.1 + diagonalPeriods p`
for a face `r ∈ A` and a period `p`. -/
theorem interface_changedCube_cover (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (A : Finset OrientedReferenceFace)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWA : ∀ w ∈ W, ∃ r ∈ A, quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = w)
    (hexp : ∀ G ∈ interfaceHistoryAtoms K, interfacePerturbedExpandedPattern G ⊆ W)
    (a : Cube) (ha : K.interface a ≠ φ.1 a) :
    ∃ r ∈ A, ∃ p : HexCoord,
      |(diagProj a).1 - (diagProj r.1.1).1 - (diagonalPeriods n Θ₁ Θ₂ p).1| ≤ 1 ∧
      |(diagProj a).2 - (diagProj r.1.1).2 - (diagonalPeriods n Θ₁ Θ₂ p).2| ≤ 1 := by
  have hown : ∃ G ∈ interfaceHistoryAtoms K, InterfaceAtomOwns G (axisPlanePoint 2 a) := by
    by_contra hno
    push Not at hno
    exact ha (interfaceHistory_interface_eq_of_no_owner K a hno)
  obtain ⟨G, hG, hGo⟩ := hown
  have hGa : G.history.interface a ≠ φ.1 a := by
    rw [← interfaceHistory_interface_eq_of_owner K G hG a hGo]; exact ha
  have hproj := interfaceAtom_changedCube_projection G a hGa
    (interfaceBond_mem_cubeProjection_left (a, 0))
  obtain ⟨q, hq, hv⟩ := hproj
  have hqW : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∈ W := by
    apply hexp G hG
    rw [interfacePerturbedExpandedPattern, Set.Finite.mem_toFinset]
    exact ⟨q, hq, rfl⟩
  obtain ⟨r, hrA, hrq⟩ := hWA _ hqW
  obtain ⟨p, hp⟩ := faceOrbit_exists_period n Θ₁ Θ₂ q r hrq.symm
  refine ⟨r, hrA, p, ?_⟩
  have hnear := plaquetteEdge_diag_near q.1.1 q.1.2 _ hv
  have hv1 : (plaquetteEdge a 0).1.1 = diagProj a := rfl
  rw [hv1, hp, diagProj_add_physicalPeriods] at hnear
  obtain ⟨h1, h2⟩ := hnear
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  constructor
  · convert h1 using 2; ring
  · convert h2 using 2; ring

end Cover

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interface_changedCube_cover`

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (the expanded footprints contain the projections of all changed cubes) and
`eq:interface-perturbed-expanded-footprint` (§3.3.6 [`sec:interface-perturbed-projected-history`]).  Lean: fix a torus, a monotone reference, a complete
history `K`, a finite set `A` of oriented reference faces, a window `W` of quotient faces each the quotient of a
face of `A` (`hWA`), and suppose every atom of `K` has its expanded pattern in `W` (`hexp`); for every cube `a`
with `K.interface a ≠ φ a` there are `r ∈ A` and a period `p` with `|diagProj a - diagProj r.1.1 -
diagonalPeriods p| ≤ 1` coordinatewise.  Quantifier order: history, faces, window, cube.  No constants.
Premises: `hWA` is the window cover (for a window history: `hWbox`), `hexp` is discharged for window histories by
the `cover` clause of the enlargement and the window condition.
-/
