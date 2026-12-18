-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ProjectionQuotientArea

/-! # Two triangle incidences per actual physical face orbit

See the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]. The physical cube quotient and diagonal triangle
quotient are the carriers. The normal direction stays in the
face-orbit label, including on tori with parallel edges.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

variable {n Θ₁ Θ₂ : ℕ+}

/-- Equal physical cube classes project to equal triangle incidences
for each fixed directional face. -/
theorem quotientPlaquetteTriangles_eq_of_cubeOrbit_eq (c d : Cube) (i : Fin 3)
    (h : (QuotientAddGroup.mk c :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) = QuotientAddGroup.mk d) :
    quotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (c, i) =
      quotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (d, i) := by
  have hp := QuotientAddGroup.eq_iff_sub_mem.mp h
  rw [interface_quotientPhysicalPeriods] at hp
  have hd : diagProj c - diagProj d ∈ diagonalLattice n Θ₁ Θ₂ := by
    rw [diagonalLattice_eq_map]
    refine ⟨c - d, hp, ?_⟩
    exact map_sub diagonalProjection c d
  have hblack : quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c i).1 =
      quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge d i).1 := by
    apply (quotientHex_eq_iff _ _ _).mpr
    constructor
    · convert hd using 1
      fin_cases i <;> simp [plaquetteEdge, blackVertex] <;> abel
    · fin_cases i <;> rfl
  have hwhite : quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge c i).2 =
      quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge d i).2 := by
    apply (quotientHex_eq_iff _ _ _).mpr
    constructor
    · convert hd using 1
      fin_cases i <;> simp [plaquetteEdge, whiteVertex] <;> abel
    · fin_cases i <;> rfl
  simp only [quotientPlaquetteTriangles, hblack, hwhite]

/-- The two actual quotient triangles of a physical geometric face orbit. -/
def interfaceQuotientPlaquetteTriangles
    (b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  quotientPlaquetteTriangles ((QuotientAddGroup.mk_surjective b.1).choose, b.2)

/-- Independence of the chosen physical cube representative. -/
theorem interfaceQuotientPlaquetteTriangles_mk (b : Bond) :
    interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
      (QuotientAddGroup.mk b.1, b.2) = quotientPlaquetteTriangles b :=
  quotientPlaquetteTriangles_eq_of_cubeOrbit_eq _ b.1 b.2
    (QuotientAddGroup.mk_surjective (QuotientAddGroup.mk b.1)).choose_spec

/-- Each physical face orbit has two distinct triangle incidences. -/
theorem interfaceQuotientPlaquetteTriangles_card
    (b : PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂) × Fin 3) :
    (interfaceQuotientPlaquetteTriangles b).card = 2 :=
  quotientPlaquetteTriangles_card _

/-- Projection of an actual face triangle gives the corresponding
quotient face incidence. -/
theorem quotientHex_mem_interfaceQuotientPlaquetteTriangles (b : Bond) (q : HexVertex)
    (hq : q ∈ projectedPlaquetteTriangles b) :
    quotientHex (diagonalLattice n Θ₁ Θ₂) q ∈
      interfaceQuotientPlaquetteTriangles (QuotientAddGroup.mk b.1, b.2) := by
  rw [interfaceQuotientPlaquetteTriangles_mk]
  have he : q = (plaquetteEdge b.1 b.2).1 ∨ q = (plaquetteEdge b.1 b.2).2 := by
    simpa [projectedPlaquetteTriangles] using hq
  rcases he with rfl | rfl <;> simp [quotientPlaquetteTriangles]

end
end TiltedIsing.Impl.Interface
