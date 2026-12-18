-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslatePlanar
public import TiltedIsing.Impl.Interface.InterfaceTranslateQuotient
public import TiltedIsing.Impl.Interface.ProjectionQuotientTriangles

/-! # Translation of quotient face incidences -/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The triangle incidences of a quotient face translate with the face. -/
theorem interfaceQuotientPlaquetteTriangles_translate {n Θ₁ Θ₂ : ℕ+}
    (u : Cube) (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
    (interfaceQuotientPlaquetteTriangles (quotientOrientedFaceShift _ u q).1 :
      Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
    qHexTranslate _ (diagProj u) (interfaceQuotientPlaquetteTriangles q.1) := by
  obtain ⟨⟨c, i⟩, o⟩ := q
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [show (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u
      ((QuotientAddGroup.mk c, i), o)).1 = (QuotientAddGroup.mk (c + u), i) by
        simp [quotientOrientedFaceShift, QuotientAddGroup.mk_add]]
  change ((interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
    (QuotientAddGroup.mk (c + u), i) : Finset _) : Set _) = qHexTranslate (diagonalLattice n Θ₁ Θ₂) (diagProj u)
      ((interfaceQuotientPlaquetteTriangles (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂)
        (QuotientAddGroup.mk c, i) : Finset _) : Set _)
  rw [interfaceQuotientPlaquetteTriangles_mk (c + u, i),
    interfaceQuotientPlaquetteTriangles_mk (c, i)]
  ext v
  simp [quotientPlaquetteTriangles, plaquetteEdge_translate, quotientHex, translateHex,
    qHexTranslate, QuotientAddGroup.mk_add, Prod.ext_iff, sub_eq_iff_eq_add]

/-- Translation acts bijectively on quotient triangles. -/
def quotientHexShift (L : AddSubgroup HexCoord) (z : HexCoord) :
    QuotientHexVertex L ≃ QuotientHexVertex L where
  toFun q := (q.1 + QuotientAddGroup.mk z, q.2)
  invFun q := (q.1 - QuotientAddGroup.mk z, q.2)
  left_inv q := by rcases q with ⟨x, b⟩; simp
  right_inv q := by rcases q with ⟨x, b⟩; simp

/-- Translation preserves cardinality of any finite quotient-triangle pattern. -/
theorem qHexTranslate_finset_card (L : AddSubgroup HexCoord) (z : HexCoord)
    (S : Finset (QuotientHexVertex L)) :
    (S.map (quotientHexShift L z).toEmbedding).card = S.card := by
  simp

/-- The finset image realizes the set-level translation used by planar coordinates. -/
theorem coe_quotientHexShift_map (L : AddSubgroup HexCoord) (z : HexCoord)
    (S : Finset (QuotientHexVertex L)) :
    ((S.map (quotientHexShift L z).toEmbedding : Finset _) : Set _) =
      qHexTranslate L z S := by
  ext q
  simp only [Finset.mem_coe, Finset.mem_map, qHexTranslate, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, ha, he⟩
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change a.1 + QuotientAddGroup.mk z = q.1 at he1
    change a.2 = q.2 at he2
    have : (q.1 - QuotientAddGroup.mk z, q.2) = a := by
      apply Prod.ext <;> simp [← he1, ← he2]
    simpa [this] using ha
  · intro h
    refine ⟨(q.1 - QuotientAddGroup.mk z, q.2), h, ?_⟩
    apply Prod.ext <;> simp [quotientHexShift]

/-- The incidence finset itself is the image under quotient-triangle translation. -/
theorem interfaceQuotientPlaquetteTriangles_translate_finset {n Θ₁ Θ₂ : ℕ+}
    (u : Cube) (q : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :
    interfaceQuotientPlaquetteTriangles (quotientOrientedFaceShift _ u q).1 =
      (interfaceQuotientPlaquetteTriangles q.1).map
        (quotientHexShift (diagonalLattice n Θ₁ Θ₂) (diagProj u)).toEmbedding := by
  apply Finset.coe_injective
  rw [coe_quotientHexShift_map]
  exact interfaceQuotientPlaquetteTriangles_translate u q

end
end TiltedIsing.Impl.Interface
