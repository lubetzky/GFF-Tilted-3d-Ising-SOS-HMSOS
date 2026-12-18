-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedAuxiliaryHistoryFootprints
public import TiltedIsing.Impl.Interface.InterfaceTranslateFootprint
import TiltedIsing.Impl.Interface.SupportConnectivity

/-! # Lift-first interface footprints 

The interface convention at §3.3 [`sec:interface`] and the replacement for the footprint
readout in the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] select complete walls separately on each lifted collar.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)

local notation "π" => (QuotientAddGroup.mk : Square → CylAxisSquareTorus P i)

/-- The star component of a supported square in the transverse plane. -/
def liftFirstSupportComponent (E : Set Square) (a : Square) : Set Square :=
  {b | b ∈ E ∧ Relation.ReflTransGen (fun x y => x ∈ E ∧ y ∈ E ∧ SqStarAdj x y) a b}

/-- The star component of a supported root in the lifted transverse support. -/
def cylLiftedSupportComponent (D : Set (CylAxisSquareTorus P i)) (a : Square) : Set Square :=
  liftFirstSupportComponent (cylAxisSupportLift P i D) a

/-- The dots and complete walls selected by a single lifted collar. -/
def liftFirstComponentFaces (j : Fin 3) (σ : Cube → Bool) (E : Set Square)
    (a : Square) : Set OrientedReferenceFace :=
  axisReferenceFootprint j σ (nbhd2 (liftFirstSupportComponent E a))

/-- The dots and complete walls selected by the collar of the component of `a`. -/
def cylLiftFirstComponentFaces (σ : Cube → Bool) (D : Set (CylAxisSquareTorus P i))
    (a : Square) : Set OrientedReferenceFace :=
  liftFirstComponentFaces i σ (cylAxisSupportLift P i D) a

/-- The union of the lifted face sets, with the union taken after selecting edges. -/
def liftFirstFaces (j : Fin 3) (σ : Cube → Bool) (E : Set Square) : Set OrientedReferenceFace :=
  ⋃ a ∈ E, liftFirstComponentFaces j σ E a

/-- The lifted footprint of a quotient support. -/
def cylLiftFirstFaces (σ : Cube → Bool) (D : Set (CylAxisSquareTorus P i)) :
    Set OrientedReferenceFace :=
  liftFirstFaces i σ (cylAxisSupportLift P i D)

private theorem cylLiftFirst_mk_add_period (x : Square) (t : Λ) :
    π (x + axisProjection i (P t)) = π x := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨t, by change _ = x + _ - x; abel⟩

/-- Lift a quotient support path from any prescribed representative of its initial vertex. -/
theorem cylLiftFirst_path_lift {D : Set (CylAxisSquareTorus P i)} {q r : CylAxisSquareTorus P i}
    (h : Relation.ReflTransGen
      (fun u v => u ∈ D ∧ v ∈ D ∧ CylAxisQuotientSqStarAdj P i u v) q r)
    (a : Square) (ha : π a = q) :
    ∃ b : Square, π b = r ∧ Relation.ReflTransGen
      (fun x y => x ∈ cylAxisSupportLift P i D ∧ y ∈ cylAxisSupportLift P i D ∧ SqStarAdj x y)
      a b := by
  induction h with
  | refl => exact ⟨a, ha, .refl⟩
  | @tail u v _ huv ih =>
    obtain ⟨b, hb, hab⟩ := ih
    obtain ⟨x, y, hx, hy, hxy⟩ := huv.2.2
    obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (hb.trans hx.symm)
    change axisProjection i (P t) = b - x at ht
    have hbx : x + axisProjection i (P t) = b := by rw [ht]; abel
    have hy' : π (y + axisProjection i (P t)) = v :=
      (cylLiftFirst_mk_add_period P i y t).trans hy
    refine ⟨_, hy', hab.tail ⟨?_, ?_, ?_⟩⟩
    · change π b ∈ D
      exact hb.symm ▸ huv.1
    · change π (y + axisProjection i (P t)) ∈ D
      exact hy'.symm ▸ huv.2.1
    · simpa only [hbx] using sqStarAdj_translate hxy (axisProjection i (P t))

/-- Each lifted component of a connected support projects onto the entire support. -/
theorem cylLiftedSupportComponent_image {D : Set (CylAxisSquareTorus P i)}
    (hD : CylAxisQuotientSqStarConnected P i D) {a : Square}
    (ha : a ∈ cylAxisSupportLift P i D) :
    π '' cylLiftedSupportComponent P i D a = D := by
  ext q
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb.1
  · intro hq
    obtain ⟨b, hb, hab⟩ := cylLiftFirst_path_lift P i (hD _ _ ha hq) a rfl
    exact ⟨b, ⟨show π b ∈ D by rwa [hb], hab⟩, hb⟩

private theorem cylLiftFirst_component_eq {D : Set (CylAxisSquareTorus P i)} {a b : Square}
    (hb : b ∈ cylLiftedSupportComponent P i D a) :
    cylLiftedSupportComponent P i D b = cylLiftedSupportComponent P i D a := by
  let : Std.Symm
      (fun x y => x ∈ cylAxisSupportLift P i D ∧ y ∈ cylAxisSupportLift P i D ∧ SqStarAdj x y) :=
    ⟨fun _ _ h => ⟨h.2.1, h.1, sqStarGraph.adj_symm h.2.2⟩⟩
  ext c
  exact ⟨fun hc => ⟨hc.1, hb.2.trans hc.2⟩,
    fun hc => ⟨hc.1, (symm hb.2).trans hc.2⟩⟩

/-- A deck translation carries a rooted lifted support component to the component
of the translated root, including when the component is infinite. -/
theorem cylLiftedSupportComponent_translate (D : Set (CylAxisSquareTorus P i))
    (a : Square) (t : Λ) :
    cylLiftedSupportComponent P i D (a + axisProjection i (P t)) =
      {b | b - axisProjection i (P t) ∈ cylLiftedSupportComponent P i D a} := by
  let d := axisProjection i (P t)
  have transport (s : Λ) {x y : Square} (h : x ∈ cylLiftedSupportComponent P i D y) :
      x + axisProjection i (P s) ∈
        cylLiftedSupportComponent P i D (y + axisProjection i (P s)) := by
    have mem (z : Square) (hz : z ∈ cylAxisSupportLift P i D) :
        z + axisProjection i (P s) ∈ cylAxisSupportLift P i D := by
      change π (z + axisProjection i (P s)) ∈ D
      rwa [cylLiftFirst_mk_add_period P i]
    exact ⟨mem x h.1, h.2.lift (fun z => z + axisProjection i (P s))
      (fun x y hxy => ⟨mem x hxy.1, mem y hxy.2.1, sqStarAdj_translate hxy.2.2 _⟩)⟩
  ext b
  change b ∈ cylLiftedSupportComponent P i D (a + d) ↔
    b - d ∈ cylLiftedSupportComponent P i D a
  exact ⟨fun hb => by simpa [d, sub_eq_add_neg] using transport (-t) hb,
    fun hb => by simpa [d] using transport t hb⟩

/-- Translating by a physical period carries the complete one-component face set
to the set associated with the translated transverse root. -/
theorem cylLiftFirstComponentFaces_translate (σ : Cube → Bool) (hσ : CylPeriodic P σ)
    (D : Set (CylAxisSquareTorus P i)) (a : Square) (t : Λ) (q : OrientedReferenceFace) :
    orientedFaceShift (P t) q ∈ cylLiftFirstComponentFaces P i σ D
        (a + axisProjection i (P t)) ↔
      q ∈ cylLiftFirstComponentFaces P i σ D a := by
  have htranslate : physicalInterfaceCubeTranslate (P t) σ = σ := by
    funext x
    change σ (x - P t) = σ x
    simpa using (hσ t (x - P t)).symm
  unfold cylLiftFirstComponentFaces liftFirstComponentFaces
  change orientedFaceShift (P t) q ∈ axisReferenceFootprint i σ
    (nbhd2 (cylLiftedSupportComponent P i D (a + axisProjection i (P t)))) ↔
      q ∈ axisReferenceFootprint i σ (nbhd2 (cylLiftedSupportComponent P i D a))
  rw [cylLiftedSupportComponent_translate, nbhd2_translate]
  have h := axisReferenceFootprint_translate i (P t) σ
    (nbhd2 (cylLiftedSupportComponent P i D a))
    {x | x - axisProjection i (P t) ∈ nbhd2 (cylLiftedSupportComponent P i D a)}
    (fun _ => Iff.rfl) (orientedFaceShift (P t) q)
  obtain ⟨⟨c, j⟩, o⟩ := q
  simpa [htranslate, orientedFaceShift, orientedFaceShift_neg_apply, axisProjection] using h

/-- The union over lifted components is invariant under every physical period. -/
theorem cylLiftFirstFaces_translate (σ : Cube → Bool) (hσ : CylPeriodic P σ)
    (D : Set (CylAxisSquareTorus P i)) (t : Λ) (q : OrientedReferenceFace) :
    orientedFaceShift (P t) q ∈ cylLiftFirstFaces P i σ D ↔
      q ∈ cylLiftFirstFaces P i σ D := by
  have shift (s : Λ) (f : OrientedReferenceFace) (hf : f ∈ cylLiftFirstFaces P i σ D) :
      orientedFaceShift (P s) f ∈ cylLiftFirstFaces P i σ D := by
    obtain ⟨a, ha, hf⟩ := Set.mem_iUnion₂.mp hf
    refine Set.mem_iUnion₂.mpr ⟨a + axisProjection i (P s), ?_,
      (cylLiftFirstComponentFaces_translate P i σ hσ D a s f).mpr hf⟩
    change π (a + axisProjection i (P s)) ∈ D
    rwa [cylLiftFirst_mk_add_period P i]
  refine ⟨fun h => ?_, shift t q⟩
  have h' := shift (-t) _ h
  obtain ⟨⟨c, j⟩, o⟩ := q
  simpa [orientedFaceShift] using h'

private theorem cylLiftFirst_face_shift_orbit (t : Λ) (q : OrientedReferenceFace) :
    cylOrientedFace P (orientedFaceShift (P t) q) = cylOrientedFace P q := by
  obtain ⟨⟨c, j⟩, o⟩ := q
  have h : (QuotientAddGroup.mk (c + P t) : Cube ⧸ P.range) = QuotientAddGroup.mk c := by
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    exact ⟨t, by abel⟩
  simp [cylOrientedFace, orientedFaceShift, h]

/-- The quotient image is independent of the lifted support component chosen. -/
theorem cylLiftFirstComponentFaces_image_eq (σ : Cube → Bool) (hσ : CylPeriodic P σ)
    {D : Set (CylAxisSquareTorus P i)} (hD : CylAxisQuotientSqStarConnected P i D)
    {a b : Square} (ha : a ∈ cylAxisSupportLift P i D) (hb : b ∈ cylAxisSupportLift P i D) :
    cylOrientedFace P '' cylLiftFirstComponentFaces P i σ D a =
      cylOrientedFace P '' cylLiftFirstComponentFaces P i σ D b := by
  have subset (x y : Square) (hx : x ∈ cylAxisSupportLift P i D)
      (hy : y ∈ cylAxisSupportLift P i D) :
      cylOrientedFace P '' cylLiftFirstComponentFaces P i σ D x ⊆
        cylOrientedFace P '' cylLiftFirstComponentFaces P i σ D y := by
    have hm : π x ∈ π '' cylLiftedSupportComponent P i D y := by
      rwa [cylLiftedSupportComponent_image P i hD hy]
    obtain ⟨z, hz, he⟩ := hm
    obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    change axisProjection i (P t) = z - x at ht
    have he' : x + axisProjection i (P t) = z := by rw [ht]; abel
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨orientedFaceShift (P t) q, ?_, cylLiftFirst_face_shift_orbit P t q⟩
    have h := (cylLiftFirstComponentFaces_translate P i σ hσ D x t q).mpr hq
    change orientedFaceShift (P t) q ∈ axisReferenceFootprint i σ
      (nbhd2 (cylLiftedSupportComponent P i D y))
    change orientedFaceShift (P t) q ∈ axisReferenceFootprint i σ
      (nbhd2 (cylLiftedSupportComponent P i D (x + axisProjection i (P t)))) at h
    simpa only [he', cylLiftFirst_component_eq P i hz] using h
  exact subset_antisymm (subset a b ha hb) (subset b a hb ha)

/-- The quotient of the saturated union is already the quotient of any one
component footprint, as prescribed formula (1). -/
theorem cylLiftFirstFaces_image_eq (σ : Cube → Bool) (hσ : CylPeriodic P σ)
    {D : Set (CylAxisSquareTorus P i)} (hD : CylAxisQuotientSqStarConnected P i D)
    {a : Square} (ha : a ∈ cylAxisSupportLift P i D) :
    cylOrientedFace P '' cylLiftFirstFaces P i σ D =
      cylOrientedFace P '' cylLiftFirstComponentFaces P i σ D a := by
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨b, hb, hr⟩ := Set.mem_iUnion₂.mp hr
    rw [cylLiftFirstComponentFaces_image_eq P i σ hσ hD ha hb]
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, Set.mem_iUnion₂.mpr ⟨a, ha, hr⟩, rfl⟩

end TiltedIsing.Impl.Interface
