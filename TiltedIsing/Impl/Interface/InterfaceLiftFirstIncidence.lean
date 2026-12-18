-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstFootprint
public import TiltedIsing.Impl.Tetris.QuotientCarrier
import TiltedIsing.Impl.Interface.FirstFiberIncidence
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCoverSlots

/-! # Dot and directional edge incidences of the footprint

The endpoints of a required edge are tested in the same lifted collar.
The direction label retains loops and parallel edges (the proof of Lemma 2.15 [`lem:quotient-one-step`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)

local notation "π" => (QuotientAddGroup.mk : Square → CylAxisSquareTorus P i)

/-- The image of one collar is the entire quotient two-step neighborhood,
also when the component winds. -/
theorem cylLiftFirstCollar_image {D : Set (CylAxisSquareTorus P i)}
    (hD : CylAxisQuotientSqStarConnected P i D) {a : Square}
    (ha : a ∈ cylAxisSupportLift P i D) :
    π '' nbhd2 (cylLiftedSupportComponent P i D a) =
      π '' nbhd2 (cylAxisSupportLift P i D) := by
  apply subset_antisymm
  · exact Set.image_mono (nbhd2_mono_of_subset fun _ hb => hb.1)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_nbhd2_exists hx
    have hm : π y ∈ π '' cylLiftedSupportComponent P i D a := by
      rwa [cylLiftedSupportComponent_image P i hD ha]
    obtain ⟨z, hz, he⟩ := hm
    refine ⟨x - y + z, mem_nbhd2_of_sqStarDist_le hz ?_, ?_⟩
    · have hp := sqStarDist_translate x y (z - y)
      convert hp.le.trans hxy using 2 <;> abel
    · change QuotientAddGroup.mk' _ (x - y + z) = _
      rw [map_add, map_sub]
      change π x - π y + π z = π x
      rw [he, sub_add_cancel]

/-- The lifted dot set agrees with that of the reference footprint. Both endpoints of a
normal-`i` plaquette have the same transverse column. -/
theorem cylLiftFirst_dot_mem_iff (σ : Cube → Bool)
    (D : Set (CylAxisSquareTorus P i)) (c : Cube) (o : Bool) :
    ((c, i), o) ∈ cylLiftFirstFaces P i σ D ↔
      ((c, i), o) ∈ axisReferenceFootprint i σ (nbhd2 (cylAxisSupportLift P i D)) := by
  have he : axisPlanePoint i (c + TiltedIsing.unitVec i) = axisPlanePoint i c := by
    change axisProjection i (c + TiltedIsing.unitVec i) = axisProjection i c
    rw [map_add, show axisProjection i (TiltedIsing.unitVec i) = 0 by fin_cases i <;> rfl, add_zero]
  constructor
  · intro h
    obtain ⟨a, _, hf⟩ := Set.mem_iUnion₂.mp h
    have hm := nbhd2_mono_of_subset (D := cylLiftedSupportComponent P i D a)
      (E := cylAxisSupportLift P i D) (fun _ hx => hx.1)
    exact ⟨hf.1, hm hf.2.1, hm hf.2.2⟩
  · rintro ⟨hf, hx, _⟩
    obtain ⟨a, ha, hd⟩ := mem_nbhd2_exists hx
    have hm : axisPlanePoint i c ∈ nbhd2 (cylLiftedSupportComponent P i D a) :=
      mem_nbhd2_of_sqStarDist_le ⟨ha, .refl⟩ hd
    exact Set.mem_iUnion₂.mpr ⟨a, ha, hf, hm, he.symm ▸ hm⟩

/-- The selected geometric edge orbits retain the positive direction label.
An edge is selected only when one lifted collar contains both endpoints. -/
def cylLiftFirstEdges (D : Set (CylAxisSquareTorus P i)) (a : Square) :
    Set (CylAxisSquareTorus P i × Fin 2) :=
  {e | ∃ x ∈ nbhd2 (cylLiftedSupportComponent P i D a),
    x + quotientDirectionVector e.2 ∈ nbhd2 (cylLiftedSupportComponent P i D a) ∧ π x = e.1}

/-- Every directional edge with an endpoint at most one star step from the
support is selected. The chosen lift follows the indicated direction even when
its two endpoint classes coincide. -/
theorem cylLiftFirstEdges_mem_of_incident {D : Set (CylAxisSquareTorus P i)}
    (hD : CylAxisQuotientSqStarConnected P i D) {a : Square}
    (ha : a ∈ cylAxisSupportLift P i D) (e : CylAxisSquareTorus P i × Fin 2)
    (h : ∃ y s : Square, π y ∈ D ∧ sqStarDist s y ≤ 1 ∧
      (π s = e.1 ∨ π s = e.1 + π (quotientDirectionVector e.2))) :
    e ∈ cylLiftFirstEdges P i D a := by
  obtain ⟨y, s, hy, hsy, hside⟩ := h
  have hm : π y ∈ π '' cylLiftedSupportComponent P i D a := by
    rwa [cylLiftedSupportComponent_image P i hD ha]
  obtain ⟨z, hz, hzy⟩ := hm
  let x := s - y + z
  have hx : π x = π s := by
    change QuotientAddGroup.mk' _ (s - y + z) = _
    rw [map_add, map_sub]
    change π s - π y + π z = π s
    rw [hzy, sub_add_cancel]
  have hd : sqStarDist x z ≤ 1 := by
    have hp := sqStarDist_translate s y (z - y)
    change sqStarDist (s - y + z) z ≤ 1
    convert hp.le.trans hsy using 2 <;> abel
  have hx₀ : x ∈ nbhd2 (cylLiftedSupportComponent P i D a) :=
    mem_nbhd2_of_sqStarDist_le hz (hd.trans (by decide))
  have hnear (j : Fin 2) :
      sqStarDist (x + quotientDirectionVector j) z ≤ 2 ∧
      sqStarDist (x - quotientDirectionVector j) z ≤ 2 := by
    rw [sqStarDist_eq_supDist] at hd
    have h₁ := (le_max_left _ _).trans hd
    have h₂ := (le_max_right _ _).trans hd
    constructor <;> rw [sqStarDist_eq_supDist, max_le_iff] <;>
      fin_cases j <;> simp [quotientDirectionVector, Prod.add_def, Prod.sub_def] <;> omega
  rcases hside with hl | hr
  · exact ⟨x, hx₀, mem_nbhd2_of_sqStarDist_le hz (hnear e.2).1, hx.trans hl⟩
  · refine ⟨x - quotientDirectionVector e.2, mem_nbhd2_of_sqStarDist_le hz (hnear e.2).2,
      by simpa only [sub_add_cancel] using hx₀, ?_⟩
    change QuotientAddGroup.mk' _ (x - quotientDirectionVector e.2) = _
    rw [map_sub]
    change π x - π (quotientDirectionVector e.2) = e.1
    rw [hx, hr, add_sub_cancel_right]

/-- At most 25 column orbits occur in the collar of one lifted component. -/
theorem cylLiftFirstCollar_ncard_le (D : Finset (CylAxisSquareTorus P i)) (a : Square) :
    (π '' nbhd2 (cylLiftedSupportComponent P i (D : Set _) a)).ncard ≤ 25 * D.card := by
  have hs : π '' nbhd2 (cylLiftedSupportComponent P i (D : Set _) a) ⊆
      (cylCoverSlots P i D : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (mk_mem_cylCoverSlots_iff P i D x).mpr
      (nbhd2_mono_of_subset
        (D := cylLiftedSupportComponent P i (D : Set _) a)
        (E := cylAxisSupportLift P i (D : Set _)) (fun _ hy => hy.1) hx)
  exact (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans
    (by simpa using cylCoverSlots_card_le P i D)

/-- Each of the two positive edge directions contributes at most one orbit
per initial vertex, giving the bound of 50 per support column. -/
theorem cylLiftFirstEdges_ncard_le (D : Finset (CylAxisSquareTorus P i)) (a : Square) :
    (cylLiftFirstEdges P i (D : Set _) a).ncard ≤ 50 * D.card := by
  classical
  let B := (cylCoverSlots P i D) ×ˢ (Finset.univ : Finset (Fin 2))
  have hs : cylLiftFirstEdges P i (D : Set _) a ⊆ (B : Set _) := by
    rintro e ⟨x, hx, _, he⟩
    apply Finset.mem_product.mpr
    refine ⟨he ▸ (mk_mem_cylCoverSlots_iff P i D x).mpr ?_, Finset.mem_univ _⟩
    exact nbhd2_mono_of_subset
      (D := cylLiftedSupportComponent P i (D : Set _) a)
      (E := cylAxisSupportLift P i (D : Set _)) (fun _ hy => hy.1) hx
  have hcard : B.card ≤ 50 * D.card := by
    dsimp [B]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h := cylCoverSlots_card_le P i D
    omega
  exact (Set.ncard_le_ncard hs (Finset.finite_toSet B)).trans (by simpa using hcard)

end TiltedIsing.Impl.Interface
