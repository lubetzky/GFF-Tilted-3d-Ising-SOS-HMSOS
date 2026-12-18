-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstIncidence
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCoverSlots

/-! # Exact row indices of the lift-first auxiliary footprint

See the proof of Lemma 3.20 [`lem:sos-stack-cover`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]. A row index includes its
normal and uses an edge whose two endpoints occur in one lifted collar.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (i : Fin 3)

local notation "π" => (QuotientAddGroup.mk : Square → CylAxisSquareTorus P i)

/-- The quotient transverse slot and physical normal of a face orbit. -/
def cylLiftFirstFaceIndex (q : CylOrientedFace P) : CylAxisSquareTorus P i × Fin 3 :=
  (QuotientAddGroup.map P.range (CylAxisPeriods P i) (axisProjection i)
    (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩) q.1.1, q.1.2)

/-- Exact dot and wall slots selected by one lifted support component. -/
def cylLiftFirstFaceIndices (D : Set (CylAxisSquareTorus P i)) (a : Square) :
    Set (CylAxisSquareTorus P i × Fin 3) :=
  {e | ∃ x ∈ nbhd2 (cylLiftedSupportComponent P i D a),
    x + axisProjection i (TiltedIsing.unitVec e.2) ∈ nbhd2 (cylLiftedSupportComponent P i D a) ∧
      π x = e.1}

/-- The selected slots on one collar account for at most 75 dot or wall pieces per support site. -/
theorem cylLiftFirstFaceIndices_ncard_le (D : Finset (CylAxisSquareTorus P i)) (a : Square) :
    (cylLiftFirstFaceIndices P i (D : Set _) a).ncard ≤ 75 * D.card := by
  let B := (cylCoverSlots P i D) ×ˢ (Finset.univ : Finset (Fin 3))
  have hsub : cylLiftFirstFaceIndices P i (D : Set _) a ⊆ (B : Set _) := by
    rintro e ⟨x, hx, _, he⟩
    apply Finset.mem_product.mpr
    refine ⟨he ▸ (mk_mem_cylCoverSlots_iff P i D x).mpr ?_, Finset.mem_univ _⟩
    exact nbhd2_mono_of_subset (D := cylLiftedSupportComponent P i (D : Set _) a)
      (E := cylAxisSupportLift P i (D : Set _)) (fun _ hy => hy.1) hx
  have hcard : B.card ≤ 75 * D.card := by
    dsimp [B]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have h := cylCoverSlots_card_le P i D
    omega
  exact (Set.ncard_le_ncard hsub (Finset.finite_toSet B)).trans (by simpa using hcard)

/-- A selected index retains every reference face orbit in its dot or full
wall. The witness for selection uses one lift of the transverse edge. -/
theorem cylLiftFirstComponentFaces_image_eq_faceIndices (σ : Cube → Bool) (hσ : CylPeriodic P σ)
    (D : Set (CylAxisSquareTorus P i)) (a : Square) :
    cylOrientedFace P '' cylLiftFirstComponentFaces P i σ D a =
      {q ∈ cylOrientedFace P '' orientedReferenceFaces σ |
        cylLiftFirstFaceIndex P i q ∈ cylLiftFirstFaceIndices P i D a} := by
  ext q
  constructor
  · rintro ⟨⟨⟨c, j⟩, b⟩, hf, rfl⟩
    refine ⟨⟨((c, j), b), hf.1, rfl⟩, axisPlanePoint i c, hf.2.1, ?_, rfl⟩
    change axisPlanePoint i c + axisPlanePoint i (TiltedIsing.unitVec j) ∈ _
    rw [← interfaceAxisPlanePoint_add]
    exact hf.2.2
  · rintro ⟨⟨⟨⟨c, j⟩, b⟩, hf, rfl⟩, ⟨x, hx, hxj, he⟩⟩
    change π x = π (axisPlanePoint i c) at he
    obtain ⟨t, ht⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    change axisProjection i (P t) = x - axisPlanePoint i c at ht
    have hcx : axisPlanePoint i (c + P t) = x := by
      change axisProjection i (c + P t) = x
      rw [map_add, ht]
      change axisPlanePoint i c + (x - axisPlanePoint i c) = x
      abel
    have hstep : c + P t + TiltedIsing.unitVec j = c + TiltedIsing.unitVec j + P t := by abel
    refine ⟨((c + P t, j), b), ⟨?_, ?_, ?_⟩, ?_⟩
    · change (σ (c + P t) ≠ σ (c + P t + TiltedIsing.unitVec j) ∧ σ (c + P t) = b)
      rw [hstep, hσ, hσ]
      exact hf
    · rwa [hcx]
    · change axisPlanePoint i (c + P t + TiltedIsing.unitVec j) ∈ _
      rwa [interfaceAxisPlanePoint_add, hcx]
    · have hq : (QuotientAddGroup.mk (c + P t) : Cube ⧸ P.range) = QuotientAddGroup.mk c :=
        QuotientAddGroup.eq_iff_sub_mem.mpr ⟨t, by abel⟩
      simp only [cylOrientedFace, hq]

/-- The full footprint of a connected defect has the row readout of any one
lifted component, including winding components. -/
theorem cylLiftFirstFaces_image_eq_faceIndices (σ : Cube → Bool) (hσ : CylPeriodic P σ)
    {D : Set (CylAxisSquareTorus P i)} (hD : CylAxisQuotientSqStarConnected P i D)
    {a : Square} (ha : a ∈ cylAxisSupportLift P i D) :
    cylOrientedFace P '' cylLiftFirstFaces P i σ D =
      {q ∈ cylOrientedFace P '' orientedReferenceFaces σ |
        cylLiftFirstFaceIndex P i q ∈ cylLiftFirstFaceIndices P i D a} :=
  (cylLiftFirstFaces_image_eq P i σ hσ hD ha).trans
    (cylLiftFirstComponentFaces_image_eq_faceIndices P i σ hσ D a)

end TiltedIsing.Impl.Interface
