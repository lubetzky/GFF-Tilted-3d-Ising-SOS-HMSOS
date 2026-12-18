-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstFootprint
import TiltedIsing.Impl.Interface.SupportConnectivity

/-! # Spatial translation of the lift-first auxiliary footprint -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
noncomputable section

private theorem shifted_component (E : Set Square) (d a : Square) :
    liftFirstSupportComponent {x | x - d ∈ E} (a + d) =
      {x | x - d ∈ liftFirstSupportComponent E a} := by
  ext x
  change (_ ∧ _) ↔ (_ ∧ _)
  change (x - d ∈ E ∧ Relation.ReflTransGen
      (fun p q => p - d ∈ E ∧ q - d ∈ E ∧ SqStarAdj p q) (a + d) x) ↔
    (x - d ∈ E ∧ Relation.ReflTransGen
      (fun p q => p ∈ E ∧ q ∈ E ∧ SqStarAdj p q) a (x - d))
  apply and_congr_right
  intro _
  constructor
  · intro h
    have h' := h.lift (fun p => p - d) (p := fun p q => p ∈ E ∧ q ∈ E ∧ SqStarAdj p q)
      (fun p q hp => ⟨hp.1, hp.2.1,
        by simpa only [sub_eq_add_neg] using sqStarAdj_translate hp.2.2 (-d)⟩)
    simpa only [Function.onFun, add_sub_cancel_right] using h'
  · intro h
    have h' := h.lift (fun p => p + d)
      (p := fun p q => p - d ∈ E ∧ q - d ∈ E ∧ SqStarAdj p q)
      (fun p q hp => ⟨by simpa only [add_sub_cancel_right] using hp.1,
        by simpa only [add_sub_cancel_right] using hp.2.1, sqStarAdj_translate hp.2.2 d⟩)
    simpa only [Function.onFun, sub_add_cancel] using h'

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]).
-- Translating the lifted support and the reference together translates
-- each complete one-component collar and therefore their union.
theorem liftFirstFaces_spatialTranslate (i : Fin 3) (σ : Cube → Bool) (u : Cube)
    (E : Set Square) (q : OrientedReferenceFace) :
    orientedFaceShift u q ∈ liftFirstFaces i (physicalInterfaceCubeTranslate u σ)
      {x | x - axisPlanePoint i u ∈ E} ↔ q ∈ liftFirstFaces i σ E := by
  let d := axisPlanePoint i u
  have hc (a : Square) : orientedFaceShift u q ∈
      liftFirstComponentFaces i (physicalInterfaceCubeTranslate u σ) {x | x - d ∈ E} (a + d) ↔
        q ∈ liftFirstComponentFaces i σ E a := by
    unfold liftFirstComponentFaces
    rw [shifted_component, nbhd2_translate]
    have h := axisReferenceFootprint_translate i u σ
      (nbhd2 (liftFirstSupportComponent E a))
      {x | x - d ∈ nbhd2 (liftFirstSupportComponent E a)} (fun _ => Iff.rfl)
      (orientedFaceShift u q)
    obtain ⟨⟨c, j⟩, b⟩ := q
    simpa [orientedFaceShift_neg_apply, orientedFaceShift] using h
  simp only [liftFirstFaces, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, hq⟩
    refine ⟨a - d, ha, (hc (a - d)).mp ?_⟩
    simpa only [sub_add_cancel] using hq
  · rintro ⟨a, ha, hq⟩
    refine ⟨a + d, ?_, (hc a).mpr hq⟩
    change a + d - d ∈ E
    simpa only [add_sub_cancel_right] using ha

/-- The all-component selection is covariant under arbitrary cube
translations at fixed period map, including on infinite lifted components. -/
theorem cylLiftFirstFaces_spatialTranslate {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube)
    (i : Fin 3) (σ : Cube → Bool) (u : Cube)
    (D : Set (CylAxisSquareTorus P i)) (q : OrientedReferenceFace) :
    orientedFaceShift u q ∈ cylLiftFirstFaces P i (physicalInterfaceCubeTranslate u σ)
      {x | x - QuotientAddGroup.mk (axisPlanePoint i u) ∈ D} ↔
        q ∈ cylLiftFirstFaces P i σ D := by
  have hD : cylAxisSupportLift P i {x | x - QuotientAddGroup.mk (axisPlanePoint i u) ∈ D} =
      {x | x - axisPlanePoint i u ∈ cylAxisSupportLift P i D} := by
    ext x
    simp only [cylAxisSupportLift, Set.mem_preimage, Set.mem_ofPred_eq, QuotientAddGroup.mk_sub]
  unfold cylLiftFirstFaces
  rw [hD]
  exact liftFirstFaces_spatialTranslate i σ u (cylAxisSupportLift P i D) q

end
end TiltedIsing.Impl.Interface
