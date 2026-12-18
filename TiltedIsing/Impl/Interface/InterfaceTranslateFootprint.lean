-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateHistory
public import TiltedIsing.Impl.Interface.BaseComponents

/-! # Covariance of the history footprints and overlap graphs under cube translations

Definition 3.14 [`def:history-footprint`] (assigned footprints, overlap graph,
components) and §3.3.3 [`sec:interface-components`] (base components).  For a two-step history `h` over `φ` and its translate
`h'` over `φ'` (`φ'.1 = τ_u φ.1`, `Interface/InterfaceTranslateHistory.lean`) the assigned footprints
of the translated defects are the translated footprints (translation `orientedFaceShift u` of oriented
reference faces), the defect bijection is a graph isomorphism of the overlap graphs, and the footprint
of the translated component is the translated footprint (`historyFootprint_translate`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical

noncomputable section

/-! ## Faces and neighborhoods -/

theorem sqStarDist_translate (a b s : Square) : sqStarDist (a + s) (b + s) = sqStarDist a b := by
  rw [sqStarDist_eq_supDist, sqStarDist_eq_supDist]
  simp [Prod.fst_add, Prod.snd_add]

theorem sqStarDistToSet_translate (a x : Square) (D : Set Square) :
    sqStarDistToSet x {y | y - a ∈ D} = sqStarDistToSet (x - a) D := by
  unfold sqStarDistToSet
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - a, hy, ?_⟩
    have := sqStarDist_translate (x - a) (y - a) a
    rw [sub_add_cancel, sub_add_cancel] at this
    exact congrArg (fun k : ℕ => (k : WithTop ℕ)) this.symm
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y + a, by simpa using hy, ?_⟩
    have := sqStarDist_translate (x - a) y a
    rw [sub_add_cancel] at this
    exact congrArg (fun k : ℕ => (k : WithTop ℕ)) this

theorem nbhd2_translate (a : Square) (D : Set Square) :
    nbhd2 {y | y - a ∈ D} = {x | x - a ∈ nbhd2 D} := by
  ext x
  simp only [nbhd2, Set.mem_ofPred_eq, sqStarDistToSet_translate]

/-- Translation of oriented reference faces by a cube vector. -/
def orientedFaceShift (u : Cube) : OrientedReferenceFace ≃ OrientedReferenceFace where
  toFun q := ((q.1.1 + u, q.1.2), q.2)
  invFun q := ((q.1.1 - u, q.1.2), q.2)
  left_inv q := by obtain ⟨⟨c, j⟩, o⟩ := q; simp
  right_inv q := by obtain ⟨⟨c, j⟩, o⟩ := q; simp

theorem orientedFaceShift_neg_apply (u : Cube) (q : OrientedReferenceFace) :
    orientedFaceShift (-u) q = ((q.1.1 - u, q.1.2), q.2) := by
  obtain ⟨⟨c, j⟩, o⟩ := q
  simp [orientedFaceShift, sub_eq_add_neg]

theorem mem_orientedReferenceFaces_interfaceTranslate (u : Cube) (σ : Cube → Bool)
    (q : OrientedReferenceFace) :
    q ∈ orientedReferenceFaces (physicalInterfaceCubeTranslate u σ) ↔
      orientedFaceShift (-u) q ∈ orientedReferenceFaces σ := by
  obtain ⟨⟨c, j⟩, o⟩ := q
  have e : c + TiltedIsing.unitVec j - u = c - u + TiltedIsing.unitVec j := by abel
  simp only [orientedReferenceFaces, IsReferencePlaquette, physicalInterfaceCubeTranslate,
    Set.mem_ofPred_eq, orientedFaceShift_neg_apply, e]

theorem axisReferenceFootprint_translate (i : Fin 3) (u : Cube) (σ : Cube → Bool)
    (N N' : Set Square) (hN : ∀ x, x ∈ N' ↔ x - axisPlanePoint i u ∈ N) (q : OrientedReferenceFace) :
    q ∈ axisReferenceFootprint i (physicalInterfaceCubeTranslate u σ) N' ↔
      orientedFaceShift (-u) q ∈ axisReferenceFootprint i σ N := by
  obtain ⟨⟨c, j⟩, o⟩ := q
  have e2 : c - u + TiltedIsing.unitVec j = c + TiltedIsing.unitVec j - u := by abel
  unfold axisReferenceFootprint
  simp only [Set.mem_ofPred_eq, mem_orientedReferenceFaces_interfaceTranslate, hN,
    orientedFaceShift_neg_apply, e2, interfaceAxisPlanePoint_sub]

theorem axisReferenceFootprint_translate' (i : Fin 3) (u : Cube) (σ σ' : Cube → Bool)
    (hσ : σ' = physicalInterfaceCubeTranslate u σ)
    (N N' : Set Square) (hN : ∀ x, x ∈ N' ↔ x - axisPlanePoint i u ∈ N) (q : OrientedReferenceFace) :
    q ∈ axisReferenceFootprint i σ' N' ↔
      orientedFaceShift (-u) q ∈ axisReferenceFootprint i σ N := by
  subst hσ
  exact axisReferenceFootprint_translate i u σ N N' hN q

theorem mem_supp_iso_iff {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    (C : G.ConnectedComponent) (v : V) :
    e v ∈ (e.connectedComponentEquiv C).supp ↔ v ∈ C.supp :=
  SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp

theorem nbhd2_axisSupportLift_translate (i : Fin 3) (u : Cube) {n Θ₁ Θ₂ : ℕ+}
    (s : Set (AxisSquareTorus n Θ₁ Θ₂ i)) (x : Square) :
    x ∈ nbhd2 (axisSupportLift i (interfaceAxisSupportTranslate i u s)) ↔
      x - axisPlanePoint i u ∈ nbhd2 (axisSupportLift i s) := by
  have : axisSupportLift i (interfaceAxisSupportTranslate i u s) =
      {y | y - axisPlanePoint i u ∈ axisSupportLift i s} := by
    ext y
    exact mem_axisSupportLift_interfaceTranslate i u s y
  rw [this, nbhd2_translate]
  rfl

theorem nonempty_inter_iff_of_shift (S : OrientedReferenceFace ≃ OrientedReferenceFace)
    {A B A' B' : Set OrientedReferenceFace} (hA : ∀ q, q ∈ A' ↔ S q ∈ A)
    (hB : ∀ q, q ∈ B' ↔ S q ∈ B) : (A' ∩ B').Nonempty ↔ (A ∩ B).Nonempty := by
  constructor
  · rintro ⟨q, h1, h2⟩
    exact ⟨S q, (hA q).1 h1, (hB q).1 h2⟩
  · rintro ⟨q, h1, h2⟩
    refine ⟨S.symm q, (hA _).2 ?_, (hB _).2 ?_⟩
    · simpa using h1
    · simpa using h2

section History

variable {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}

/-- The translate of an outer defect of `h`, as an outer defect of the translated history. -/
def interfaceOuterTr (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) :
    HistoryOuterDefect h → HistoryOuterDefect (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h) :=
  fun a => ⟨interfaceTranslateAxisDefect u hφ a.1, Finset.mem_image_of_mem _ a.2⟩

/-- The translate of an inner defect of `h`, as an inner defect of the translated history. -/
def interfaceInnerTr (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) :
    HistoryInnerDefect h → HistoryInnerDefect (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h) :=
  fun g => ⟨interfaceTranslateAxisDefect u rfl g.1, Finset.mem_image_of_mem _ g.2⟩

theorem interfaceOuterTr_bijective (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) :
    Function.Bijective (interfaceOuterTr (hφ0' := hφ0') u hφ h) := by
  refine ⟨fun a b hab => Subtype.ext (interfaceTranslateAxisDefect_injective u hφ
    (congrArg Subtype.val hab)), ?_⟩
  rintro ⟨d', hd'⟩
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  exact ⟨⟨d, hd⟩, rfl⟩

theorem interfaceInnerTr_bijective (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ0) :
    Function.Bijective (interfaceInnerTr (hφ0' := hφ0') u hφ h) := by
  refine ⟨fun a b hab => Subtype.ext (interfaceTranslateAxisDefect_injective u rfl
    (congrArg Subtype.val hab)), ?_⟩
  rintro ⟨d', hd'⟩
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  exact ⟨⟨d, hd⟩, rfl⟩

variable (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
  (h : twoStepHistory n Θ₁ Θ₂ φ hφ0)

theorem historyOuterFootprint_translate (a : HistoryOuterDefect h) (q : OrientedReferenceFace) :
    q ∈ historyOuterFootprint (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h)
        (interfaceOuterTr u hφ h a) ↔
      orientedFaceShift (-u) q ∈ historyOuterFootprint h a := by
  unfold historyOuterFootprint
  exact axisReferenceFootprint_translate' 0 u φ.1 φ'.1 hφ _ _
    (nbhd2_axisSupportLift_translate 0 u a.1.support) q

theorem historyInnerFootprint_translate (g : HistoryInnerDefect h) (q : OrientedReferenceFace) :
    q ∈ historyInnerFootprint (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h)
        (interfaceInnerTr u hφ h g) ↔
      orientedFaceShift (-u) q ∈ historyInnerFootprint h g := by
  unfold historyInnerFootprint
  exact axisReferenceFootprint_translate 1 u h.intermediate _ _
    (nbhd2_axisSupportLift_translate 1 u g.1.support) q

theorem axisDefectAddedFaces_translate {i : Fin 3} {ψ ψ' : Cube → Bool}
    (hψ : ψ' = physicalInterfaceCubeTranslate u ψ) (d : AxisTorusDefect n Θ₁ Θ₂ i ψ)
    (q : OrientedReferenceFace) :
    q ∈ axisDefectAddedFaces (interfaceTranslateAxisDefect u hψ d) ↔
      orientedFaceShift (-u) q ∈ axisDefectAddedFaces d := by
  unfold axisDefectAddedFaces
  simp only [Set.mem_diff, interfaceTranslateAxisDefect_configuration, hψ,
    mem_orientedReferenceFaces_interfaceTranslate]

theorem historyFaceCarrier_translate (q r : OrientedReferenceFace) :
    r ∈ historyFaceCarrier (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h) q ↔
      orientedFaceShift (-u) r ∈ historyFaceCarrier h (orientedFaceShift (-u) q) := by
  unfold historyFaceCarrier
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
  refine or_congr ?_ ?_
  · rw [hφ]
    simp only [interfaceTranslateTwoStep_intermediate, mem_orientedReferenceFaces_interfaceTranslate]
    exact and_congr (orientedFaceShift (-u)).injective.eq_iff.symm Iff.rfl
  · refine Iff.trans (interfaceOuterTr_bijective (hφ0' := hφ0') u hφ h).surjective.exists ?_
    refine exists_congr fun a => and_congr ?_ ?_
    · exact axisDefectAddedFaces_translate u hφ a.1 q
    · exact historyOuterFootprint_translate u hφ h a r

theorem historyCarriedFootprint_translate (g : HistoryInnerDefect h) (r : OrientedReferenceFace) :
    r ∈ historyCarriedFootprint (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h)
        (interfaceInnerTr u hφ h g) ↔
      orientedFaceShift (-u) r ∈ historyCarriedFootprint h g := by
  unfold historyCarriedFootprint
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨q, hq, hr⟩
    exact ⟨orientedFaceShift (-u) q, (historyInnerFootprint_translate u hφ h g q).1 hq,
      (historyFaceCarrier_translate u hφ h q r).1 hr⟩
  · rintro ⟨q0, hq0, hr⟩
    refine ⟨(orientedFaceShift (-u)).symm q0, ?_, ?_⟩
    · rw [historyInnerFootprint_translate u hφ h g]
      simpa using hq0
    · rw [historyFaceCarrier_translate u hφ h]
      simpa using hr

/-- The defect bijection between a history and its translate. -/
def historyDefectTr : HistoryDefect h ≃
    HistoryDefect (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h) :=
  Equiv.ofBijective (Sum.map (interfaceOuterTr u hφ h) (interfaceInnerTr u hφ h))
    ⟨(interfaceOuterTr_bijective u hφ h).1.sumMap (interfaceInnerTr_bijective u hφ h).1,
      (interfaceOuterTr_bijective u hφ h).2.sumMap (interfaceInnerTr_bijective u hφ h).2⟩

theorem historyAssignedFootprint_translate (d : HistoryDefect h) (q : OrientedReferenceFace) :
    q ∈ historyAssignedFootprint (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h)
        (historyDefectTr (hφ0' := hφ0') u hφ h d) ↔
      orientedFaceShift (-u) q ∈ historyAssignedFootprint h d := by
  cases d with
  | inl a => exact historyOuterFootprint_translate u hφ h a q
  | inr g => exact historyCarriedFootprint_translate u hφ h g q

/-- The defect bijection is an isomorphism of the overlap graphs. -/
def historyOverlapIso : historyOverlapGraph h ≃g
    historyOverlapGraph (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h) :=
  ⟨historyDefectTr u hφ h, fun {a b} => by
    refine and_congr (historyDefectTr u hφ h).injective.ne_iff ?_
    exact nonempty_inter_iff_of_shift (orientedFaceShift (-u))
      (historyAssignedFootprint_translate u hφ h a) (historyAssignedFootprint_translate u hφ h b)⟩

theorem historyFootprint_translate (C : (historyOverlapGraph h).ConnectedComponent)
    (q : OrientedReferenceFace) :
    q ∈ historyFootprint (interfaceTranslateTwoStep (hφ0' := hφ0') u hφ h)
        ((historyOverlapIso (hφ0' := hφ0') u hφ h).connectedComponentEquiv C) ↔
      orientedFaceShift (-u) q ∈ historyFootprint h C := by
  unfold historyFootprint
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨d', hd', hq⟩
    obtain ⟨d, rfl⟩ := (historyDefectTr (hφ0' := hφ0') u hφ h).surjective d'
    exact ⟨d, (mem_supp_iso_iff (historyOverlapIso (hφ0' := hφ0') u hφ h) C d).1 hd',
      (historyAssignedFootprint_translate u hφ h d q).1 hq⟩
  · rintro ⟨d, hd, hq⟩
    exact ⟨historyDefectTr u hφ h d,
      (mem_supp_iso_iff (historyOverlapIso (hφ0' := hφ0') u hφ h) C d).2 hd,
      (historyAssignedFootprint_translate u hφ h d q).2 hq⟩

end History

/-! ## Statement

Source: Definition 3.14 [`def:history-footprint`].
Lean: `historyOverlapIso u hφ h : historyOverlapGraph h ≃g historyOverlapGraph (interfaceTranslateTwoStep u hφ h)`
(the defect bijection `historyDefectTr`), and `historyFootprint_translate`: for every component `C` and
every oriented face `q`, `q` lies in the footprint of the translated component iff
`orientedFaceShift (-u) q` lies in the footprint of `C`, i.e. the footprint is translated by `u`.
Premises: `hφ : φ'.1 = tau_u φ.1` only; `u` arbitrary; no constants. -/

end

end TiltedIsing.Impl.Interface

end
