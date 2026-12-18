-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityPlanarHistory
public import TiltedIsing.Impl.Sos.SmallLocalityNeighborhoods

/-! # Face carriers on the embedded sheet

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. These are the literal unchanged-face/creating-defect
carrier formula and its union over inner faces. All occupied-side labels
and both endpoints of every footprint face are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- The source face-carrier formula for an unordered family, written in
physical coordinates. `D a` is the actual changed-fiber support (Definition 3.14 [`def:history-footprint`]).
The same formula applies to planar supports and to the lifts of torus supports. -/
def sosLocalityFaceCarrier {α : Type*} (F : Finset α) (φ H : Cube → Bool)
    (state : α → Cube → Bool) (D : α → Set Square)
    (q : OrientedReferenceFace) : Set OrientedReferenceFace :=
  {r | r = q ∧ q ∈ orientedReferenceFaces H ∩ orientedReferenceFaces φ} ∪
    {r | ∃ a ∈ F, q ∈ orientedReferenceFaces (state a) \ orientedReferenceFaces φ ∧
      r ∈ axisReferenceFootprint 0 φ (nbhd2 (D a))}

/-- The whole dot-and-wall reference footprint agrees on an embedded
neighborhood, retaining both endpoints rather than only normal dots. -/
theorem sosSmallLocality_referenceFootprint_nbhd2_on_sheet
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) (φ : Cube → Bool) (D U V : Set Square)
    (hDV : D ⊆ V)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (q : OrientedReferenceFace)
    (hq : axisPlanePoint i q.1.1 ∈ U)
    (hq' : axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ U) :
    q ∈ axisReferenceFootprint i φ (nbhd2 (axisSupportLift i
        ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) '' D))) ↔
      q ∈ axisReferenceFootprint i φ (nbhd2 D) := by
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  rw [sosSmallLocality_nbhd2_on_sheet n Θ₁ Θ₂ i D U V hDV hball hV hq,
    sosSmallLocality_nbhd2_on_sheet n Θ₁ Θ₂ i D U V hDV hball hV hq']

variable {n Θ₁ Θ₂ : ℕ+}

section Geometry
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec 2 ∈ T ∧ c - TiltedIsing.unitVec 2 ∈ T)
    (U V : Set Square) (hSV : S ⊆ axisPlanePoint 0 ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint 0 '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
    (F : Finset (SosLocalPlanarDefect 0 φ S (sosSmallLocality_baseState φ S)))
    (H : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)

include hball

/-- On the selected sheet the complete source face carrier agrees, including
the union of all creating outer defects' full footprints. -/
theorem sosSmallLocality_copy_faceCarrier
    (q r : OrientedReferenceFace) (hq : q.1.1 ∈ T)
    (hq' : q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)
    (hr : axisPlanePoint 0 r.1.1 ∈ U)
    (hr' : axisPlanePoint 0 (r.1.1 + TiltedIsing.unitVec r.1.2) ∈ U) :
    r ∈ sosLocalityFaceCarrier
      (sosSmallLocality_copiedFamily 0 φ hφ S T hS hST hT hnb V hSV hstar hV
        (sosSmallLocality_baseState φ S) F)
      φ.1 (fun c => (LocalCopy.copy _ _ S H).1 (QuotientAddGroup.mk c))
      (fun d => d.configuration) (fun d => axisSupportLift 0 d.support) q ↔
    r ∈ sosLocalityFaceCarrier F φ.1 H.1 (fun d => d.1.1)
      (fun d => axisDefectSupport 0 d.1.1 φ.1) q := by
  let base := sosSmallLocality_baseState φ S
  let G := sosSmallLocality_copiedFamily 0 φ hφ S T hS hST hT hnb V hSV hstar hV base F
  have hmem := sosSmallLocality_mem_copiedFamily 0 φ hφ S T hS hST hT hnb V hSV hstar hV base F
  have hH := sosSmallLocality_copy_orientedFace n Θ₁ Θ₂
    (sosSmallLocality_surfaceSpin φ) S T hST hT H q hq hq'
  have ha (a : SosLocalPlanarDefect 0 φ S base) :=
    sosSmallLocality_copy_orientedFace n Θ₁ Θ₂
      (sosSmallLocality_surfaceSpin φ) S T hST hT a.1 q hq hq'
  have hf (a : SosLocalPlanarDefect 0 φ S base) :
      r ∈ axisReferenceFootprint 0 φ.1 (nbhd2 (axisSupportLift 0
        (sosSmallLocality_copyDefect 0 φ hφ S T hS hST hT hnb V hSV hV base a).support)) ↔
        r ∈ axisReferenceFootprint 0 φ.1 (nbhd2 (axisDefectSupport 0 a.1.1 φ.1)) := by
    apply sosSmallLocality_referenceFootprint_nbhd2_on_sheet n Θ₁ Θ₂ 0 φ.1 _ U V _ hball hV r hr hr'
    intro x hx
    obtain ⟨c, hc, rfl⟩ := sosSmallLocality_lifted_pair_support_subset φ S 0 a.1 base hx
    exact hSV hc
  change (_ ∨ _) ↔ (_ ∨ _)
  constructor
  · rintro (hs | ⟨d, hd, hnew, hfoot⟩)
    · exact Or.inl ⟨hs.1, hH.mp hs.2.1, hs.2.2⟩
    · obtain ⟨a, haF, rfl⟩ := (hmem d).mp hd
      exact Or.inr ⟨a, haF, ⟨(ha a).mp hnew.1, hnew.2⟩, (hf a).mp hfoot⟩
  · rintro (hs | ⟨a, haF, hnew, hfoot⟩)
    · exact Or.inl ⟨hs.1, hH.mpr hs.2.1, hs.2.2⟩
    · refine Or.inr ⟨sosSmallLocality_copyDefect 0 φ hφ S T hS hST hT hnb V hSV hV base a,
        (hmem _).mpr ⟨a, haF, rfl⟩, ⟨(ha a).mpr hnew.1, hnew.2⟩, (hf a).mpr hfoot⟩

/-- The carried inner footprint union agrees on the embedded sheet once its
inner reference faces are confined to that sheet. The geometric confinement
premise is explicit here: this is a helper, not the full small-locality node. -/
theorem sosSmallLocality_copy_carriedFootprint_of_embedded
    (D₁ U₁ V₁ : Set Square) (hD₁ : D₁ ⊆ V₁)
    (hSV₁ : S ⊆ axisPlanePoint 1 ⁻¹' V₁)
    (hball₁ : ∀ x ∈ U₁, ∀ y, sqStarDist x y ≤ 2 → y ∈ V₁)
    (hV₁ : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) V₁)
    (hfaces : ∀ q ∈ axisReferenceFootprint 1 H.1 (U₁ ∩ nbhd2 D₁),
      q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)
    (r : OrientedReferenceFace)
    (hr : axisPlanePoint 0 r.1.1 ∈ U)
    (hr' : axisPlanePoint 0 (r.1.1 + TiltedIsing.unitVec r.1.2) ∈ U) :
    (r ∈ ⋃ q ∈ axisReferenceFootprint 1
      (fun c => (LocalCopy.copy _ _ S H).1 (QuotientAddGroup.mk c))
      (U₁ ∩ nbhd2 (axisSupportLift 1
        ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) '' D₁))),
      sosLocalityFaceCarrier
        (sosSmallLocality_copiedFamily 0 φ hφ S T hS hST hT hnb V hSV hstar hV
          (sosSmallLocality_baseState φ S) F)
        φ.1 (fun c => (LocalCopy.copy _ _ S H).1 (QuotientAddGroup.mk c))
        (fun d => d.configuration) (fun d => axisSupportLift 0 d.support) q) ↔
    (r ∈ ⋃ q ∈ axisReferenceFootprint 1 H.1 (U₁ ∩ nbhd2 D₁),
      sosLocalityFaceCarrier F φ.1 H.1 (fun d => d.1.1)
        (fun d => axisDefectSupport 0 d.1.1 φ.1) q) := by
  have hi := sosSmallLocality_copy_footprint_nbhd2_on_sheet n Θ₁ Θ₂ 1
    (sosSmallLocality_surfaceSpin φ) S D₁ U₁ V₁ hSV₁ hD₁ hball₁ hV₁ H
  rw [hi]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨q, hq, hqr⟩
    exact ⟨q, hq, (sosSmallLocality_copy_faceCarrier φ hφ S T hS hST hT hnb U V
      hSV hstar hball hV F H q r (hfaces q hq).1 (hfaces q hq).2 hr hr').mp hqr⟩
  · rintro ⟨q, hq, hqr⟩
    exact ⟨q, hq, (sosSmallLocality_copy_faceCarrier φ hφ S T hS hST hT hnb U V
      hSV hstar hball hV F H q r (hfaces q hq).1 (hfaces q hq).2 hr hr').mpr hqr⟩

end Geometry

end
end TiltedIsing.Impl.Sos
end
