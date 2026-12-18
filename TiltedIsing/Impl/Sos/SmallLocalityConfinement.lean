-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFaceCarriers

/-! # Confinement of the inner reference faces from the carried-window test

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A common intermediate face carries itself. A new face
is incident to a changed cube. Consequently the source carried-window test
confines all inner reference faces to the same sheet as the outer changes,
without an additional hypothesis on those inner faces.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Every new oriented face has a changed cube on one of its two sides.
Both orientation and occupied-side label are retained (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem sosSmallLocality_newFace_incident_change (φ H : Cube → Bool)
    (S : Set Cube) (hH : ∀ c, c ∉ S → H c = φ c)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces H \ orientedReferenceFaces φ) :
    q.1.1 ∈ S ∨ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ S := by
  by_contra hn
  have h₀ : q.1.1 ∉ S := fun h => hn (Or.inl h)
  have h₁ : q.1.1 + TiltedIsing.unitVec q.1.2 ∉ S := fun h => hn (Or.inr h)
  apply hq.2
  have hf := hq.1
  change H q.1.1 ≠ H (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ H q.1.1 = q.2 at hf
  change φ q.1.1 ≠ φ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ φ q.1.1 = q.2
  simpa only [hH _ h₀, hH _ h₁] using hf

/-- A neighborhood containing both neighbors of every changed cube contains
both endpoints of every new face (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem sosSmallLocality_newFace_endpoints (φ H : Cube → Bool)
    (S T : Set Cube) (hST : S ⊆ T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hH : ∀ c, c ∉ S → H c = φ c)
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces H \ orientedReferenceFaces φ) :
    q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T := by
  rcases sosSmallLocality_newFace_incident_change φ H S hH q hq with hc | hc
  · exact ⟨hST hc, (hnb q.1.2 q.1.1 hc).1⟩
  · refine ⟨?_, hST hc⟩
    simpa only [add_sub_cancel_right] using (hnb q.1.2 _ hc).2

/-- Every inner reference face either carries itself into the reference
window or is a new intermediate face (Definition 3.14 [`def:history-footprint`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]).
This applies to the full creating-defect union, including multiple owners. -/
theorem sosSmallLocality_innerFace_common_or_new {α : Type*}
    (F : Finset α) (φ H : Cube → Bool) (state : α → Cube → Bool)
    (D : α → Set Square) (A P : Set OrientedReferenceFace)
    (hA : A ⊆ orientedReferenceFaces H)
    (hwindow : (⋃ q ∈ A, sosLocalityFaceCarrier F φ H state D q) ⊆ P)
    (q : OrientedReferenceFace) (hq : q ∈ A) :
    q ∈ P ∨ q ∈ orientedReferenceFaces H \ orientedReferenceFaces φ := by
  by_cases hqφ : q ∈ orientedReferenceFaces φ
  · exact Or.inl (hwindow (Set.mem_iUnion₂.mpr
      ⟨q, hq, Or.inl ⟨rfl, hA hq, hqφ⟩⟩))
  · exact Or.inr ⟨hA hq, hqφ⟩

/-- The actual carried-window restriction implies confinement of every
inner footprint face. The only geometric input is the neighborhood of the
outer changed cubes and of the prescribed reference window (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem sosSmallLocality_innerFace_endpoints_of_carriedWindow {α : Type*}
    (F : Finset α) (φ H : Cube → Bool) (state : α → Cube → Bool)
    (D : α → Set Square) (A P : Set OrientedReferenceFace)
    (S T : Set Cube) (hST : S ⊆ T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hH : ∀ c, c ∉ S → H c = φ c)
    (hP : ∀ q ∈ P, q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)
    (hA : A ⊆ orientedReferenceFaces H)
    (hwindow : (⋃ q ∈ A, sosLocalityFaceCarrier F φ H state D q) ⊆ P) :
    ∀ q ∈ A, q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T := by
  intro q hq
  rcases sosSmallLocality_innerFace_common_or_new F φ H state D A P hA hwindow q hq with h | h
  · exact hP q h
  · exact sosSmallLocality_newFace_endpoints φ H S T hST hnb hH q h

section Geometry
variable {n Θ₁ Θ₂ : ℕ+}
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (U V : Set Square) (hSV : S ⊆ axisPlanePoint 0 ⁻¹' V)
    (hstar : ∀ x ∈ axisPlanePoint 0 '' S, ∀ y, SqStarAdj x y → y ∈ V)
    (hball : ∀ x ∈ U, ∀ y, sqStarDist x y ≤ 2 → y ∈ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 0) V)
    (F : Finset (SosLocalPlanarDefect 0 φ S (sosSmallLocality_baseState φ S)))
    (H : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) S)

include hball

/-- The source carried-window test discharges the separate inner-face confinement
premise of the embedded-footprint transport (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
theorem sosSmallLocality_copy_carriedFootprint_of_carriedWindow
    (D₁ U₁ V₁ : Set Square) (hD₁ : D₁ ⊆ V₁)
    (hSV₁ : S ⊆ axisPlanePoint 1 ⁻¹' V₁)
    (hball₁ : ∀ x ∈ U₁, ∀ y, sqStarDist x y ≤ 2 → y ∈ V₁)
    (hV₁ : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) V₁)
    (P : Set OrientedReferenceFace)
    (hP : ∀ q ∈ P, q.1.1 ∈ T ∧ q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T)
    (hwindow : (⋃ q ∈ axisReferenceFootprint 1 H.1 (U₁ ∩ nbhd2 D₁),
      sosLocalityFaceCarrier F φ.1 H.1 (fun d => d.1.1)
        (fun d => axisDefectSupport 0 d.1.1 φ.1) q) ⊆ P)
    (r : OrientedReferenceFace)
    (hr : axisPlanePoint 0 r.1.1 ∈ U)
    (hr' : axisPlanePoint 0 (r.1.1 + TiltedIsing.unitVec r.1.2) ∈ U) :
    (r ∈ ⋃ q ∈ axisReferenceFootprint 1
      (fun c => (LocalCopy.copy _ _ S H).1 (QuotientAddGroup.mk c))
      (U₁ ∩ nbhd2 (axisSupportLift 1
        ((QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ 1) '' D₁))),
      sosLocalityFaceCarrier
        (sosSmallLocality_copiedFamily 0 φ hφ S T hS hST hT (hnb 2) V hSV hstar hV
          (sosSmallLocality_baseState φ S) F)
        φ.1 (fun c => (LocalCopy.copy _ _ S H).1 (QuotientAddGroup.mk c))
        (fun d => d.configuration) (fun d => axisSupportLift 0 d.support) q) ↔
    (r ∈ ⋃ q ∈ axisReferenceFootprint 1 H.1 (U₁ ∩ nbhd2 D₁),
      sosLocalityFaceCarrier F φ.1 H.1 (fun d => d.1.1)
        (fun d => axisDefectSupport 0 d.1.1 φ.1) q) := by
  have hfaces := sosSmallLocality_innerFace_endpoints_of_carriedWindow F φ.1 H.1
    (fun d => d.1.1) (fun d => axisDefectSupport 0 d.1.1 φ.1)
    (axisReferenceFootprint 1 H.1 (U₁ ∩ nbhd2 D₁)) P S T hST hnb
    (fun c hc => H.2 c hc) hP (fun _ hq => hq.1) hwindow
  exact sosSmallLocality_copy_carriedFootprint_of_embedded φ hφ S T hS hST hT
    (hnb 2) U V hSV hstar hball hV F H D₁ U₁ V₁ hD₁ hSV₁ hball₁ hV₁
    hfaces r hr hr'

end Geometry

end
end TiltedIsing.Impl.Sos
end
