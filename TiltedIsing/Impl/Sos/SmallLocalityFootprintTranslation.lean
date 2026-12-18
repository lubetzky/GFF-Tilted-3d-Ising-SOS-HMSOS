-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryTranslation
public import TiltedIsing.Impl.Interface.HistoryFootprint

/-! # Complete carried footprints under physical translation

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The full creating-defect union and the unchanged-face
branch both commute with translation. No uniqueness choice of a creating
defect or of a face representative is introduced.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {n Θ₁ Θ₂ : ℕ+}

/-- The actual unordered family-member bijection induced by translation. -/
def sosLocalityAxisFamilyShiftEquiv {i : Fin 3} {τ : Cube → Bool}
    (v : Cube) (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration) :
    ↥F ≃ ↥(sosLocalityAxisFamilyShift v F hF) :=
  Equiv.ofBijective (fun d => ⟨sosLocalityAxisDefectShift v d.1 (hF d.1 d.2),
    (sosLocalityAxisFamilyShift_mem v F hF _).mpr ⟨d.1,d.2,rfl⟩⟩) (by
      constructor
      · intro a b he
        apply Subtype.ext
        exact sosLocalityAxisDefectShift_inj v a.1 b.1 (hF a.1 a.2) (hF b.1 b.2) (congrArg Subtype.val he)
      · intro e
        obtain ⟨d,hd,he⟩ := (sosLocalityAxisFamilyShift_mem v F hF e.1).mp e.2
        exact ⟨⟨d,hd⟩,Subtype.ext he⟩)

/-- Configuration field of the actual family-member translation. -/
theorem sosLocalityAxisFamilyShiftEquiv_configuration {i : Fin 3} {τ : Cube → Bool}
    (v : Cube) (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration) (a : ↥F) :
    (sosLocalityAxisFamilyShiftEquiv v F hF a).1.configuration =
      sosLocalitySpinShift v a.1.configuration := rfl

/-- Support field of the actual family-member translation. -/
theorem sosLocalityAxisFamilyShiftEquiv_support {i : Fin 3} {τ : Cube → Bool}
    (v : Cube) (F : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hF : ∀ d ∈ F, AntitoneIn 2 d.configuration) (a : ↥F) :
    (sosLocalityAxisFamilyShiftEquiv v F hF a).1.support =
      (sosLocalityAxisShift i v) ⁻¹' a.1.support := rfl

/-- The source's full square neighborhood commutes with pullback translation,
including the empty-support case. -/
theorem sosLocality_nbhd2_shift (D : Set Square) (p : Square) :
    nbhd2 ((fun x => x+p) ⁻¹' D) = (fun x => x+p) ⁻¹' nbhd2 D := by
  ext x
  change sqStarDistToSet x ((fun x => x+p) ⁻¹' D) ≤ 2 ↔ sqStarDistToSet (x+p) D ≤ 2
  unfold sqStarDistToSet
  have he : (fun y => (sqStarDist x y : WithTop ℕ)) '' ((fun y => y+p) ⁻¹' D) =
      (fun y => (sqStarDist (x+p) y : WithTop ℕ)) '' D := by
    ext a
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y+p,hy,?_⟩
      simp [sqStarDist_eq_supDist, Prod.add_def]
    · rintro ⟨y,hy,rfl⟩
      refine ⟨y-p,by simpa using hy,?_⟩
      have h₁ : x.1-(y.1-p.1) = (x.1+p.1)-y.1 := by omega
      have h₂ : x.2-(y.2-p.2) = (x.2+p.2)-y.2 := by omega
      simp [sqStarDist_eq_supDist, Prod.add_def, Prod.sub_def, h₁, h₂]
  rw [he]

/-- Full direction-labelled dot-and-wall footprints commute with translation. -/
theorem sosLocality_axisReferenceFootprint_shift (i : Fin 3) (v : Cube)
    (σ : Cube → Bool) (D : Set Square) :
    axisReferenceFootprint i (sosLocalitySpinShift v σ)
      (nbhd2 ((fun x => x + axisPlanePoint i v) ⁻¹' D)) =
      sosLocalityFaceShift v ⁻¹' axisReferenceFootprint i σ (nbhd2 D) := by
  rw [sosLocality_nbhd2_shift]
  ext q
  have hp (c : Cube) : axisPlanePoint i (c+v) = axisPlanePoint i c + axisPlanePoint i v :=
    (axisProjection i).map_add c v
  change ((_ ≠ _ ∧ _ = _) ∧ _ ∧ _) ↔ ((_ ≠ _ ∧ _ = _) ∧ _ ∧ _)
  simp only [sosLocalitySpinShift, sosLocalityFaceShift, Equiv.coe_fn_mk,
    Set.mem_preimage, hp, add_right_comm]
  rw [show q.1.1+v+TiltedIsing.unitVec q.1.2 =
    (q.1.1+TiltedIsing.unitVec q.1.2)+v by abel, hp]

variable {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- Translation of outer occurrences, with no new labels. -/
def sosLocalityHistoryShift_outerEquiv (v : Cube) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HistoryOuterDefect h ≃ HistoryOuterDefect (sosLocalityHistoryShift v h) :=
  sosLocalityAxisFamilyShiftEquiv v h.outerDefects (sosLocalityHistory_outerDefect_vertical h)

/-- Translation of inner occurrences over the translated intermediate. -/
def sosLocalityHistoryShift_innerEquiv (v : Cube) (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HistoryInnerDefect h ≃ HistoryInnerDefect (sosLocalityHistoryShift v h) :=
  sosLocalityAxisFamilyShiftEquiv v h.innerDefects (sosLocalityHistory_innerDefect_vertical h)

/-- The full outer footprint is inverse-translated. -/
theorem sosLocalityHistoryShift_outerFootprint (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (a : HistoryOuterDefect h) :
    historyOuterFootprint (sosLocalityHistoryShift v h) (sosLocalityHistoryShift_outerEquiv v h a) =
      sosLocalityFaceShift v ⁻¹' historyOuterFootprint h a := by
  unfold historyOuterFootprint
  have he : axisSupportLift 0
      (sosLocalityHistoryShift_outerEquiv v h a).1.support =
      (fun x => x+axisPlanePoint 0 v) ⁻¹' axisSupportLift 0 a.1.support := by
    change axisSupportLift 0 (sosLocalityAxisFamilyShiftEquiv v _ _ a).1.support = _
    rw [sosLocalityAxisFamilyShiftEquiv_support]
    ext x
    change sosLocalityAxisShift 0 v (QuotientAddGroup.mk x) ∈ a.1.support ↔
      QuotientAddGroup.mk (x+axisPlanePoint 0 v) ∈ a.1.support
    rw [QuotientAddGroup.mk_add]
    rfl
  rw [he]
  exact sosLocality_axisReferenceFootprint_shift 0 v φ.1 _

/-- The inner footprint is inverse-translated on the actual intermediate. -/
theorem sosLocalityHistoryShift_innerFootprint (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (a : HistoryInnerDefect h) :
    historyInnerFootprint (sosLocalityHistoryShift v h) (sosLocalityHistoryShift_innerEquiv v h a) =
      sosLocalityFaceShift v ⁻¹' historyInnerFootprint h a := by
  unfold historyInnerFootprint
  have he : axisSupportLift 1
      (sosLocalityHistoryShift_innerEquiv v h a).1.support =
      (fun x => x+axisPlanePoint 1 v) ⁻¹' axisSupportLift 1 a.1.support := by
    change axisSupportLift 1 (sosLocalityAxisFamilyShiftEquiv v _ _ a).1.support = _
    rw [sosLocalityAxisFamilyShiftEquiv_support]
    ext x
    change sosLocalityAxisShift 1 v (QuotientAddGroup.mk x) ∈ a.1.support ↔
      QuotientAddGroup.mk (x+axisPlanePoint 1 v) ∈ a.1.support
    rw [QuotientAddGroup.mk_add]
    rfl
  rw [he]
  exact sosLocality_axisReferenceFootprint_shift 1 v h.intermediate _

/-- The creating-defect face carrier commutes with translation on all faces. -/
theorem sosLocalityHistoryShift_faceCarrier (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (q r : OrientedReferenceFace) :
    r ∈ historyFaceCarrier (sosLocalityHistoryShift v h) q ↔
      sosLocalityFaceShift v r ∈ historyFaceCarrier h (sosLocalityFaceShift v q) := by
  have hf (σ : Cube → Bool) (q : OrientedReferenceFace) :
      q ∈ orientedReferenceFaces (sosLocalitySpinShift v σ) ↔
        sosLocalityFaceShift v q ∈ orientedReferenceFaces σ := by
    change (_ ≠ _ ∧ _ = _) ↔ (_ ≠ _ ∧ _ = _)
    simp only [sosLocalitySpinShift,sosLocalityFaceShift,Equiv.coe_fn_mk,add_right_comm]
  have hadded (a : HistoryOuterDefect h) :
      q ∈ axisDefectAddedFaces (sosLocalityHistoryShift_outerEquiv v h a).1 ↔
        sosLocalityFaceShift v q ∈ axisDefectAddedFaces a.1 := by
    change (q ∈ orientedReferenceFaces (sosLocalityAxisFamilyShiftEquiv v _ _ a).1.configuration ∧
      q ∉ orientedReferenceFaces (sosLocalitySpinShift v φ.1)) ↔ _
    rw [sosLocalityAxisFamilyShiftEquiv_configuration, hf, hf]
    rfl
  change (_ ∨ _) ↔ (_ ∨ _)
  constructor
  · rintro (hr | ⟨a,ha,hr⟩)
    · exact Or.inl ⟨congrArg (sosLocalityFaceShift v) hr.1, (hf _ q).mp hr.2.1,
        (hf _ q).mp hr.2.2⟩
    · let b := (sosLocalityHistoryShift_outerEquiv v h).symm a
      have he : sosLocalityHistoryShift_outerEquiv v h b = a := Equiv.apply_symm_apply _ _
      rw [← he] at ha hr
      exact Or.inr ⟨b,(hadded b).mp ha, by
        rw [sosLocalityHistoryShift_outerFootprint] at hr
        exact hr⟩
  · rintro (hr | ⟨a,ha,hr⟩)
    · exact Or.inl ⟨(sosLocalityFaceShift v).injective hr.1, (hf _ q).mpr hr.2.1,
        (hf _ q).mpr hr.2.2⟩
    · refine Or.inr ⟨sosLocalityHistoryShift_outerEquiv v h a, (hadded a).mpr ha, ?_⟩
      rw [sosLocalityHistoryShift_outerFootprint]
      exact hr

/-- The full carried inner footprint, including every creating outer defect,
is inverse-translated. -/
theorem sosLocalityHistoryShift_carriedFootprint (v : Cube)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (a : HistoryInnerDefect h) :
    historyCarriedFootprint (sosLocalityHistoryShift v h) (sosLocalityHistoryShift_innerEquiv v h a) =
      sosLocalityFaceShift v ⁻¹' historyCarriedFootprint h a := by
  ext r
  simp only [historyCarriedFootprint, Set.mem_preimage, Set.mem_iUnion]
  constructor
  · rintro ⟨q,hq,hr⟩
    rw [sosLocalityHistoryShift_innerFootprint] at hq
    exact ⟨sosLocalityFaceShift v q,hq,(sosLocalityHistoryShift_faceCarrier v h q r).mp hr⟩
  · rintro ⟨q,hq,hr⟩
    let q' := (sosLocalityFaceShift v).symm q
    refine ⟨q',?_,?_⟩
    · rw [sosLocalityHistoryShift_innerFootprint]
      change sosLocalityFaceShift v q' ∈ historyInnerFootprint h a
      simpa only [q',Equiv.apply_symm_apply] using hq
    · apply (sosLocalityHistoryShift_faceCarrier v h q' r).mpr
      simpa only [q',Equiv.apply_symm_apply] using hr

end
end TiltedIsing.Impl.Sos
end
