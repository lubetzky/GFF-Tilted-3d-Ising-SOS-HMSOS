-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityGraphTranslation

/-! # Translation of nonempty physical incidence slices

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. A slice retains its defect, quotient column and normal.
Nonemptiness is tested on its actual physical faces. This presentation
removes no direction labels and introduces no row choices.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+}

/-- Quotient transverse coordinate of a translated physical face. -/
theorem sosLocalityFaceShift_axisPoint (i : Fin 3) (v : Cube) (q : OrientedReferenceFace) :
    (QuotientAddGroup.mk (axisPlanePoint i (sosLocalityFaceShift v q).1.1) :
      AxisSquareTorus n Θ₁ Θ₂ i) =
      QuotientAddGroup.mk (axisPlanePoint i q.1.1) + QuotientAddGroup.mk (axisPlanePoint i v) := by
  change QuotientAddGroup.mk (axisProjection i (q.1.1+v)) = _
  rw [map_add,QuotientAddGroup.mk_add]
  rfl

/-- Actual face set of one defect/column/normal incidence slice. -/
def sosLocalityPhysicalSlice {α : Type*} (i : Fin 3) (F : α → Set OrientedReferenceFace)
    (key : α × AxisSquareTorus n Θ₁ Θ₂ i × Fin 3) : Set OrientedReferenceFace :=
  {q | q ∈ F key.1 ∧ q.1.2 = key.2.2 ∧
    (QuotientAddGroup.mk (axisPlanePoint i q.1.1) : AxisSquareTorus n Θ₁ Θ₂ i) = key.2.1}

/-- Nonempty actual slices, indexed without arbitrary row representatives. -/
abbrev SosLocalityFaceSlice {α : Type*} (i : Fin 3) (F : α → Set OrientedReferenceFace) :=
  {key : α × AxisSquareTorus n Θ₁ Θ₂ i × Fin 3 // (sosLocalityPhysicalSlice i F key).Nonempty}

/-- Translate the full nonempty physical slice carrier. The two transverse
quotients are treated separately by the axis parameter. -/
def sosLocalityFaceSliceShiftEquiv {α γ : Type*} (i : Fin 3) (v : Cube)
    (F : α → Set OrientedReferenceFace) (G : γ → Set OrientedReferenceFace)
    (e : α ≃ γ) (hF : ∀ a, G (e a) = sosLocalityFaceShift v ⁻¹' F a) :
    SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i F ≃
      SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i G where
  toFun a := ⟨(e a.1.1,a.1.2.1 - QuotientAddGroup.mk (axisPlanePoint i v),a.1.2.2),by
    obtain ⟨q,hq⟩ := a.2
    let r := (sosLocalityFaceShift v).symm q
    refine ⟨r,?_,?_,?_⟩
    · rw [hF]
      simpa only [Set.mem_preimage,r,Equiv.apply_symm_apply] using hq.1
    · exact hq.2.1
    · have hp := sosLocalityFaceShift_axisPoint (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i v r
      rw [Equiv.apply_symm_apply] at hp
      rw [hq.2.2] at hp
      change _ = a.1.2.1 - _
      exact eq_sub_iff_add_eq.mpr hp.symm⟩
  invFun b := ⟨(e.symm b.1.1,b.1.2.1 + QuotientAddGroup.mk (axisPlanePoint i v),b.1.2.2),by
    obtain ⟨q,hq⟩ := b.2
    refine ⟨sosLocalityFaceShift v q,?_,hq.2.1,?_⟩
    · have hh := hF (e.symm b.1.1)
      rw [e.apply_symm_apply] at hh
      have hx := hq.1
      rw [hh] at hx
      exact hx
    · rw [sosLocalityFaceShift_axisPoint,hq.2.2]⟩
  left_inv a := by apply Subtype.ext; simp
  right_inv b := by apply Subtype.ext; simp

/-- The slice equivalence preserves the exact physical face set up to the
same single translation as the complete footprint. -/
theorem sosLocalityFaceSliceShiftEquiv_faces {α γ : Type*} (i : Fin 3) (v : Cube)
    (F : α → Set OrientedReferenceFace) (G : γ → Set OrientedReferenceFace)
    (e : α ≃ γ) (hF : ∀ a, G (e a) = sosLocalityFaceShift v ⁻¹' F a)
    (a : SosLocalityFaceSlice (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i F) :
    sosLocalityPhysicalSlice i G (sosLocalityFaceSliceShiftEquiv i v F G e hF a).1 =
      sosLocalityFaceShift v ⁻¹' sosLocalityPhysicalSlice i F a.1 := by
  ext q
  change (q ∈ G (e a.1.1) ∧ q.1.2 = a.1.2.2 ∧
    (QuotientAddGroup.mk (axisPlanePoint i q.1.1) : AxisSquareTorus n Θ₁ Θ₂ i) =
      a.1.2.1 - QuotientAddGroup.mk (axisPlanePoint i v)) ↔
    (sosLocalityFaceShift v q ∈ F a.1.1 ∧ q.1.2 = a.1.2.2 ∧
      QuotientAddGroup.mk (axisPlanePoint i (sosLocalityFaceShift v q).1.1) = a.1.2.1)
  rw [hF]
  have hp := sosLocalityFaceShift_axisPoint (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) i v q
  change (_ ∧ q.1.2 = a.1.2.2 ∧ _ = a.1.2.1 - _) ↔
    (_ ∧ q.1.2 = a.1.2.2 ∧ _ = a.1.2.1)
  rw [hp,eq_sub_iff_add_eq]
  rfl

end
end TiltedIsing.Impl.Sos
end
