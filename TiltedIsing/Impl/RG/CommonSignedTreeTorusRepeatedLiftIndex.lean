-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
import TiltedIsing.Impl.RG.FirstTreesPlanarTraversal
import Mathlib.Tactic

/-! # The relative source image at a repeated mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem anchor_eq (e : CoefficientRgEdge) : anchor e = (e.1.1,-e.1.2) := by
  simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]

/-- A lift of the second copy of an oriented source edge is uniquely
specified by its period displacement in the reflected Fourier coordinates. -/
@[expose] def repeatedSourceImageEquiv (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) :
    Γ ≃ {f : CoefficientRgEdge // f.2 = e.2 ∧ anchor f - anchor e ∈ Γ} where
  toFun γ := ⟨((e.1.1 + γ.val.1, e.1.2 - γ.val.2),e.2), rfl, by
    rw [anchor_eq, anchor_eq]
    convert γ.property using 1
    ext <;> simp⟩
  invFun f := ⟨anchor f.val - anchor e, f.property.2⟩
  left_inv γ := by
    apply Subtype.ext
    simp only [anchor_eq, Prod.sub_def, add_sub_cancel_left]
    ext <;> simp
  right_inv f := by
    apply Subtype.ext
    apply Prod.ext
    · simp only [anchor_eq, Prod.sub_def]
      ext <;> simp
    · exact f.property.1.symm

/-- The displacement indexing the second mark is the one used to
translate its child in a lifted channel. -/
theorem repeatedSourceImageEquiv_anchor (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) (γ : Γ) :
    anchor (repeatedSourceImageEquiv Γ e γ).val = anchor e + γ.val := by
  have h := (repeatedSourceImageEquiv Γ e).left_inv γ
  change (⟨anchor (repeatedSourceImageEquiv Γ e γ).val - anchor e, _⟩ : Γ) = γ at h
  exact sub_eq_iff_eq_add'.mp (congrArg Subtype.val h)

/-- If both copies are assigned to one child, the common lift has no
additional child displacement. The second mark still has its own
image inside that child's source word. -/
theorem repeatedAllocation_same_relativeImages_subsingleton
    (Γ : AddSubgroup Pt) {r : ℕ} (owner : Fin 2 → Fin r) (h : owner 0 = owner 1) :
    Subsingleton {η : Fin r → Γ // η (owner 0) = 0 ∧ ∀ i ∉ Finset.univ.image owner, η i = 0} := by
  constructor
  intro u v
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ Finset.univ.image owner
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    fin_cases j
    · exact u.property.1.trans v.property.1.symm
    · change u.val (owner 1) = v.val (owner 1)
      rw [← h]
      exact u.property.1.trans v.property.1.symm
  · exact (u.property.2 i hi).trans (v.property.2 i hi).symm

/-- If the two copies are assigned to different children, the extra
endpoint image is exactly the full period fibre of the second copy.
The root child and all ordinary children have zero extra image. -/
@[expose] def repeatedAllocation_splitRelativeImageEquiv
    (Γ : AddSubgroup Pt) {r : ℕ} (owner : Fin 2 → Fin r) (h : owner 0 ≠ owner 1) :
    {η : Fin r → Γ // η (owner 0) = 0 ∧ ∀ i ∉ Finset.univ.image owner, η i = 0} ≃ Γ where
  toFun η := η.val (owner 1)
  invFun γ := ⟨fun i => if i = owner 1 then γ else 0, by
    refine ⟨ite_eq_right h, ?_⟩
    intro i hi
    apply ite_eq_right
    intro he
    exact hi (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,he.symm⟩)⟩
  left_inv η := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Finset.univ.image owner
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      fin_cases j
      · exact (ite_eq_right h).trans η.property.1.symm
      · exact ite_eq_left rfl
    · have hn : i ≠ owner 1 := fun he => hi
        (Finset.mem_image.mpr ⟨1,Finset.mem_univ _,he.symm⟩)
      exact (ite_eq_right hn).trans (η.property.2 i hi).symm
  right_inv γ := ite_eq_left rfl

end TiltedIsing.Impl.RG.Packet3

