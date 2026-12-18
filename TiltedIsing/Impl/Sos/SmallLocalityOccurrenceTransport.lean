-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityReferenceSlices

/-! # Direction-labelled incidence transport

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual outer and inner row candidates retain the
transverse quotient slot and the face-normal label. Only the actual defect
index changes under a support-preserving history transport.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}

/-- Transport outer incidence candidates without merging their normal or slot labels. -/
def sosSmallLocality_outerOccurrenceEquiv
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (e : HistoryOuterDefect X.history ≃ HistoryOuterDefect Y.history)
    (hs : ∀ a, (e a).1.support = a.1.support) :
    SosStackCoverOuterOccurrence X.history X.component ≃
      SosStackCoverOuterOccurrence Y.history Y.component where
  toFun a := ⟨(e a.1.1, a.1.2), Y.allDefectsInComponent _, by
    rw [sosSmallLocality_stackSlots_eq (e a.1.1).1 a.1.1.1 (hs a.1.1)]
    exact a.2.2⟩
  invFun b := ⟨(e.symm b.1.1, b.1.2), X.allDefectsInComponent _, by
    have hh := sosSmallLocality_stackSlots_eq
      (e (e.symm b.1.1)).1 (e.symm b.1.1).1 (hs (e.symm b.1.1))
    rw [e.apply_symm_apply] at hh
    rw [← hh]
    exact b.2.2⟩
  left_inv a := Subtype.ext (Prod.ext (e.symm_apply_apply a.1.1) rfl)
  right_inv b := Subtype.ext (Prod.ext (e.apply_symm_apply b.1.1) rfl)

/-- Transport inner incidence candidates in their separate transverse quotient. -/
def sosSmallLocality_innerOccurrenceEquiv
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (e : HistoryInnerDefect X.history ≃ HistoryInnerDefect Y.history)
    (hs : ∀ g, (e g).1.support = g.1.support) :
    SosStackCoverInnerOccurrence X.history X.component ≃
      SosStackCoverInnerOccurrence Y.history Y.component where
  toFun g := ⟨(e g.1.1, g.1.2), Y.allDefectsInComponent _, by
    rw [sosSmallLocality_stackSlots_eq (e g.1.1).1 g.1.1.1 (hs g.1.1)]
    exact g.2.2⟩
  invFun k := ⟨(e.symm k.1.1, k.1.2), X.allDefectsInComponent _, by
    have hh := sosSmallLocality_stackSlots_eq
      (e (e.symm k.1.1)).1 (e.symm k.1.1).1 (hs (e.symm k.1.1))
    rw [e.apply_symm_apply] at hh
    rw [← hh]
    exact k.2.2⟩
  left_inv g := Subtype.ext (Prod.ext (e.symm_apply_apply g.1.1) rfl)
  right_inv k := Subtype.ext (Prod.ext (e.apply_symm_apply k.1.1) rfl)

/-- Outer incidence faces are the literal same physical oriented-face set after transport. -/
theorem sosSmallLocality_outerOccurrenceEquiv_faces
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (e : HistoryOuterDefect X.history ≃ HistoryOuterDefect Y.history)
    (hs : ∀ a, (e a).1.support = a.1.support)
    (hf : ∀ a, historyOuterFootprint X.history a = historyOuterFootprint Y.history (e a))
    (a : SosStackCoverOuterOccurrence X.history X.component) :
    sosStackCoverOccurrenceFaces (Sum.inl a) =
      sosStackCoverOccurrenceFaces
        (Sum.inl (sosSmallLocality_outerOccurrenceEquiv X Y e hs a)) := by
  ext q
  change (q ∈ historyOuterFootprint X.history a.1.1 ∧ _) ↔
    (q ∈ historyOuterFootprint Y.history (e a.1.1) ∧ _)
  rw [hf]
  rfl

/-- Inner incidences preserve their common reference-face test as well as the quotient slot
and normal, so the actual straight-row slice is unchanged. -/
theorem sosSmallLocality_innerOccurrenceEquiv_faces
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ)
    (e : HistoryInnerDefect X.history ≃ HistoryInnerDefect Y.history)
    (hs : ∀ g, (e g).1.support = g.1.support)
    (hf : ∀ g, historyInnerFootprint X.history g ∩ orientedReferenceFaces φ.1 =
      historyInnerFootprint Y.history (e g) ∩ orientedReferenceFaces ψ.1)
    (g : SosStackCoverInnerOccurrence X.history X.component) :
    sosStackCoverOccurrenceFaces (Sum.inr g) =
      sosStackCoverOccurrenceFaces
        (Sum.inr (sosSmallLocality_innerOccurrenceEquiv X Y e hs g)) := by
  ext q
  change (q ∈ historyInnerFootprint X.history g.1.1 ∩ orientedReferenceFaces φ.1 ∧ _) ↔
    (q ∈ historyInnerFootprint Y.history (e g.1.1) ∩ orientedReferenceFaces ψ.1 ∧ _)
  rw [hf]
  rfl

end
end TiltedIsing.Impl.Sos
end
