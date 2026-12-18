-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedExteriorRestore

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalTransport

/-! # Restore the original branch cutoff row at the rooted placement -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel

open Item5PrimitivePrefix (fieldMarksIx translateFieldMarksFiber)

variable {D : KernelChart} {r m : ℕ}

private theorem exists_repack_of_label_heq {P : Type} {A : P → Type}
    {B : (p : P) → A p → Type} {p q : P}
    (hp : p = q) (v : Sigma (B p)) (b : A q) (hb : HEq v.1 b) :
    ∃ i : B q b, HEq v.2 i ∧ Equiv.cast (congrArg (fun k => Sigma (B k)) hp) v = ⟨b, i⟩ := by
  subst q
  cases eq_of_heq hb
  exact ⟨v.2, HEq.rfl, (Sigma.eta v).symm⟩

private theorem probeMass_cast (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) {p q : Item5RemainderSlot} (h : p = q)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let I := fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j)
    X.sourceWickProbeMass Y F j false p v w W =
      X.sourceWickProbeMass Y F j false q ((Equiv.cast (congrArg I h)) v) w W := by
  subst q
  rfl

private def IsTranslatedLabel (p q : Item5RemainderSlot) (u : Pt)
    (a : Item5FieldRootAddress p.degree p.word) (b : Item5FieldRootAddress q.degree q.word) : Prop :=
  HEq (Item5FieldRootAddress.translateEquiv (n := p.degree) p.word u a) b

private theorem translatedProbeMass_of_restoredLabel
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (u : Pt) (p q : Item5RemainderSlot)
    (hs : p.translateSources u = q)
    (a : Item5FieldRootAddress p.degree p.word) (b : Item5FieldRootAddress q.degree q.word)
    (hb : IsTranslatedLabel p q u a b)
    (i : Item5PrimitivePrefix.fieldMarksChildIx X Y j (X.addressRemainder j)
      (Y.addressRemainder j) (X.addressRemainderChange Y j) p a) :
    let ho := X.translateRemainder u j
    let hn := Y.translateRemainder u j
    let hm := X.translateRemainderChange Y u j
    let i₁ := translateFieldMarksFiber X Y j u p ho hn hm ⟨a, i⟩
    ∃ i' : Item5PrimitivePrefix.fieldMarksChildIx X Y j (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) q b,
      HEq i₁.2 i' ∧
        ∀ (F : Item5Cutoff)
          (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal),
          X.sourceWickProbeMass Y F j false (p.translateSources u) i₁ w W =
            X.sourceWickProbeMass Y F j false q ⟨b, i'⟩ w W := by
  intro ho hn hm i₁
  let A (q : Item5RemainderSlot) := Item5FieldRootAddress q.degree q.word
  let B := Item5PrimitivePrefix.fieldMarksChildIx X Y j (X.addressRemainder j)
    (Y.addressRemainder j) (X.addressRemainderChange Y j)
  have hmove := Item5PrimitivePrefix.translateFieldMarksFiber_label X Y j u p ho hn hm ⟨a, i⟩
  have h := (heq_of_eq hmove).trans (show HEq _ _ from hb)
  obtain ⟨i', hi', hpack⟩ := @exists_repack_of_label_heq Item5RemainderSlot A B
    (p.translateSources u) q hs i₁ b h
  refine ⟨i', hi', fun F w W => ?_⟩
  have hcast := probeMass_cast X Y j F hs i₁ w W
  have hlast := congrArg (fun c => X.sourceWickProbeMass Y F j false q c w W) hpack
  exact hcast.trans hlast

private theorem originalColumn_row_eq_of_translatedLabel
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : JetKernelOneStepColorDatum (r + 2))
    (u : Pt) (a₀ : Item5BranchPlacementLabel d.family m 0)
    (a : Item5BranchPlacementLabel d.family m u)
    (hs : a₀.probeSlot.translateSources u = a.probeSlot)
    (hlabel : IsTranslatedLabel a₀.probeSlot a.probeSlot u
      (@fieldAddress r m 0 d a₀) (@fieldAddress r m u d a)) :
    ∀ i : (childFamily X Y j d a₀).Ix,
      let p := a₀.probeSlot
      let ho := X.translateRemainder u j
      let hn := Y.translateRemainder u j
      let hm := X.translateRemainderChange Y u j
      let i₁ := translateFieldMarksFiber X Y j u p ho hn hm ⟨fieldAddress d a₀, i⟩
      ∃ i' : (childFamily X Y j d a).Ix, HEq i₁.2 i' ∧
        ∀ (F : Item5Cutoff)
          (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ),
          item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
            (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t u
            (originalColumn X Y j d a₀ i) =
          (d.external.factorial : ENNReal)⁻¹ *
            X.sourceWickProbeMass Y F j false a.probeSlot ⟨fieldAddress d a, i'⟩ w
              ((parent d a₀).weight κ b s t u) := by
  intro i
  have hstep := @translatedProbeMass_of_restoredLabel D X Y j u
    a₀.probeSlot a.probeSlot hs (@fieldAddress r m 0 d a₀) (@fieldAddress r m u d a)
  have hlabelCheck := hstep hlabel
  have hchildCheck := hlabelCheck i
  obtain ⟨i', hi', hmass⟩ := hchildCheck
  have hscalar (F : Item5Cutoff)
      (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ) :
      item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
        (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t u
        (originalColumn X Y j d a₀ i) =
      (d.external.factorial : ENNReal)⁻¹ *
        X.sourceWickProbeMass Y F j false a.probeSlot ⟨fieldAddress d a, i'⟩ w
          ((parent d a₀).weight κ b s t u) := by
    have hrow := originalColumn_row_eq X Y j d a₀ i u F w κ b s t
    have hm' := hmass F w ((parent d a₀).weight κ b s t u)
    have join {g x y p : ENNReal} (h₁ : p = g * x) (h₂ : x = y) :
        p = g * y := by rw [h₁, h₂]
    with_reducible exact join hrow hm'
  refine ⟨i', ?_, hscalar⟩
  with_reducible exact hi'

/-- Restoring a rooted column evaluates its original cutoff at the
moving first source anchor. The child index is the transported
occurrence, including the entire tuple of recursive requests. -/
theorem originalColumn_row_eq_rooted_restore (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) (u : Pt) :
    let a₀ := (rootedEquiv (u := 0) pivot).symm v
    let a := (rootedEquiv (u := u) pivot).symm v
    ∀ i : (childFamily X Y j d a₀).Ix,
      let p := a₀.probeSlot
      let ho := X.translateRemainder u j
      let hn := Y.translateRemainder u j
      let hm := X.translateRemainderChange Y u j
      let i₁ := translateFieldMarksFiber X Y j u p ho hn hm ⟨fieldAddress d a₀, i⟩
      ∃ i' : (childFamily X Y j d a).Ix, HEq i₁.2 i' ∧
        ∀ (F : Item5Cutoff)
          (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ),
          item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
            (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t u
            (originalColumn X Y j d a₀ i) =
          (d.external.factorial : ENNReal)⁻¹ *
            X.sourceWickProbeMass Y F j false a.probeSlot ⟨fieldAddress d a, i'⟩ w
              ((parent d a₀).weight κ b s t u) := by
  intro a₀ a
  have hs := (rooted_probeSlot_translate d pivot v u).symm
  have hlabel : IsTranslatedLabel a₀.probeSlot a.probeSlot u
      (@fieldAddress r m 0 d a₀) (@fieldAddress r m u d a) := by
    unfold IsTranslatedLabel
    exact (rooted_fieldAddress_restore d pivot v u).symm
  exact @originalColumn_row_eq_of_translatedLabel D r m X Y j d u a₀ a hs hlabel

end TiltedIsing.Impl.RG.Packet3.Item5BranchPlacementLabel
