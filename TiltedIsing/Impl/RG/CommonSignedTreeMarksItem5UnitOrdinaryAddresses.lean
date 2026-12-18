-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySourceIndependence
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressPrefix
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteUnitSource

/-! # Transport of ordinary occurrence masses to a unit-inserted prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_bind_congr {I : Type} (window : Item5Cutoff → Finset I)
    {A B : I → Item5AddressFamily} (h : ∀ i, A i = B i) :
    Item5AddressFamily.bind window A = Item5AddressFamily.bind window B :=
  congrArg (Item5AddressFamily.bind window) (funext h)

private theorem item5_scale_congr (z : ℂ) {A B : Item5AddressFamily} (h : A = B) :
    A.scale z = B.scale z := congrArg (Item5AddressFamily.scale z) h

namespace Item5RemainderSlot

private theorem canonicalProbe_empty (D : KernelChart) (j n : ℕ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Item5OrdinaryTrimAddress) :
    (Item5OrdinaryTrimAddress.canonicalProbe D j n l x i).slot.word = [] := by
  cases i <;> rfl

end Item5RemainderSlot

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem withUnitSource_addressField_nil_congr (P : Item5PrimitivePrefix D)
    (j k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) {n : ℕ} (l : Fin n → JetLeg)
    (x : Fin n → Pt) (A A' : Item5RemainderSlot → Item5AddressFamily)
    (hA : ∀ s, s.word = [] → A s = A' s) :
    (P.withUnitSource k e v w).addressField j ⟨[], n, l, x⟩ A =
      P.addressField j ⟨[], n, l, x⟩ A' := by
  unfold addressField
  apply item5_bind_congr
  intro c
  cases c <;> dsimp only
  · unfold Item5CarryPart.addressFamily
    apply item5_bind_congr
    intro i
    cases i with
    | inl _ => rw [hA _ rfl]; rfl
    | inr _ => rfl
  · cases n <;>
      simp only [addressFieldRows, Item5RemainderSlot.exteriorProbe] <;>
      apply item5_bind_congr <;>
      intro π <;>
      apply item5_scale_congr <;>
      apply item5_bind_congr <;>
      intro i <;>
      exact i.2.addressChildren_nil_congr _ _ _ _ _ _ _ A A' hA

private theorem withUnitSource_addressFieldChange_nil_congr (P Q : Item5PrimitivePrefix D)
    (j k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) {n : ℕ} (l : Fin n → JetLeg)
    (x : Fin n → Pt) (A B C A' B' C' : Item5RemainderSlot → Item5AddressFamily)
    (hA : ∀ s, s.word = [] → A s = A' s)
    (hB : ∀ s, s.word = [] → B s = B' s)
    (hC : ∀ s, s.word = [] → C s = C' s) :
    (P.withUnitSource k e v w).addressFieldChange (Q.withUnitSource k e v w)
      j ⟨[], n, l, x⟩ A B C = P.addressFieldChange Q j ⟨[], n, l, x⟩ A' B' C' := by
  unfold addressFieldChange
  apply item5_bind_congr
  intro c
  cases c <;> dsimp only
  · unfold Item5CarryMark.addressFamily
    apply item5_bind_congr
    intro i
    rcases i with _ | (_ | _)
    · rw [hC _ rfl]; rfl
    · rw [hA _ rfl]; rfl
    · rfl
  · cases n <;>
      simp only [addressFieldMarks, Item5RemainderSlot.exteriorProbe] <;>
      apply item5_bind_congr <;>
      intro π <;>
      apply item5_scale_congr <;>
      apply item5_bind_congr <;>
      intro i <;>
      exact i.2.addressChildren_nil_congr _ _ _ _ _ _ _ _ _ _ _ A B C A' B' C' hA hB hC

/-- Unit insertion preserves the entire ordinary occurrence family on
every cutoff, including the coefficient and both types of path segment. -/
theorem withUnitSource_addressRemainder_nil (P : Item5PrimitivePrefix D)
    (j k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    (s : Item5RemainderSlot) (hs : s.word = []) :
    (P.withUnitSource k e v w).addressRemainder j s = P.addressRemainder j s := by
  induction j generalizing s with
  | zero =>
    rcases s with ⟨word, _, _, _⟩
    dsimp only at hs
    subst word
    rfl
  | succ j ih =>
    rcases s with ⟨word, n, l, x⟩
    dsimp only at hs
    subst word
    simp only [addressRemainder]
    apply item5_bind_congr
    intro i
    apply item5_scale_congr
    let p := Item5OrdinaryTrimAddress.canonicalProbe D j n l x i
    have hp : p.slot.word = [] := Item5RemainderSlot.canonicalProbe_empty D j n l x i
    change (P.withUnitSource k e v w).addressField j p.slot _ = P.addressField j p.slot _
    rcases p with ⟨⟨word, _, _, _⟩, _⟩
    dsimp only at hp
    subst word
    exact withUnitSource_addressField_nil_congr P j k e v w _ _ _ _ ih

/-- Unit insertion preserves the ordinary marked occurrence family on
every cutoff. Thus the ordinary predecessor bounds can be reused for
each chronological switch in the factored observation. -/
theorem withUnitSource_addressRemainderChange_nil (P Q : Item5PrimitivePrefix D)
    (j k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
    (s : Item5RemainderSlot) (hs : s.word = []) :
    (P.withUnitSource k e v w).addressRemainderChange (Q.withUnitSource k e v w) j s =
      P.addressRemainderChange Q j s := by
  induction j generalizing s with
  | zero =>
    rcases s with ⟨word, _, _, _⟩
    dsimp only at hs
    subst word
    rfl
  | succ j ih =>
    rcases s with ⟨word, n, l, x⟩
    dsimp only at hs
    subst word
    simp only [addressRemainderChange]
    apply item5_bind_congr
    intro i
    apply item5_scale_congr
    let p := Item5OrdinaryTrimAddress.canonicalProbe D j n l x i
    have hp : p.slot.word = [] := Item5RemainderSlot.canonicalProbe_empty D j n l x i
    change (P.withUnitSource k e v w).addressFieldChange (Q.withUnitSource k e v w)
      j p.slot _ _ _ = P.addressFieldChange Q j p.slot _ _ _
    rcases p with ⟨⟨word, _, _, _⟩, _⟩
    dsimp only at hp
    subst word
    exact withUnitSource_addressFieldChange_nil_congr P Q j k e v w _ _ _ _ _ _ _ _
      (P.withUnitSource_addressRemainder_nil j k e v w)
      (Q.withUnitSource_addressRemainder_nil j k e v w) ih

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
