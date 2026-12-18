-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickChildTransportComp
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickChildProjection

/-! # Composition on a complete exterior probe fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

private theorem sigmaPair_heq {P K : Type} (J : P → K → Type)
    (I : (p : P) → (Σ k : K, J p k) → Type)
    {p q : P} (hp : p = q) (k : K) (a : J p k) (b : J q k) (hab : HEq a b)
    (v : I p ⟨k, a⟩) (w : I q ⟨k, b⟩) (hvw : HEq v w) :
    HEq (⟨⟨k, a⟩, v⟩ : Σ z, I p z) (⟨⟨k, b⟩, w⟩ : Σ z, I q z) := by
  subst q
  cases eq_of_heq hab
  cases eq_of_heq hvw
  rfl

/-- The original marked exterior fibre translates by composing each
child transport and moving the complete selected label by the total shift. -/
theorem translateFieldMarksFiber_comp_of_composes (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (s t : Pt) (p : Item5RemainderSlot)
    {A B C : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t))
    (Bs : Item5SlotTransport B s) (Bt : Item5SlotTransport B t)
    (Bst : Item5SlotTransport B (s + t))
    (Cs : Item5SlotTransport C s) (Ct : Item5SlotTransport C t)
    (Cst : Item5SlotTransport C (s + t))
    (hA : As.Composes At Ast) (hB : Bs.Composes Bt Bst) (hC : Cs.Composes Ct Cst)
    (v : fieldMarksIx X Y j A B C p) :
    HEq (translateFieldMarksFiber X Y j t (p.translateSources s) At Bt Ct
      (translateFieldMarksFiber X Y j s p As Bs Cs v))
      (translateFieldMarksFiber X Y j (s + t) p Ast Bst Cst v) := by
  rcases v with ⟨⟨c, a⟩, v⟩
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let l := fun i => p.legs (Fin.cast c.external_eq i)
  let x := fun i => p.positions (Fin.cast c.external_eq i)
  have ha := a.translateWord_add s t
  have hv := a.translateChildAddresses_comp_of_composes (D := D) s t H H' (X.source j) (Y.source j)
    c.datum.mask (X.paired j).value (Y.paired j).value l x
    As At Ast Bs Bt Bst Cs Ct Cst hA hB hC v
  let P := SourceWord × (Fin p.degree → Pt)
  let J (q : P) (c : Item5FieldColor p.degree) := Item5CenteredAddress c.datum.family q.1
  let I (q : P) (a : Σ c, J q c) :=
    (a.2.addressChildren (D := D) H H' (X.source j) (Y.source j) a.1.datum.mask
      (X.paired j).value (Y.paired j).value
      (fun i => p.legs (Fin.cast a.1.external_eq i))
      (fun i => q.2 (Fin.cast a.1.external_eq i)) A B C).Ix
  let p₂ : P := ((p.word.map (item5TranslateSource s)).map (item5TranslateSource t),
    fun i => p.positions i + s + t)
  let p₃ : P := (p.word.map (item5TranslateSource (s + t)), fun i => p.positions i + (s + t))
  have hp : p₂ = p₃ := Prod.ext (item5TranslateSourceWord_add s t p.word)
    (funext fun i => add_assoc (p.positions i) s t)
  exact sigmaPair_heq J I hp c _ _ ha _ _ hv

/-- The untouched fibre has the same compatibility at every chosen
color and complete Wick label. -/
theorem translateFieldRowsFiber_comp_of_composes (X : Item5PrimitivePrefix D)
    (j : ℕ) (s t : Pt) (p : Item5RemainderSlot)
    {A : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t)) (hA : As.Composes At Ast)
    (v : fieldRowsIx X j A p) :
    HEq (translateFieldRowsFiber X j t (p.translateSources s) At
      (translateFieldRowsFiber X j s p As v))
      (translateFieldRowsFiber X j (s + t) p Ast v) := by
  rcases v with ⟨⟨c, a⟩, v⟩
  let H : Hist j := fun i => X.history i.val
  let l := fun i => p.legs (Fin.cast c.external_eq i)
  let x := fun i => p.positions (Fin.cast c.external_eq i)
  have ha := a.translateWord_add s t
  have hv := a.translateChildAddresses_comp_of_composes (D := D) s t H (X.source j)
    c.datum.mask (X.paired j).value l x As At Ast hA v
  let P := SourceWord × (Fin p.degree → Pt)
  let J (q : P) (c : Item5FieldColor p.degree) := Item5CenteredUnmarkedAddress c.datum.family q.1
  let I (q : P) (a : Σ c, J q c) :=
    (a.2.addressChildren (D := D) H (X.source j) a.1.datum.mask (X.paired j).value
      (fun i => p.legs (Fin.cast a.1.external_eq i))
      (fun i => q.2 (Fin.cast a.1.external_eq i)) A).Ix
  let p₂ : P := ((p.word.map (item5TranslateSource s)).map (item5TranslateSource t),
    fun i => p.positions i + s + t)
  let p₃ : P := (p.word.map (item5TranslateSource (s + t)), fun i => p.positions i + (s + t))
  have hp : p₂ = p₃ := Prod.ext (item5TranslateSourceWord_add s t p.word)
    (funext fun i => add_assoc (p.positions i) s t)
  exact sigmaPair_heq J I hp c _ _ ha _ _ hv

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
