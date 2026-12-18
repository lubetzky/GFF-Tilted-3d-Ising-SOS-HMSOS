-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateRequests

/-! # Composition of translation on ordered child occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

theorem item5TranslateSource_add (s t : Pt) (e : CoefficientRgEdge) :
    item5TranslateSource t (item5TranslateSource s e) = item5TranslateSource (s + t) e := by
  unfold item5TranslateSource
  rw [item5SourceAt_anchor, add_assoc]
  rfl

theorem item5TranslateSourceWord_add (s t : Pt) (e : SourceWord) :
    (e.map (item5TranslateSource s)).map (item5TranslateSource t) =
      e.map (item5TranslateSource (s + t)) := by
  rw [List.map_map]
  exact congrArg (fun f => e.map f) (funext (item5TranslateSource_add s t))

theorem Item5RemainderSlot.translateSources_add (p : Item5RemainderSlot) (s t : Pt) :
    (p.translateSources s).translateSources t = p.translateSources (s + t) := by
  rcases p with ⟨e, n, l, x⟩
  change (⟨(e.map (item5TranslateSource s)).map (item5TranslateSource t), n, l,
      fun i => x i + s + t⟩ : Item5RemainderSlot) =
    ⟨e.map (item5TranslateSource (s + t)), n, l, fun i => x i + (s + t)⟩
  rw [item5TranslateSourceWord_add]
  exact congrArg (fun y => (⟨_, n, l, y⟩ : Item5RemainderSlot))
    (funext fun i => add_assoc (x i) s t)

/-- Consecutive translations act on the same recursive occurrence as their
sum, after identifying the translated slots. -/
@[expose] def Item5SlotTransport.Composes {A : Item5RemainderSlot → Item5AddressFamily}
    {s t : Pt} (S : Item5SlotTransport A s) (T : Item5SlotTransport A t)
    (U : Item5SlotTransport A (s + t)) : Prop :=
  ∀ p (i : (A p).Ix), HEq (T (p.translateSources s) (S p i)) (U p i)

namespace Item5ChildRequest

/-- The ordered request shape is preserved under consecutive translations. -/
theorem Translated.comp {s t : Pt} {a b c : Item5ChildRequest}
    (h : Translated s a b) (k : Translated t b c) : Translated (s + t) a c := by
  cases h <;> cases k
  · exact .localTerm ..
  · rw [Item5RemainderSlot.translateSources_add]
    exact .old ..
  · rw [Item5RemainderSlot.translateSources_add]
    exact .new ..
  · rw [Item5RemainderSlot.translateSources_add]
    exact .marked ..

/-- Applying two compatible recursive transports to one request preserves
the selected occurrence of that request. -/
theorem translateAddress_comp_of_composes
    {A B C : Item5RemainderSlot → Item5AddressFamily} {s t : Pt}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t))
    (Bs : Item5SlotTransport B s) (Bt : Item5SlotTransport B t)
    (Bst : Item5SlotTransport B (s + t))
    (Cs : Item5SlotTransport C s) (Ct : Item5SlotTransport C t)
    (Cst : Item5SlotTransport C (s + t))
    (hA : As.Composes At Ast) (hB : Bs.Composes Bt Bst) (hC : Cs.Composes Ct Cst)
    (x y z : Option ℕ) {a b c : Item5ChildRequest}
    (hs : Translated s a b) (ht : Translated t b c) (hst : Translated (s + t) a c)
    (i : (addressFamily A B C x a).Ix) :
    HEq (translateAddress At Bt Ct y z ht (translateAddress As Bs Cs x y hs i))
      (translateAddress Ast Bst Cst x z hst i) := by
  cases hs <;> cases ht
  · cases x <;> cases y <;> cases z <;> rfl
  · rename_i p _ _ _
    cases x <;> cases y <;> cases z <;>
      (change HEq (At (p.translateSources s) (As p i)) _
       refine HEq.trans (hA p i) ?_
       generalize hh : (p.translateSources s).translateSources t = q at hst ⊢
       have hp : q = p.translateSources (s + t) := hh.symm.trans (p.translateSources_add s t)
       clear hh
       subst q
       rfl)
  · rename_i p _ _ _
    cases x <;> cases y <;> cases z <;>
      (change HEq (Bt (p.translateSources s) (Bs p i)) _
       refine HEq.trans (hB p i) ?_
       generalize hh : (p.translateSources s).translateSources t = q at hst ⊢
       have hp : q = p.translateSources (s + t) := hh.symm.trans (p.translateSources_add s t)
       clear hh
       subst q
       rfl)
  · rename_i p _ _ _
    cases x <;> cases y <;> cases z <;>
      (change HEq (Ct (p.translateSources s) (Cs p i)) _
       refine HEq.trans (hC p i) ?_
       generalize hh : (p.translateSources s).translateSources t = q at hst ⊢
       have hp : q = p.translateSources (s + t) := hh.symm.trans (p.translateSources_add s t)
       clear hh
       subst q
       rfl)

private theorem sigmaCongr_apply_comp {ι κ ν : Type} {A : ι → Type} {B : κ → Type}
    {C : ν → Type} (e : ι ≃ κ) (f : κ ≃ ν) (g : ι ≃ ν)
    (E : ∀ i, A i ≃ B (e i)) (F : ∀ i, B i ≃ C (f i)) (G : ∀ i, A i ≃ C (g i))
    (i : ι) (a : A i) (h : f (e i) = g i) (h' : HEq (F (e i) (E i a)) (G i a)) :
    Equiv.sigmaCongr f F (Equiv.sigmaCongr e E ⟨i, a⟩) = Equiv.sigmaCongr g G ⟨i, a⟩ :=
  Sigma.ext h h'

/-- Composition preserves the original position in the request list and
the recursive occurrence in that request. -/
theorem translateAddressList_comp_of_composes
    {A B C : Item5RemainderSlot → Item5AddressFamily} {s t : Pt}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t))
    (Bs : Item5SlotTransport B s) (Bt : Item5SlotTransport B t)
    (Bst : Item5SlotTransport B (s + t))
    (Cs : Item5SlotTransport C s) (Ct : Item5SlotTransport C t)
    (Cst : Item5SlotTransport C (s + t))
    (hA : As.Composes At Ast) (hB : Bs.Composes Bt Bst) (hC : Cs.Composes Ct Cst)
    (x y z : Option ℕ) {a b c : List Item5ChildRequest}
    (hs : List.Forall₂ (Translated s) a b) (ht : List.Forall₂ (Translated t) b c)
    (hst : List.Forall₂ (Translated (s + t)) a c)
    (i : (addressList A B C x a).Ix) :
    translateAddressList At Bt Ct y z ht (translateAddressList As Bs Cs x y hs i) =
      translateAddressList Ast Bst Cst x z hst i := by
  rcases i with ⟨k, i⟩
  unfold translateAddressList
  apply sigmaCongr_apply_comp
  · exact Fin.ext rfl
  · exact translateAddress_comp_of_composes As At Ast Bs Bt Bst Cs Ct Cst hA hB hC x y z _ _ _ i

end Item5ChildRequest

end TiltedIsing.Impl.RG.Packet3
