-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickLabelTransportComp
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TranslateField

/-! # Composition of recursive request transport at complete Wick labels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem requestList_hcomp_of_composes
    {A B C : Item5RemainderSlot → Item5AddressFamily} {s t : Pt}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t))
    (Bs : Item5SlotTransport B s) (Bt : Item5SlotTransport B t)
    (Bst : Item5SlotTransport B (s + t))
    (Cs : Item5SlotTransport C s) (Ct : Item5SlotTransport C t)
    (Cst : Item5SlotTransport C (s + t))
    (hA : As.Composes At Ast) (hB : Bs.Composes Bt Bst) (hC : Cs.Composes Ct Cst)
    (p q r u : Option ℕ × List Item5ChildRequest) (h : r = u)
    (hs : List.Forall₂ (Item5ChildRequest.Translated s) p.2 q.2)
    (ht : List.Forall₂ (Item5ChildRequest.Translated t) q.2 r.2)
    (hst : List.Forall₂ (Item5ChildRequest.Translated (s + t)) p.2 u.2)
    (i : (Item5ChildRequest.addressList A B C p.1 p.2).Ix) :
    HEq (Item5ChildRequest.translateAddressList At Bt Ct q.1 r.1 ht
      (Item5ChildRequest.translateAddressList As Bs Cs p.1 q.1 hs i))
      (Item5ChildRequest.translateAddressList Ast Bst Cst p.1 u.1 hst i) := by
  subst u
  exact heq_of_eq (Item5ChildRequest.translateAddressList_comp_of_composes
    As At Ast Bs Bt Bst Cs Ct Cst hA hB hC p.1 q.1 r.1 hs ht hst i)

namespace Item5CenteredAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

open Classical

private noncomputable def requestTable {e : SourceWord} (v : Item5CenteredAddress a e)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    Option ℕ × List Item5ChildRequest :=
  let selected : Bool := match v.2.2.2.2 with
    | .inl k => decide (i = k)
    | .inr _ => false
  (if j ≠ 0 ∧ subword e v.1 i = [] ∧ selected = false then some j else none,
    v.childRequests (D := D) H H' Γ Γ' mask l x i)

private theorem requestTable_congr {e f : SourceWord} (v : Item5CenteredAddress a e)
    (v' : Item5CenteredAddress a f) (he : e = f) (hv : HEq v v')
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) {x x' : Fin n → Pt} (hx : x = x') (i : Fin (r + 1)) :
    requestTable (D := D) v H H' Γ Γ' mask l x i =
      requestTable (D := D) v' H H' Γ Γ' mask l x' i := by
  subst f
  subst x'
  rw [eq_of_heq hv]

/-- Translating the full child tuple preserves each list position and
composes the recursive translation at every selected occurrence. -/
theorem translateChildAddresses_comp_of_composes {e : SourceWord}
    (v : Item5CenteredAddress a e) (s t : Pt)
    (H H' : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {A B C : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t))
    (Bs : Item5SlotTransport B s) (Bt : Item5SlotTransport B t)
    (Bst : Item5SlotTransport B (s + t))
    (Cs : Item5SlotTransport C s) (Ct : Item5SlotTransport C t)
    (Cst : Item5SlotTransport C (s + t))
    (hA : As.Composes At Ast) (hB : Bs.Composes Bt Bst) (hC : Cs.Composes Ct Cst)
    (w : (v.addressChildren (D := D) H H' Γ Γ' mask g g' l x A B C).Ix) :
    let vs := translateWord s v
    let xs := fun i => x i + s
    HEq (vs.translateChildAddresses (D := D) t H H' Γ Γ' mask g g' l xs At Bt Ct
      (v.translateChildAddresses (D := D) s H H' Γ Γ' mask g g' l x As Bs Cs w))
      (v.translateChildAddresses (D := D) (s + t) H H' Γ Γ' mask g g' l x Ast Bst Cst w) := by
  intro vs xs
  change HEq (fun i => _) (fun i => _)
  refine Function.hfunext rfl (fun i i' hi => ?_)
  obtain rfl : i = i' := eq_of_heq hi
  let table {f : SourceWord} (v : Item5CenteredAddress a f) (x : Fin n → Pt) :=
    requestTable (D := D) v H H' Γ Γ' mask l x i
  let p := table v x
  let q := table vs xs
  let r := table (translateWord t vs) (fun k => xs k + t)
  let u := table (translateWord (s + t) v) (fun k => x k + (s + t))
  have hru : r = u := requestTable_congr (D := D) _ _ (item5TranslateSourceWord_add s t e)
    (v.translateWord_add s t) H H' Γ Γ' mask l (funext fun k => add_assoc (x k) s t) i
  have hs := v.childRequests_translateWord (D := D) s H H' Γ Γ' mask l x i
  have ht := vs.childRequests_translateWord (D := D) t H H' Γ Γ' mask l xs i
  have hst := v.childRequests_translateWord (D := D) (s + t) H H' Γ Γ' mask l x i
  exact requestList_hcomp_of_composes As At Ast Bs Bt Bst Cs Ct Cst hA hB hC
    p q r u hru hs ht hst (w i)

end Item5CenteredAddress

namespace Item5CenteredUnmarkedAddress

variable {D : KernelChart} {r q n j : ℕ}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

open Classical

private noncomputable def requestTable {e : SourceWord} (v : Item5CenteredUnmarkedAddress a e)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (i : Fin (r + 1)) :
    Option ℕ × List Item5ChildRequest :=
  (if j ≠ 0 ∧ subword e v.1 i = [] then some j else none,
    v.childRequests (D := D) H Γ mask l x i)

private theorem requestTable_congr {e f : SourceWord} (v : Item5CenteredUnmarkedAddress a e)
    (v' : Item5CenteredUnmarkedAddress a f) (he : e = f) (hv : HEq v v')
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (l : Fin n → JetLeg) {x x' : Fin n → Pt} (hx : x = x') (i : Fin (r + 1)) :
    requestTable (D := D) v H Γ mask l x i =
      requestTable (D := D) v' H Γ mask l x' i := by
  subst f
  subst x'
  rw [eq_of_heq hv]

/-- A second shift of an untouched child tuple composes its recursive
transport while keeping the original list positions. -/
theorem translateChildAddresses_comp_of_composes {e : SourceWord}
    (v : Item5CenteredUnmarkedAddress a e) (s t : Pt)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {A : Item5RemainderSlot → Item5AddressFamily}
    (As : Item5SlotTransport A s) (At : Item5SlotTransport A t)
    (Ast : Item5SlotTransport A (s + t)) (hA : As.Composes At Ast)
    (w : (v.addressChildren (D := D) H Γ mask g l x A).Ix) :
    let vs := translateWord s v
    let xs := fun i => x i + s
    HEq (vs.translateChildAddresses (D := D) t H Γ mask g l xs At
      (v.translateChildAddresses (D := D) s H Γ mask g l x As w))
      (v.translateChildAddresses (D := D) (s + t) H Γ mask g l x Ast w) := by
  intro vs xs
  change HEq (fun i => _) (fun i => _)
  refine Function.hfunext rfl (fun i i' hi => ?_)
  obtain rfl : i = i' := eq_of_heq hi
  let table {f : SourceWord} (v : Item5CenteredUnmarkedAddress a f) (x : Fin n → Pt) :=
    requestTable (D := D) v H Γ mask l x i
  let p := table v x
  let q := table vs xs
  let r := table (translateWord t vs) (fun k => xs k + t)
  let u := table (translateWord (s + t) v) (fun k => x k + (s + t))
  have hru : r = u := requestTable_congr (D := D) _ _ (item5TranslateSourceWord_add s t e)
    (v.translateWord_add s t) H Γ mask l (funext fun k => add_assoc (x k) s t) i
  have hs := v.childRequests_translateWord (D := D) s H Γ mask l x i
  have ht := vs.childRequests_translateWord (D := D) t H Γ mask l xs i
  have hst := v.childRequests_translateWord (D := D) (s + t) H Γ mask l x i
  let idUnit (t : Pt) : Item5SlotTransport (fun _ => Item5AddressFamily.single 0) t :=
    fun _ => Equiv.refl Unit
  have hid : (idUnit s).Composes (idUnit t) (idUnit (s + t)) := by intro _ _; rfl
  exact requestList_hcomp_of_composes As At Ast (idUnit s) (idUnit t) (idUnit (s + t))
    (idUnit s) (idUnit t) (idUnit (s + t)) hA hid hid p q r u hru hs ht hst (w i)

end Item5CenteredUnmarkedAddress

end TiltedIsing.Impl.RG.Packet3
