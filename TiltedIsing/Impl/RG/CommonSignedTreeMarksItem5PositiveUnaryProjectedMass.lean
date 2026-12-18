-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestIndex

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryRequestMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryOccurrence
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryChildTransport

/-! # The original unary mass at an identified child occurrence -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress

open Item5RemainderSlot (trimOccurrenceMass)
open Item5ChildRequest

private theorem trimOccurrenceMass_eq_of_heq {A B : Item5AddressFamily}
    (hA : A = B) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) {a : A.Ix} {b : B.Ix} (h : HEq a b) :
    trimOccurrenceMass A F w W a = trimOccurrenceMass B F w W b := by
  subst B
  rw [eq_of_heq h]

private theorem unaryProductWithLinks_occurrenceMass_eq (A : Fin 1 → Item5AddressFamily)
    (c : ℂ) (ls : List Item5WickLink) (hls : ls = []) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (p : Fin 1) → (A p).Ix) :
    trimOccurrenceMass (((Item5AddressFamily.product A).scale c).withWickLinks ls) F w W v =
      ‖c‖ₑ * trimOccurrenceMass (A 0) F w W (v 0) := by
  subst ls
  have h (I : Item5AddressFamily) : I.withWickLinks [] = I := by cases I; rfl
  exact (trimOccurrenceMass_eq_of_heq (h _) F w W (HEq.rfl : HEq v v)).trans
    (unaryProduct_occurrenceMass A c F w W v)

/-- Evaluate the selected child of the original unary product using a
named identification of its sole request. No parent cutoff selection,
predecessor tag or segment weight changes in this comparison. -/
theorem unaryChildMass_eq_of_projected_request
    {D : KernelChart} {q n j : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (old new marked : Item5RemainderSlot → Item5AddressFamily)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (hk : addr.2.2.2.2 = .inl 0)
    (s : Item5RemainderSlot) (ζ : ℂ)
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unaryInheritedRequests s ζ)
    (v : (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix)
    (i : (marked s).Ix)
    (hi : HEq (v 0) (unaryInheritedMarkedIndex old new marked s ζ i)) :
    trimOccurrenceMass (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked)
      F w W v =
      ‖addr.wickFactor (D := D) H K Γ Γ' mask g g' l x‖ₑ *
        (‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W i) := by
  let B := addressList old new marked none (unaryInheritedRequests s ζ)
  have hmark : trimOccurrenceMass B F w W (unaryInheritedMarkedIndex old new marked s ζ i) =
      ‖ζ‖ₑ * trimOccurrenceMass (marked s) F w W i := by
    let L := unaryInheritedRequests s ζ
    let J (p : Fin 3) := addressFamily old new marked none (L.get p)
    exact (bindUniv_occurrenceMass J F w W ⟨2, i⟩).trans (scale_occurrenceMass (marked s) ζ F w W i)
  have hnil : item5WickLinks j addr.2.1.2.val
      (Prod.snd ∘ jetKernelOneStepOccurrences addr.2.2.1 l x) = [] := by
    apply List.length_eq_zero_iff.mp
    exact List.length_ofFn.trans
      (renormalizedVertexBBF_residual_degree addr.2.1.1.property addr.2.1.2.val).1
  unfold addressChildren at v ⊢
  dsimp only at v ⊢
  refine (unaryProductWithLinks_occurrenceMass_eq _ _ _ hnil F w W v).trans ?_
  apply congrArg (_ * ·)
  refine (trimOccurrenceMass_eq_of_heq ?_ F w W hi).trans hmark
  simp only [hk, decide_true, Bool.true_eq_false, and_false, ite_false, ha]

/-- Restore the actual marked predecessor at the translated query
before evaluating its absolute unary mass. Translation keeps the
third request and the original cutoff selection on that predecessor. -/
theorem unaryChildMass_translate_eq_of_projected_request
    {D : KernelChart} {q n j : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    {e : SourceWord} (addr : Item5CenteredAddress a e) (t : Pt)
    (H K : Hist j) (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    {old new marked : Item5RemainderSlot → Item5AddressFamily}
    (ho : Item5SlotTransport old t) (hn : Item5SlotTransport new t)
    (hm : Item5SlotTransport marked t) (hk : addr.2.2.2.2 = .inl 0)
    (s : Item5RemainderSlot) (ζ ζ' : ℂ)
    (ha : addr.childRequests (D := D) H K Γ Γ' mask l x 0 = unaryInheritedRequests s ζ)
    (hb : ((translateWord t) addr).childRequests (D := D) H K Γ Γ' mask l (fun k => x k + t) 0 =
      unaryInheritedRequests (s.translateSources t) ζ')
    (v : (addr.addressChildren (D := D) H K Γ Γ' mask g g' l x old new marked).Ix)
    (i : (marked s).Ix) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let S (r : List Item5ChildRequest) := (addressList old new marked none r).Ix
    let moved := addr.translateChildAddresses (D := D) t H K Γ Γ' mask g g' l x ho hn hm v
    let addr' := (translateWord t) addr
    let x' := fun k => x k + t
    HEq (v 0) ((Equiv.cast (congrArg S ha)).symm (unaryInheritedMarkedIndex old new marked s ζ i)) →
    trimOccurrenceMass (addr'.addressChildren (D := D) H K Γ Γ' mask g g' l x' old new marked)
      F w W moved = ‖addr'.wickFactor (D := D) H K Γ Γ' mask g g' l x'‖ₑ *
        (‖ζ'‖ₑ * trimOccurrenceMass (marked (s.translateSources t)) F w W (hm s i)) := by
  intro S moved addr' x' h
  let b := unaryInheritedMarkedIndex old new marked (s.translateSources t) ζ' (hm s i)
  have hreq : HEq (moved 0) ((Equiv.cast (congrArg S hb)).symm b) :=
    addr.translateChildAddresses_unary_marked_apply t H K Γ Γ' mask g g' l x ho hn hm hk
      s ζ ζ' ha hb v i h
  have hcast : HEq ((Equiv.cast (congrArg S hb)).symm b) b := by
    change HEq (cast (congrArg S hb).symm b) b
    exact cast_heq _ _
  have hk' : addr'.2.2.2.2 = .inl 0 := hk
  exact addr'.unaryChildMass_eq_of_projected_request H K Γ Γ' mask g g' l x' old new marked
    F w W hk' (s.translateSources t) ζ' hb moved (hm s i) (hreq.trans hcast)

end TiltedIsing.Impl.RG.Packet3.Item5CenteredAddress
