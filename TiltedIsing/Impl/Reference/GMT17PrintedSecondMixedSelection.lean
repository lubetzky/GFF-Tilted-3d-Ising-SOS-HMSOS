-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedOrderedParent
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
import Mathlib.Tactic

/-! # Mixed quadratic cancellation in the native ordered parent slots -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem planePfaffian_relabel {α β : Type*} (f : α → β) (C : β → β → ℂ)
    (fuel : ℕ) (l : List α) :
    planePfaffian (fun i j => C (f i) (f j)) fuel l = planePfaffian C fuel (l.map f) := by
  induction fuel generalizing l with
  | zero => cases l <;> rfl
  | succ fuel ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      simp only [planePfaffian, List.map_cons]
      refine Fintype.sum_equiv (finCongr (List.length_map f).symm) _ _ ?_
      intro i
      simp only [finCongr_apply, Fin.val_cast, List.get_eq_getElem, List.getElem_map, List.eraseIdx_map, ih]

private theorem groupedPfaffian_relabel {α β : Type*} {n : ℕ}
    (f : α → β) (C : Leg → Leg → ℂ) (v : β → Fin n) (fast : List α) (F : β → PlaneField) :
    planeGroupedConnectedPfaffian C (v ∘ f) fast (F ∘ f) =
      planeGroupedConnectedPfaffian C v (fast.map f) F := by
  unfold planeGroupedConnectedPfaffian
  simp only [List.length_map, Function.comp_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [planePfaffian_relabel f (fun b c =>
    if P.part (v b) = P.part (v c) then planeFieldCovariance C (F b) (F c) else 0)]

private def mixedSlotEquiv {s : ℕ} (degree : Fin (s + 1) → ℕ)
    (r : Fin (s + 1)) (hr : degree r = 0) :
    Fin 2 ⊕ {b : PlaneSlot degree // b.1 ≠ r} ≃ PlaneSlot degree :=
  ((finCongr (show 2 = 2 * (degree r + 1) by rw [hr])).trans
    (childSlotEquiv degree r).symm).sumCongr (Equiv.refl _) |>.trans
      (Equiv.sumCompl fun b : PlaneSlot degree => b.1 = r)

private theorem mixedSlotEquiv_inl_vertex {s : ℕ} (degree : Fin (s + 1) → ℕ)
    (r : Fin (s + 1)) (hr : degree r = 0) (i : Fin 2) :
    (mixedSlotEquiv degree r hr (Sum.inl i)).1 = r := rfl

private theorem mixedSlotEquiv_inr {s : ℕ} (degree : Fin (s + 1) → ℕ)
    (r : Fin (s + 1)) (hr : degree r = 0) (b : {b : PlaneSlot degree // b.1 ≠ r}) :
    mixedSlotEquiv degree r hr (Sum.inr b) = b.val := rfl

/-- Move just the specified quadratic child, preserving the parent's
input slot order. -/
def secondParentMoveMixedChild {s : ℕ} {degree : Fin (s + 1) → ℕ}
    (r : Fin (s + 1)) (hr : degree r = 0) (u : Fin 2 → Leg)
    (v : PlaneSlot degree → Leg) (x : Position) (b : PlaneSlot degree) : Leg :=
  if h : b.1 = r then
    secondMixedChildPlacedLeg u (fun _ : Unit => (0, 0)) x
      (Sum.inl (Fin.cast (by rw [h, hr]) b.2))
  else v b

private theorem moveMixedChild_relabel {s : ℕ} {degree : Fin (s + 1) → ℕ}
    (r : Fin (s + 1)) (hr : degree r = 0) (u : Fin 2 → Leg)
    (v : PlaneSlot degree → Leg) (x : Position) :
    secondParentMoveMixedChild r hr u v x ∘ mixedSlotEquiv degree r hr =
      secondMixedChildPlacedLeg u (fun b : {b : PlaneSlot degree // b.1 ≠ r} => v b.val) x := by
  funext b
  cases b with
  | inl i =>
    have h := mixedSlotEquiv_inl_vertex degree r hr i
    simp only [Function.comp_apply, secondParentMoveMixedChild, dite_eq_left h]
    rfl
  | inr b =>
    simp only [Function.comp_apply, mixedSlotEquiv_inr, secondParentMoveMixedChild,
      secondMixedChildPlacedLeg, Sum.elim_inr]
    exact dite_eq_right b.property

/-- One mixed quadratic child has zero phased translation sum in the
actual ordered parent symbol. Empty fast complements already give zero.
In the remaining case the signed Pfaffian stays inside the summand. -/
theorem secondMixedChild_parentOrderedSymbol_hasSum_zero {s d : ℕ}
    {degree : Fin (s + 1) → ℕ} (r : Fin (s + 1)) (hr : degree r = 0)
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (hz : ‖(z : ℂ)‖ < 1)
    (u : Fin 2 → Leg) (v : PlaneSlot degree → Leg) (hcolor : (u 0).2 ≠ (u 1).2)
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ j, (e j).1 = r → k j ∈ allowedModes 2) :
    HasSum (fun x : Position =>
      (fermiPhase (u 0).2 x * fermiPhase (u 1).2 x) *
        parentOrderedSymbol (dressedLine 1 z)
          (fun b => planeFieldAt (secondParentMoveMixedChild r hr u v x b)) e c k) 0 := by
  classical
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let F (x : Position) (b : PlaneSlot degree) := planeFieldAt (secondParentMoveMixedChild r hr u v x b)
  have hform (x : Position) : parentOrderedSymbol (dressedLine 1 z) (F x) e c k =
      if fast.isEmpty then 0 else
        planeExternalSign D * planeGroupedConnectedPfaffian (dressedLine 1 z) Sigma.fst fast (F x) *
          ∏ j, fieldSymbol (c j) (k j) (F x (e j)) := rfl
  by_cases hnil : fast = []
  · refine (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0).congr_fun fun x => ?_
    change _ * parentOrderedSymbol _ (F x) e c k = 0
    simp [hform, hnil]
  let E := mixedSlotEquiv degree r hr
  let fast' := fast.map E.symm
  let ext := e.trans E.symm.toEmbedding
  let V (x : Position) (b : Fin 2 ⊕ {b : PlaneSlot degree // b.1 ≠ r}) :=
    planeFieldAt (secondMixedChildPlacedLeg u (fun b : {b : PlaneSlot degree // b.1 ≠ r} => v b.val) x b)
  have hF (x : Position) : F x ∘ E = V x := by
    funext b
    exact congrArg planeFieldAt (congrFun (moveMixedChild_relabel r hr u v x) b)
  have hfast : fast'.Nodup :=
    ((planeSlots_nodup degree).filter _).map E.symm.injective
  have hne : fast' ≠ [] := fun h => hnil (List.map_eq_nil_iff.mp h)
  have hslow (b : Fin 2 ⊕ {b : PlaneSlot degree // b.1 ≠ r}) : b ∉ fast' ↔ b ∈ Set.range ext := by
    have hmem : b ∈ fast' ↔ E b ∈ fast := by simp [fast', Equiv.symm_apply_eq]
    rw [not_congr hmem]
    have hcomp : E b ∉ fast ↔ E b ∈ Set.range e := by
      simp only [fast, planeInternalSlots, List.mem_filter, planeSlots_mem, true_and,
        decide_eq_true_eq, not_not, D]
    rw [hcomp]
    exact ⟨fun ⟨j, hj⟩ => ⟨j, E.injective (by simpa [ext] using hj)⟩,
      fun ⟨j, hj⟩ => ⟨j, by simpa [ext] using congrArg E hj⟩⟩
  have hk' (j i) (h : ext j = Sum.inl i) : k j ∈ allowedModes 2 := by
    apply hk j
    have h' : e j = E (Sum.inl i) := by simpa [ext] using congrArg E h
    rw [h']
    exact mixedSlotEquiv_inl_vertex degree r hr i
  have hrest (b : {b : PlaneSlot degree // b.1 ≠ r}) : (E (Sum.inr b)).1 ≠ r :=
    b.property
  have H := (secondMixedChild_ordered_parent_translation_zero z hD hZ hz u
    (fun b : {b : PlaneSlot degree // b.1 ≠ r} => v b.val) hcolor (Sigma.fst ∘ E) r hrest
    fast' hfast hne ext hslow c k hk').mul_left (planeExternalSign D)
  rw [mul_zero] at H
  refine H.congr_fun fun x => ?_
  have hpf := groupedPfaffian_relabel E (dressedLine 1 z) Sigma.fst fast' (F x)
  have he : fast'.map E = fast := by simp [fast', List.map_map, Function.comp_def]
  rw [hF, he] at hpf
  have hfields (j : Fin (2 * (d + 1))) : V x (ext j) = F x (e j) := by
    rw [← hF]
    simp [ext]
  change _ * parentOrderedSymbol _ (F x) e c k =
    planeExternalSign D * (_ * (_ * ∏ j, fieldSymbol (c j) (k j) (V x (ext j))))
  simp only [hform, List.isEmpty_iff, hnil, ite_false, hfields]
  rw [hpf]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
