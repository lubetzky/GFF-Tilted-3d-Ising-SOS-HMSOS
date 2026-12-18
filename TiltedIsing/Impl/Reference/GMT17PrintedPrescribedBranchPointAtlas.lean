-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchConnectedCrossing
import Mathlib.Tactic

/-! # Finite routing data of a translated parent pairing -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The Fourier addresses of all the moving slots of one connected
pairing. It uses the same index for both ends of an internal moving
line and singles out exactly one crossing line. -/
theorem printedBranchPairing_pointAtlas {s d : ℕ} (D : PlaneWickDatum (s + 2) d)
    (t : ℂ × List (PlaneSlot D.degree × PlaneSlot D.degree))
    (ht : t ∈ pfaffianTerms (planeInternalSlots D).length (planeInternalSlots D))
    (hc : (pairingGraph Sigma.fst t.2).reachableSetoid = ⊤) (r : Fin (s + 2)) :
    let n := 2 * D.degree r + 1
    let Edge := Fin t.2.length
    let E := Equiv.ofBijective _ (printedBranchPairingOccurrences_bijective D t ht)
    ∃ (cross : Edge) (side : Fin 2)
      (e : Fin (n + 1) ≃ {b : PlaneSlot D.degree // b.1 = r})
      (_f : Fin (t.2.length - 1) ≃ {i : Edge // i ≠ cross})
      (_g : Fin (Fintype.card {i : Fin (2 * (d + 1)) // (D.external i).1 = r}) ≃
        {i : Fin (2 * (d + 1)) // (D.external i).1 = r}),
      (e 0).val = E (.inl (cross, side)) ∧ (E (.inl (cross, side.rev))).1 ≠ r ∧
      let Left := {i : Fin (t.2.length - 1) // (E (.inl ((_f i).val, 0))).1 = r}
      let Right := {i : Fin (t.2.length - 1) // (E (.inl ((_f i).val, 1))).1 = r}
      ∃ route : Fin n ≃ (Left ⊕ (Right ⊕ Fin (Fintype.card
        {i : Fin (2 * (d + 1)) // (D.external i).1 = r}))),
        (∀ i : Left, (e (route.symm (.inl i)).succ).val = E (.inl ((_f i.val).val, 0))) ∧
        (∀ i : Right, (e (route.symm (.inr (.inl i))).succ).val = E (.inl ((_f i.val).val, 1))) ∧
        (∀ i, (e (route.symm (.inr (.inr i))).succ).val = D.external (_g i).val) := by
  classical
  intro n Edge E
  let verticesNontrivial : Nontrivial (Fin (s + 2)) := Fintype.one_lt_card_iff_nontrivial.mp (by simp)
  obtain ⟨l, hl, hcross⟩ := pairingGraph_exists_crossing Sigma.fst t.2 hc r
  obtain ⟨cross, hpair⟩ := List.mem_iff_get.mp hl
  subst l
  have hMove :
      ∃ side : Fin 2, (E (.inl (cross, side))).1 = r ∧
        (E (.inl (cross, side.rev))).1 ≠ r := by
    rcases hcross with h | h
    · exact ⟨0, h.1, h.2⟩
    · exact ⟨1, h.1, h.2⟩
  obtain ⟨side, hChosen, hFixed⟩ := hMove
  let b := E (.inl (cross, side))
  let b₀ : {b : PlaneSlot D.degree // b.1 = r} := ⟨b, hChosen⟩
  let I := {b : PlaneSlot D.degree // b.1 = r}
  let base : Fin (n + 1) ≃ I :=
    (finCongr (by dsimp [n]; omega)).trans
      { toFun := fun i => ⟨⟨r, i⟩, rfl⟩
        invFun := fun i => i.property ▸ i.val.2
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨⟨i, j⟩, h⟩; change i = r at h; subst i; rfl }
  let e := (Equiv.swap 0 (base.symm b₀)).trans base
  have h₀ : e 0 = b₀ := by simp [e]
  let L₀ := {i : Edge // i ≠ cross ∧ (E (.inl (i, 0))).1 = r}
  let R₀ := {i : Edge // i ≠ cross ∧ (E (.inl (i, 1))).1 = r}
  let S := {i : Fin (2 * (d + 1)) // (D.external i).1 = r}
  obtain ⟨A, hL, hR, hS⟩ := printedBranchPairing_route_of_crossing E
    (fun b : PlaneSlot D.degree => b.1 = r) cross side hFixed
  let f : Fin (t.2.length - 1) ≃ {i : Edge // i ≠ cross} :=
    let h : t.2.length - 1 + 1 = t.2.length := by have := cross.isLt; omega
    (finSuccAboveEquiv ((finCongr h).symm cross)).trans
      ((finCongr h).subtypeEquiv (fun i =>
        not_congr (by
          change i = (finCongr h).symm cross ↔ (finCongr h) i = cross
          exact Equiv.eq_symm_apply _)))
  let g : Fin (Fintype.card S) ≃ S := (Fintype.equivFin _).symm
  refine ⟨cross, side, e, f, g, congrArg Subtype.val h₀, hFixed, ?_⟩
  let Left := {i : Fin (t.2.length - 1) // (E (.inl ((f i).val, 0))).1 = r}
  let Right := {i : Fin (t.2.length - 1) // (E (.inl ((f i).val, 1))).1 = r}
  let unfoldSide (γ : Fin 2) :
      {i : Fin (t.2.length - 1) // (E (.inl ((f i).val, γ))).1 = r} ≃
        {i : Edge // i ≠ cross ∧ (E (.inl (i, γ))).1 = r} := by
    let A : {i : {i : Edge // i ≠ cross} // (E (.inl (i.val, γ))).1 = r} ≃
        {i : Edge // i ≠ cross ∧ (E (.inl (i, γ))).1 = r} :=
      { toFun := fun i => ⟨i.val.val, i.val.property, i.property⟩
        invFun := fun i => ⟨⟨i.val, i.property.1⟩, i.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (f.subtypeEquiv (fun _ => Iff.rfl)).trans A
  let H : (Left ⊕ (Right ⊕ Fin (Fintype.card S))) ≃ L₀ ⊕ (R₀ ⊕ S) :=
    (unfoldSide 0).sumCongr ((unfoldSide 1).sumCongr g)
  let inn : {p : I // p ≠ b₀} ≃ {p : PlaneSlot D.degree // p.1 = r ∧ p ≠ b} :=
      { toFun := fun i => ⟨i.val.val, i.val.property, fun q => i.property (Subtype.ext q)⟩
        invFun := fun i => ⟨⟨i.val, i.property.1⟩, fun q => i.property.2 (congrArg Subtype.val q)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let rest := (e.subtypeEquiv (p := fun i => i ≠ 0) (q := fun p => p ≠ b₀)
    (fun i => by rw [← h₀]; exact e.injective.ne_iff.symm)).trans inn
  let tail : Fin n ≃ {i : Fin (n + 1) // i ≠ 0} :=
    finSuccAboveEquiv 0
  let B := tail.trans rest
  let route := (B.trans A.symm).trans H.symm
  have hAddress (i : Left ⊕ (Right ⊕ Fin (Fintype.card S))) :
      (e (route.symm i).succ).val = (A (H i)).val := by
    have heq : B (route.symm i) = A (H i) := by
      change B (B.symm (A (H i))) = A (H i)
      exact B.apply_symm_apply _
    have hv : (e (tail (route.symm i)).val).val = (A (H i)).val := congrArg Subtype.val heq
    simpa only [tail, finSuccAboveEquiv_apply, Fin.succAbove_zero] using hv
  exact ⟨route, fun i => (hAddress (.inl i)).trans (hL _),
    fun i => (hAddress (.inr (.inl i))).trans (hR _),
    fun i => (hAddress (.inr (.inr i))).trans (hS _)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
