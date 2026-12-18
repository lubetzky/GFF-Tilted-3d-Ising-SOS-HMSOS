-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionOrdering
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionFullHistory
import Mathlib.Tactic

/-! # Original occurrence labels for arbitrary-order quartic corrections -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

/-- In the original labels, the two contracted colour blocks precede the
four receiving labels. Their internal orders can differ from the native
canonical orders. -/
@[expose] def quarticCorrectionBlockRole (q : ℕ) (j : Fin (q+q+4)) : FirstTreeFieldRole :=
  if j.val < q then .fastBlack else if j.val < q+q then .fastWhite else .external

/-- The three original label blocks have sizes `q`, `q` and four. -/
theorem quarticCorrectionBlockRole_count (q : ℕ) :
    firstTreeRoleCount (quarticCorrectionBlockRole q) .fastBlack = q ∧
    firstTreeRoleCount (quarticCorrectionBlockRole q) .fastWhite = q ∧
    firstTreeRoleCount (quarticCorrectionBlockRole q) .external = 4 := by
  have hb (j : Fin (q+q+4)) : quarticCorrectionBlockRole q j = .fastBlack ↔ j.val < q := by
    unfold quarticCorrectionBlockRole
    split_ifs <;> simp_all
  have hw (j : Fin (q+q+4)) :
      quarticCorrectionBlockRole q j = .fastWhite ↔ q ≤ j.val ∧ j.val < q+q := by
    unfold quarticCorrectionBlockRole
    split_ifs <;> simp_all <;> omega
  have hx (j : Fin (q+q+4)) : quarticCorrectionBlockRole q j = .external ↔ q+q ≤ j.val := by
    unfold quarticCorrectionBlockRole
    split_ifs <;> simp_all <;> omega
  refine ⟨?_, ?_, ?_⟩
  · let e : {j : Fin (q+q+4) // quarticCorrectionBlockRole q j = .fastBlack} ≃ Fin q :=
      { toFun := fun j => ⟨j.val.val, (hb _).mp j.property⟩
        invFun := fun j => ⟨⟨j.val, by have := j.isLt; omega⟩, (hb _).mpr j.isLt⟩
        left_inv := fun _ => Subtype.ext (Fin.ext rfl)
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  · let e : {j : Fin (q+q+4) // quarticCorrectionBlockRole q j = .fastWhite} ≃ Fin q :=
      { toFun := fun j => ⟨j.val.val-q, by obtain ⟨_,_⟩ := (hw _).mp j.property; omega⟩
        invFun := fun j => ⟨⟨q+j.val, by have := j.isLt; omega⟩,
          (hw _).mpr (by have := j.isLt; simp only; omega)⟩
        left_inv := fun j => Subtype.ext (Fin.ext (by have := ((hw _).mp j.property).1; simp only; omega))
        right_inv := fun _ => Fin.ext (by simp) }
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)
  · let e : {j : Fin (q+q+4) // quarticCorrectionBlockRole q j = .external} ≃ Fin 4 :=
      { toFun := fun j => ⟨j.val.val-(q+q), by have := j.val.isLt; omega⟩
        invFun := fun j => ⟨Fin.natAdd (q+q) j, (hx _).mpr (by simp)⟩
        left_inv := fun j => Subtype.ext (Fin.ext (by have := (hx _).mp j.property; simp only [Fin.val_natAdd]; omega))
        right_inv := fun _ => Fin.ext (by simp) }
    exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- Canonical role selection reads the original label of each child slot. -/
theorem quarticCorrectionBlockRole_eq_at_order {r q : ℕ}
    (f retained : Fin r → ℕ) (select : JetKernelOneStepSelections f retained)
    (color : (i : Fin r) → Fin (f i) → Bool)
    (order : (Σ i : Fin r, Fin (f i)) ≃ Fin (q+q+4)) (leg : Fin (q+q+4) → JetLeg)
    (hB : ∀ j, j.val < q → (leg j).1.val % 2 = 0)
    (hW : ∀ j, q ≤ j.val → j.val < q+q → (leg j).1.val % 2 ≠ 0)
    (hkeep : ∀ i j, j ∈ (select i).val ↔ q+q ≤ (order ⟨i,j⟩).val)
    (hcolor : ∀ i j, color i j = decide ((leg (order ⟨i,j⟩)).1.val % 2 = 0))
    (a : Fin (Fintype.card (JetKernelOneStepInputSlots f))) :
    jetKernelOneStepInputRole select (fun i j => jetKernelOneStepColorRepresentative (color i j)) a =
      quarticCorrectionBlockRole q (order ((jetKernelOneStepInputEnum f).symm a)) := by
  let z := (jetKernelOneStepInputEnum f).symm a
  have hcol : (jetKernelOneStepColorRepresentative (color z.1 z.2)).1.val % 2 = 0 ↔
      (leg (order z)).1.val % 2 = 0 := by
    rw [hcolor]
    by_cases hc : (leg (order z)).1.val % 2 = 0 <;> simp [hc, jetKernelOneStepColorRepresentative]
  change (if z.2 ∈ (select z.1).val then .external
      else if (jetKernelOneStepColorRepresentative (color z.1 z.2)).1.val % 2 = 0
        then .fastBlack else .fastWhite) = quarticCorrectionBlockRole q (order z)
  rw [if_congr (hkeep z.1 z.2) rfl (if_congr hcol rfl rfl)]
  by_cases hb : (order z).val < q
  · have hne : ¬ q+q ≤ (order z).val := by omega
    simp [quarticCorrectionBlockRole, hb, hne, hB _ hb]
  · by_cases hw : (order z).val < q+q
    · simp [quarticCorrectionBlockRole, hb, hw, Nat.not_le.mpr hw, hW _ (Nat.le_of_not_gt hb) hw]
    · simp [quarticCorrectionBlockRole, hb, hw, Nat.le_of_not_gt hw]

/-- The physical correction datum constructed from the original ordered
children, keeping their original colour masks and selecting exactly the
last four original labels. -/
@[expose] noncomputable def physicalT3QuarticCorrectionDatum
    {r q : ℕ} (hr : 0 < r) (degree : Fin r → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin r, Fin (degree i + 2)) ≃ Fin (q+q+4))
    (leg : Fin (q+q+4) → JetLeg)
    (hB : ∀ j, j.val < q → (leg j).1.val % 2 = 0)
    (hW : ∀ j, q ≤ j.val → j.val < q+q → (leg j).1.val % 2 ≠ 0) :
    {d : JetKernelOneStepColorDatum r // d.pairs = q ∧ d.external = 4} := by
  let f (i : Fin r) := degree i + 2
  let keep (i : Fin r) := Finset.univ.filter fun j : Fin (f i) => q+q ≤ (order ⟨i,j⟩).val
  let select (i : Fin r) : {s : Finset (Fin (f i)) // s.card = (keep i).card} := ⟨keep i, rfl⟩
  let color (i : Fin r) (j : Fin (f i)) := decide ((leg (order ⟨i,j⟩)).1.val % 2 = 0)
  let E := (jetKernelOneStepInputEnum f).symm.trans order
  let role := jetKernelOneStepInputRole select
    (fun i j => jetKernelOneStepColorRepresentative (color i j))
  have hrole (a : Fin (Fintype.card (JetKernelOneStepInputSlots f))) :
      role a = quarticCorrectionBlockRole q (E a) :=
    quarticCorrectionBlockRole_eq_at_order f _ select color order leg hB hW
      (fun i j => by simp [select, keep]) (fun _ _ => rfl) a
  have hcount (roleName : FirstTreeFieldRole) :
      firstTreeRoleCount role roleName = firstTreeRoleCount (quarticCorrectionBlockRole q) roleName :=
    Fintype.card_congr (Equiv.subtypeEquiv E (fun a => by rw [hrole]))
  obtain ⟨hb, hw, he⟩ := quarticCorrectionBlockRole_count q
  have hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack :=
    ((hcount _).trans hw).trans ((hcount _).trans hb).symm
  let datum : JetKernelOneStepColorDatum r :=
    { arity_pos := hr
      degree := degree
      retained := fun i => (keep i).card
      selection := select
      color := color
      balanced := hbal
      nonconstant := ((hcount _).trans he).symm ▸ (by decide : 2 ≤ 4)
      even := even }
  exact ⟨datum, (hcount _).trans hb, (hcount _).trans he⟩

/-- The native colour mask is verified on the whole original child
word, including both contracted colours. -/
theorem physicalT3_quarticCorrectionDatum_mask
    {r q : ℕ} (hr : 0 < r) (degree : Fin r → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin r, Fin (degree i + 2)) ≃ Fin (q+q+4))
    (leg : Fin (q+q+4) → JetLeg)
    (hB : ∀ j, j.val < q → (leg j).1.val % 2 = 0)
    (hW : ∀ j, q ≤ j.val → j.val < q+q → (leg j).1.val % 2 ≠ 0) (i : Fin r) :
    let d := (physicalT3QuarticCorrectionDatum hr degree even order leg hB hW).val
    d.mask i (fun j => leg (order ⟨i, Fin.cast ((d.length i).trans (show d.degree i + 2 = degree i + 2 from rfl)) j⟩)) := by
  intro d j
  change _ ↔ decide ((leg (order ⟨i, Fin.cast (d.length i) j⟩)).1.val % 2 = 0) = true
  simp

/-- Every slot of the canonical colour datum retains the original
label and owner. The correspondence preserves the three blocks even
when several occurrences have the same physical site. -/
theorem physicalT3_quarticCorrectionDatum_occurrenceEquiv
    {r q : ℕ} (hr : 0 < r) (degree : Fin r → ℕ) (even : ∀ i, Even (degree i + 2))
    (order : (Σ i : Fin r, Fin (degree i + 2)) ≃ Fin (q+q+4))
    (leg : Fin (q+q+4) → JetLeg)
    (hB : ∀ j, j.val < q → (leg j).1.val % 2 = 0)
    (hW : ∀ j, q ≤ j.val → j.val < q+q → (leg j).1.val % 2 ≠ 0) :
    let d := (physicalT3QuarticCorrectionDatum hr degree even order leg hB hW).val
    ∃ e : Fin (d.pairs+d.pairs+d.external) ≃ Fin (q+q+4),
      (∀ i (j : Fin (d.family.words i).length),
        e ((d.family.words i).get j) = order ⟨i, Fin.cast ((d.length i).trans
          (show d.degree i + 2 = degree i + 2 from rfl)) j⟩) ∧
      (∀ k, d.family.owner k = (order.symm (e k)).1) ∧
      (∀ i : Fin d.pairs,
        quarticCorrectionBlockRole q (e (Fin.castAdd d.external (Fin.castAdd d.pairs i))) = .fastBlack) ∧
      (∀ i : Fin d.pairs,
        quarticCorrectionBlockRole q (e (Fin.castAdd d.external (Fin.natAdd d.pairs i))) = .fastWhite) ∧
      (∀ i : Fin d.external,
        quarticCorrectionBlockRole q (e (Fin.natAdd (d.pairs+d.pairs) i)) = .external) := by
  intro d
  let f (i : Fin r) := d.degree i + 2
  let orderD : (Σ i : Fin r, Fin (f i)) ≃ Fin (q+q+4) := order
  let enum := jetKernelOneStepInputEnum f
  let role := jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))
  let A := firstTreeBalancedRoleEnum role d.balanced
  let E := enum.symm.trans orderD
  have hrole a : role a = quarticCorrectionBlockRole q (E a) := by
    apply quarticCorrectionBlockRole_eq_at_order f _ d.selection d.color orderD leg hB hW
    · intro i j
      change j ∈ Finset.univ.filter (fun j : Fin (f i) => q+q ≤ (orderD ⟨i,j⟩).val) ↔ _
      exact ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩⟩
    · exact fun _ _ => rfl
  refine ⟨A.trans E, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    let labels (k : Fin (f i)) := A.symm (enum ⟨i,k⟩)
    have hl : d.family.words i = List.ofFn labels :=
      List.map_ofFn (f := fun k : Fin (f i) => enum ⟨i,k⟩) (g := A.symm)
    have hget {l₁ l₂ : List (Fin (d.pairs+d.pairs+d.external))}
        (he : l₁ = l₂) (k : Fin l₁.length) :
        l₁.get k = l₂.get (Fin.cast (congrArg List.length he) k) := by
      subst l₂
      rfl
    have hj : (d.family.words i).get j = labels (Fin.cast (d.length i) j) :=
      (hget hl j).trans (List.get_ofFn labels _)
    rw [hj]
    let k : JetKernelOneStepInputSlots f := ⟨i, Fin.cast (d.length i) j⟩
    change E (A (A.symm (enum k))) = orderD k
    rw [A.apply_symm_apply]
    exact congrArg orderD (enum.symm_apply_apply k)
  · intro k
    exact congrArg Sigma.fst (orderD.symm_apply_apply (enum.symm (A k))).symm
  · intro i
    change quarticCorrectionBlockRole q (E (A _)) = _
    rw [← hrole]
    exact firstTreeBalancedRoleEnum_black role d.balanced i
  · intro i
    change quarticCorrectionBlockRole q (E (A _)) = _
    rw [← hrole]
    exact firstTreeBalancedRoleEnum_white role d.balanced i
  · intro i
    change quarticCorrectionBlockRole q (E (A _)) = _
    rw [← hrole]
    exact firstTreeBalancedRoleEnum_external role d.balanced i

end TiltedIsing.Impl.RG.Packet3
