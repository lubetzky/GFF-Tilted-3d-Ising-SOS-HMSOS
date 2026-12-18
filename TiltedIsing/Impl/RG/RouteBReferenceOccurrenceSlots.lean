-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceAddress
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedPlaneRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
import Mathlib.Data.List.Sort
import Mathlib.Order.Preorder.Finite

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Turn a production allocation into the plane occurrence's ordered
source slots. The index records the occurrence and its child ordinal,
including when multiple source slots have the same edge. -/
@[expose] def routeBSourceSlots {s : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin s) :
    Fin e.length ≃ Σ i, Fin (subword e owner i).length :=
  ((Equiv.sigmaCongrRight (item5SubwordSlotEquiv e owner)).trans
    (Equiv.sigmaFiberEquiv owner)).symm

/-- The slot enumeration of a single child is in the original order
of the labelled source occurrences. -/
theorem routeBSourceSlots_ordered {s : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin s) (i : Fin s) :
    StrictMono (fun k => (routeBSourceSlots e owner).symm ⟨i, k⟩) := by
  have h : (item5AllocationSlots owner i).Pairwise (fun a b => a.val < b.val) := by
    unfold item5AllocationSlots
    refine (List.sortedLT_finRange e.length).pairwise.filterMap _ ?_
    intro a b hab c hc d hd
    by_cases hₐ : owner a = i <;> by_cases hᵦ : owner b = i <;>
      simp only [hₐ, hᵦ, dite_true, dite_false, Option.some.injEq, reduceCtorEq] at hc hd
    rw [← hc, ← hd]
    exact hab
  intro a b hab
  let ha : a.val < (item5AllocationSlots owner i).length := by
    simpa only [item5_subword_eq_allocationSlots, List.length_map] using a.isLt
  let hb : b.val < (item5AllocationSlots owner i).length := by
    simpa only [item5_subword_eq_allocationSlots, List.length_map] using b.isLt
  change ((item5AllocationSlots owner i).get ⟨a.val, ha⟩).val <
    ((item5AllocationSlots owner i).get ⟨b.val, hb⟩).val
  exact h.rel_get_of_lt hab

/-- A plane source slot names the same physical edge as the production
subword at the corresponding child ordinal. -/
theorem routeBSourceSlots_get {s : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin s) (i : Fin s) (k : Fin (subword e owner i).length) :
    e.get ((routeBSourceSlots e owner).symm ⟨i, k⟩) = (subword e owner i).get k :=
  (item5_get_subwordSlotEquiv e owner i k).symm

/-- The source part of a plane shape recovers its production allocation
by reading the child component in each global slot. -/
theorem routeBSourceSlots_owner {s : ℕ} (e : SourceWord)
    (owner : Fin e.length → Fin s) (k : Fin e.length) :
    (routeBSourceSlots e owner k).1 = owner k := rfl

/-- A shape's ordered list for one child agrees with the production
subword and its slot numbering. The length equality supplies the cast
between the two representations of the child list. -/
theorem routeBSelectedPlaneShape_sourceSlots {n : ℕ} {out : Fin n → SelectedPlaneLeg}
    (e : SourceWord) (d : SelectedPlaneShape (m := e.length) out) (i : Fin (d.r + 1)) :
    let owner := fun k => (d.sourceSlots k).1
    ∃ hlen : d.sources i = (subword e owner i).length,
      ∀ k : Fin (d.sources i),
        d.sourceSlots.symm ⟨i, k⟩ =
          (routeBSourceSlots e owner).symm ⟨i, Fin.cast hlen k⟩ := by
  intro owner
  let P : Fin (d.sources i) ≃ {a : Fin e.length // owner a = i} :=
    { toFun := fun k => ⟨d.sourceSlots.symm ⟨i,k⟩, by simp [owner]⟩
      invFun := fun a => Fin.cast (congrArg d.sources a.property) (d.sourceSlots a.val).2
      left_inv := by
        intro k
        apply Fin.ext
        exact congrArg (fun p : Σ v, Fin (d.sources v) => p.2.val)
          (d.sourceSlots.apply_symm_apply ⟨i,k⟩)
      right_inv := by
        intro a
        apply Subtype.ext
        apply d.sourceSlots.injective
        rw [Equiv.apply_symm_apply]
        cases h : d.sourceSlots a.val with
        | mk j k =>
          have hi : j = i := by simpa only [owner, h] using a.property
          subst j
          congr 1
          apply Fin.ext
          exact congrArg (fun p : Σ v, Fin (d.sources v) => p.2.val) h }
  let Q := item5SubwordSlotEquiv e owner i
  have hlen : d.sources i = (subword e owner i).length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (P.trans Q.symm)
  refine ⟨hlen, fun k => ?_⟩
  have hP : StrictMono (fun k => (P k).val) := d.sourceSlots_ordered i
  have hQ : StrictMono (fun k => (Q k).val) := routeBSourceSlots_ordered e owner i
  let H : Fin (d.sources i) → Fin (d.sources i) :=
    (Fin.cast hlen.symm) ∘ Q.symm ∘ P
  have hH : StrictMono H := by
    intro a b hab
    apply (Fin.cast_lt_cast hlen.symm).mpr
    apply hQ.lt_iff_lt.mp
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hP hab
  have h := congrArg (fun l => (Q (Fin.cast hlen l)).val) (hH.apply_eq (x := k))
  have hk : (P k).val = (Q (Fin.cast hlen k)).val := by
    simpa only [H, Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self,
      Equiv.apply_symm_apply] using h
  exact hk

/-- The production coefficient of a plane shape's allocation is fixed
by the local source degrees of that shape and the total source degree. -/
theorem routeBSelectedPlaneShape_sourceAllocationFactor {n : ℕ} {out : Fin n → SelectedPlaneLeg}
    (e : SourceWord) (d : SelectedPlaneShape (m := e.length) out) :
    (sourceAllocationFactor (fun k => (d.sourceSlots k).1) : ℂ) =
      (e.length.factorial : ℂ)⁻¹ * ∏ i, ((d.sources i).factorial : ℂ) := by
  rw [sourceAllocationFactor_eq_subword]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨hlen, _⟩ := routeBSelectedPlaneShape_sourceSlots e d i
  rw [hlen]

/-- With two marked slots and two vertices, putting the two labels on
one vertex has weight one. Splitting them between vertices has weight
one half. This ratio comes from source allocation, independent of Wick
signs or the common factorial for the two vertices. -/
theorem routeBSourceAllocationFactor_twoSlots :
    sourceAllocationFactor (fun _ : Fin 2 => (0 : Fin 2)) = 1 ∧
    sourceAllocationFactor (id : Fin 2 → Fin 2) = 1 / 2 := by
  haveI : IsEmpty {k : Fin 2 // (0 : Fin 2) = 1} := ⟨fun h => (by decide : (0 : Fin 2) ≠ 1) h.2⟩
  have h0 : Fintype.card {k : Fin 2 // (0 : Fin 2) = 0} = 2 := by simp
  have h1 : Fintype.card {k : Fin 2 // (0 : Fin 2) = 1} = 0 := Fintype.card_eq_zero
  constructor
  · norm_num [sourceAllocationFactor, Fin.prod_univ_two, h0, h1, Nat.factorial]
  · simp only [sourceAllocationFactor, id_eq, Fintype.card_subtype_eq, Nat.factorial_one,
      Nat.cast_one, Finset.prod_const_one]
    norm_num [Nat.factorial]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
