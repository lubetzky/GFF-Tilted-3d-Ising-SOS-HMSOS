-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopAnchoring
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOutputOrder
import Mathlib.Tactic

/-! # Ordered external choices in the first printed shell

The determinant on the slow fields changes sign under a permutation
of the retained slots. The external shuffle changes by the same sign.
Thus the factorial introduced by alternating the native output cancels
the number of orders of each printed selection.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

private theorem sum_embeddings_eq_factorial_sum_increasing {α : Type*} [Fintype α]
    [LinearOrder α] {n : ℕ} (f : (Fin n ↪ α) → ℂ)
    (hf : ∀ e (σ : Equiv.Perm (Fin n)), f (σ.toEmbedding.trans e) = f e) :
    (∑ e, f e) = (n.factorial : ℂ) *
      ∑ e ∈ Finset.univ.filter (fun e : Fin n ↪ α => StrictMono e), f e := by
  classical
  let Sorted := {e : Fin n ↪ α // StrictMono e}
  let appendOrder : Sorted × Equiv.Perm (Fin n) → (Fin n ↪ α) :=
    fun ⟨e, σ⟩ => σ.toEmbedding.trans e.val
  have sameRange (a b : Sorted) (σ τ : Equiv.Perm (Fin n))
      (h : appendOrder (a, σ) = appendOrder (b, τ)) :
      Set.range a.val = Set.range b.val := by
    have he := congrArg (fun (e : Fin n ↪ α) => Set.range e) h
    simpa only [appendOrder, Function.Embedding.coe_trans, Equiv.coe_toEmbedding,
      Set.range_comp, Equiv.range_eq_univ, Set.image_univ] using he
  have hi : Function.Injective appendOrder := by
    rintro ⟨a, σ⟩ ⟨b, τ⟩ h
    have hab : a = b := Subtype.ext (Function.Embedding.ext_iff.mpr fun i =>
      congrFun ((a.property.range_inj_of_wellFoundedLT b.property).mp (sameRange a b σ τ h)) i)
    subst b
    refine Prod.ext rfl (Equiv.ext fun i => a.val.injective ?_)
    exact congrArg (fun e : Fin n ↪ α => e i) h
  have hs : Function.Surjective appendOrder := by
    intro e
    let s : Finset α := Finset.univ.map e
    have hs : s.card = n := by simp [s]
    let order := s.orderIsoOfFin hs
    let r : Fin n → s := fun i => ⟨e i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hr : Function.Bijective r := by
      refine ⟨fun i j h => e.injective (congrArg Subtype.val h), ?_⟩
      intro ⟨x, hx⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx
      exact ⟨i, Subtype.ext hi⟩
    let σ : Equiv.Perm (Fin n) := (Equiv.ofBijective r hr).trans order.toEquiv.symm
    let sorted : Sorted := ⟨(s.orderEmbOfFin hs).toEmbedding, (s.orderEmbOfFin hs).strictMono⟩
    refine ⟨(sorted, σ), Function.Embedding.ext fun i => ?_⟩
    change (↑(order (order.symm (r i))) : α) = e i
    rw [order.apply_symm_apply]
  have he := Fintype.sum_equiv (Equiv.ofBijective appendOrder ⟨hi, hs⟩)
    (fun p : Sorted × Equiv.Perm (Fin n) => f p.1.val) f
    (fun p => (hf p.1.val p.2).symm)
  rw [← he, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  exact congrArg ((n.factorial : ℂ) * ·)
    (Finset.sum_subtype _ (fun e => by simp) f).symm

private theorem wordSymbol_permute {n : ℕ} (field : Fin n → PlaneField)
    (c : Fin n → Fin 4) (k : Fin n → Momentum) (σ : Equiv.Perm (Fin n)) :
    wordSymbol (field ∘ σ) c k = ((Equiv.Perm.sign σ : ℤ) : ℂ) * wordSymbol field c k := by
  unfold wordSymbol
  exact Matrix.det_permute σ (Matrix.of fun i t => fieldSymbol (c t) (k t) (field i))

private abbrev selectionDatum {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) : PlaneWickDatum (s + 1) d :=
  ⟨degree, e, fun _ => (0, 0)⟩

/-- The fast part of the fixed-placement polynomial of (6.58),
pp. 58–59, for one ordered embedding and its signed exterior test. -/
noncomputable def topSelectionSymbol {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (field : PlaneSlot degree → PlaneField) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  let D : PlaneWickDatum (s + 1) d := ⟨degree, e, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  if fast.isEmpty then 0 else
    planeExternalSign D * planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast field *
      wordSymbol (field ∘ e) c k

private theorem topSelectionSymbol_permute {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (field : PlaneSlot degree → PlaneField) (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    topSelectionSymbol field (σ.toEmbedding.trans e) c k = topSelectionSymbol field e c k := by
  let D := selectionDatum e
  have hfast := planeInternalSlots_permute_output D σ
  have hsign := planeExternalSign_permute_output D σ
  change (planeInternalSlots (selectionDatum (σ.toEmbedding.trans e))) =
    planeInternalSlots D at hfast
  change planeExternalSign (selectionDatum (σ.toEmbedding.trans e)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeExternalSign D at hsign
  change topSelectionSymbol field (σ.toEmbedding.trans e) c k =
    topSelectionSymbol field e c k
  unfold topSelectionSymbol
  dsimp only
  rw [hfast, hsign, show field ∘ (σ.toEmbedding.trans e) = (field ∘ e) ∘ σ from rfl,
    wordSymbol_permute]
  split_ifs
  · rfl
  · let z : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
    have hz : z * z = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [z, h]
    calc
      _ = (z * z) * (planeExternalSign D *
          planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst (planeInternalSlots D) field *
          wordSymbol (field ∘ e) c k) := by ring
      _ = _ := by rw [hz, one_mul]

/-- In the fixed-placement test from (6.58), pp. 58–59, summing over
all ordered embeddings with inverse outgoing factorial gives the
same symbol as selecting each increasing slow subsequence once. -/
theorem topSelectionSymbol_sum_increasing {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (field : PlaneSlot degree → PlaneField) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) :
    (∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
        StrictMono fun i => (planeSlots degree).idxOf (e i)), topSelectionSymbol field e c k) =
      (((2 * (d + 1)).factorial : ℂ)⁻¹) * ∑ e, topSelectionSymbol field e c k := by
  classical
  let idx := fun b : PlaneSlot degree => (planeSlots degree).idxOf b
  have hidx : Function.Injective idx := fun b _ h => (List.idxOf_inj (planeSlots_mem b)).mp h
  let slotOrder : LinearOrder (PlaneSlot degree) := LinearOrder.lift' idx hidx
  have h := sum_embeddings_eq_factorial_sum_increasing
    (fun e => topSelectionSymbol field e c k) (fun e σ => topSelectionSymbol_permute field e c k σ)
  have hf : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [h, ← mul_assoc, inv_mul_cancel₀ hf, one_mul]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
