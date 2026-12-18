-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOrderedBlockEncoding
public import TiltedIsing.Impl.RG.ReferenceUVBlockLabelSum
import Mathlib.Tactic

/-! # Ordered incoming masses and the factorial of the arity -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem orderedIncoming_split_injective {r q B b : ℕ} :
    Function.Injective (fun z : ReferenceUVOrderedIncomingFamilies (Fin (r+q)) B b =>
      ((fun l : Fin r => referenceUV_orderedIncomingOwner z (finSumFinEquiv (.inl l))),
        (fun l : Fin q => referenceUV_orderedIncomingOwner z (finSumFinEquiv (.inr l))),
        fun i => (z.2 i).val.2)) := by
  intro x y he
  apply referenceUV_orderedIncomingEncoding_injective
  apply Prod.ext
  · funext l
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective l
    cases a with
    | inl j => exact congrFun (congrArg Prod.fst he) j
    | inr j => exact congrFun (congrArg (fun x => x.2.1) he) j
  · exact congrArg (fun x => x.2.2) he

private theorem arityOrdering_card {I : Type*} [Fintype I] (b : ℕ) :
    Nat.card (Fin b ≃ I) = if Fintype.card I = b then b.factorial else 0 := by
  classical
  split_ifs with hc
  · let e : I ≃ Fin b := Fintype.equivOfCardEq (by simpa using hc)
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl (Fin b)) e), Nat.card_perm, Nat.card_fin]
  · haveI : IsEmpty (Fin b ≃ I) := ⟨fun e => hc (by simpa using (Fintype.card_congr e).symm)⟩
    exact Nat.card_of_isEmpty

/-- Sum the products that use the marked factor once. -/
@[expose] noncomputable def referenceUV_markedAllocationProduct
    {I : Type} [Fintype I] (M D : I → ℝ≥0∞) : ℝ≥0∞ := by
  classical
  exact ∑ l : I, ∏ i : I, if i = l then D i else M i

/-- Relabeling the incoming occurrences preserves the marked sum. -/
theorem referenceUV_markedAllocationProduct_relabel
    {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (M D : J → ℝ≥0∞) :
    referenceUV_markedAllocationProduct (M ∘ e) (D ∘ e) =
      referenceUV_markedAllocationProduct M D := by
  classical
  unfold referenceUV_markedAllocationProduct
  calc
    _ = ∑ l : I, ∏ i : I, if e i = e l then D (e i) else M (e i) := by
      simp only [Equiv.apply_eq_iff_eq, Function.comp_apply]
    _ = ∑ l : I, ∏ i : J, if i = e l then D i else M i :=
      Finset.sum_congr rfl fun l _ => Equiv.prod_comp e (fun i => if i=e l then D i else M i)
    _ = _ := Equiv.sum_comp e (fun l => ∏ i : J, if i = l then D i else M i)

private theorem blockAllocations_le_of_relabeling
    {r q B : ℕ} (b : ℕ)
    (H : (I : Type) → [Fintype I] → (I → ℕ × ℕ × Fin (2*B+1)) → ℝ≥0∞)
    (hH : ∀ (I J : Type) [Fintype I] [Fintype J] (e : I ≃ J)
      (p : J → ℕ × ℕ × Fin (2*B+1)), H I (p ∘ e) = H J p) :
    let I := ReferenceUVIncomingBlock (Fin (r+q)) B
    letI : DecidablePred (fun S : Finset I => referenceUV_fullIncomingFamily S) := Classical.decPred _
    let A := {S : Finset I // referenceUV_fullIncomingFamily S}
    let weight := fun (S : A) =>
      let l := referenceUV_incomingBlockEnumeration S.val S.property
      ENNReal.ofReal ((∏ i : S.val, ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ)) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) *
        H S.val (fun i => (l.couplingOrder i, l.sourceOrder i, i.val.2))
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (b.factorial : ℝ≥0∞) * (∑ S : A, if S.val.card = b then weight S else 0) ≤
      ∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1), H (Fin b) (fun i => (e i,s i,f i)) := by
  classical
  intro I A weight R Q
  let O := ReferenceUVOrderedIncomingFamilies (Fin (r+q)) B b
  let E := (Fin r → Fin b) × (Fin q → Fin b) × (Fin b → Fin (2*B+1))
  let e : O → E := fun z =>
    ((fun l : Fin r => referenceUV_orderedIncomingOwner z (finSumFinEquiv (.inl l))),
      (fun l : Fin q => referenceUV_orderedIncomingOwner z (finSumFinEquiv (.inr l))),
      fun i => (z.2 i).val.2)
  let W {n : ℕ} (k : Fin b → ℕ) := ENNReal.ofReal ((∏ i, ((k i).factorial : ℝ))/(n.factorial : ℝ))
  let D₁ := referenceUV_labelAllocationDegrees (I := Fin b) (r := r)
  let D₂ := referenceUV_labelAllocationDegrees (I := Fin b) (r := q)
  let F := fun (k s : Fin b → ℕ) (f : Fin b → Fin (2*B+1)) => H (Fin b) (fun i => (k i,s i,f i))
  let G (x : E) := W (n := r) (D₁ x.1) * (W (n := q) (D₂ x.2.1) * F (D₁ x.1) (D₂ x.2.1) x.2.2)
  have hG (z : O) : G (e z) = weight z.1 := by
    let l := referenceUV_incomingBlockEnumeration z.1.val z.1.property
    have hR (i : Fin b) : D₁ (e z).1 i = l.couplingOrder (z.2 i) :=
      (referenceUV_orderedIncomingOwner_fiberCards z l i).1
    have hQ (i : Fin b) : D₂ (e z).2.1 i = l.sourceOrder (z.2 i) :=
      (referenceUV_orderedIncomingOwner_fiberCards z l i).2
    unfold G W F weight
    simp_rw [hR,hQ]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by positivity))]
    congr 1
    · congr 1
      rw [← mul_div_mul_comm, ← Finset.prod_mul_distrib]
      exact congrArg (fun x : ℝ => x / ((r.factorial : ℝ)*(q.factorial : ℝ)))
        (Equiv.prod_comp z.2 (fun i : z.1.val =>
          ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ)))
    · exact hH _ _ z.2 (fun i => (l.couplingOrder i,l.sourceOrder i,i.val.2))
  have hcard (S : A) :
      (∑ _ : Fin b ≃ S.val, weight S) =
        (b.factorial : ℝ≥0∞) * (if S.val.card = b then weight S else 0) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      arityOrdering_card, Fintype.card_coe]
    split_ifs <;> simp
  have hsum : (∑ z : O, G (e z)) ≤ ∑ x : E, G x :=
    Finset.sum_le_sum_of_injOn e (fun _ _ _ _ h => orderedIncoming_split_injective h)
      (Finset.subset_univ _) (fun _ _ => le_rfl) (fun _ _ _ => zero_le)
  simp_rw [hG] at hsum
  unfold O ReferenceUVOrderedIncomingFamilies at hsum
  rw [Fintype.sum_sigma] at hsum
  change (∑ S : A, ∑ _ : Fin b ≃ S.val, weight S) ≤ _ at hsum
  simp_rw [hcard] at hsum
  rw [← Finset.mul_sum] at hsum
  refine hsum.trans_eq ?_
  unfold E G
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
  calc
    _ = ∑ k ∈ R, ∑ y : Fin q → Fin b, W (n := q) (D₂ y) * ∑ f, F k (D₂ y) f :=
      referenceUV_labelAllocations_weightedSum (r := r)
        (fun k => ∑ y : Fin q → Fin b, W (n := q) (D₂ y) * ∑ f, F k (D₂ y) f)
    _ = _ := Finset.sum_congr rfl fun k _ =>
      referenceUV_labelAllocations_weightedSum (r := q) (fun s => ∑ f, F k s f)

/-- Reindexing the occupied incoming families by their ordered label
allocations supplies the arity factorial. Both bare factorials cancel
after grouping the coupling and source allocations by their orders. -/
theorem referenceUV_torusBlockAllocations_le
    {r q B : ℕ} (b : ℕ) (M : ℕ → ℕ → Fin (2*B+1) → ℝ≥0∞) :
    let I := ReferenceUVIncomingBlock (Fin (r+q)) B
    letI : DecidablePred (fun S : Finset I => referenceUV_fullIncomingFamily S) := Classical.decPred _
    let A := {S : Finset I // referenceUV_fullIncomingFamily S}
    let weight := fun (S : A) =>
      let l := referenceUV_incomingBlockEnumeration S.val S.property
      ENNReal.ofReal ((∏ i : S.val, ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ)) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) *
        ∏ i : S.val, M (l.couplingOrder i) (l.sourceOrder i) i.val.2
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (b.factorial : ℝ≥0∞) * (∑ S : A, if S.val.card = b then weight S else 0) ≤
      ∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1), ∏ i, M (e i) (s i) (f i) :=
  blockAllocations_le_of_relabeling (r := r) (q := q) b
    (fun I _ p => ∏ i : I, M (p i).1 (p i).2.1 (p i).2.2)
    (fun _ _ _ _ e p => Equiv.prod_comp e (fun i => M (p i).1 (p i).2.1 (p i).2.2))

/-- The same arity and label factorial cancellation for a
sum with one marked incoming factor. -/
theorem referenceUV_torusMarkedBlockAllocations_le
    {r q B : ℕ} (b : ℕ) (M D : ℕ → ℕ → Fin (2*B+1) → ℝ≥0∞) :
    let I := ReferenceUVIncomingBlock (Fin (r+q)) B
    letI : DecidablePred (fun S : Finset I => referenceUV_fullIncomingFamily S) := Classical.decPred _
    let A := {S : Finset I // referenceUV_fullIncomingFamily S}
    let weight := fun (S : A) =>
      let l := referenceUV_incomingBlockEnumeration S.val S.property
      ENNReal.ofReal ((∏ i : S.val, ((l.couplingOrder i).factorial : ℝ)*((l.sourceOrder i).factorial : ℝ)) /
        ((r.factorial : ℝ)*(q.factorial : ℝ))) *
        referenceUV_markedAllocationProduct
          (fun i : S.val => M (l.couplingOrder i) (l.sourceOrder i) i.val.2)
          (fun i : S.val => D (l.couplingOrder i) (l.sourceOrder i) i.val.2)
    let R := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (b.factorial : ℝ≥0∞) * (∑ S : A, if S.val.card = b then weight S else 0) ≤
      ∑ e ∈ R, ∑ s ∈ Q, ∑ f : Fin b → Fin (2*B+1),
        referenceUV_markedAllocationProduct (fun i => M (e i) (s i) (f i))
          (fun i => D (e i) (s i) (f i)) :=
  blockAllocations_le_of_relabeling (r := r) (q := q) b
    (fun I _ p => referenceUV_markedAllocationProduct
      (fun i : I => M (p i).1 (p i).2.1 (p i).2.2)
      (fun i : I => D (p i).1 (p i).2.1 (p i).2.2))
    (fun _ _ _ _ e p => referenceUV_markedAllocationProduct_relabel e
      (fun i => M (p i).1 (p i).2.1 (p i).2.2)
      (fun i => D (p i).1 (p i).2.1 (p i).2.2))

end TiltedIsing.Impl.RG
