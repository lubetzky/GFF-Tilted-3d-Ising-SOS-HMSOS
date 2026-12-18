-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! # The labelled partition formula for mixed derivatives -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

noncomputable section
open Classical

private def orderedPart {n : ℕ} (p : OrderedFinpartition n) (j : Fin p.length) :
    Finset (Fin n) :=
  Finset.univ.image (p.emb j)

private theorem orderedPart_mem {n : ℕ} (p : OrderedFinpartition n) (j : Fin p.length)
    (i : Fin n) : i ∈ orderedPart p j ↔ i ∈ Set.range (p.emb j) := by
  simp [orderedPart]

private theorem orderedPart_card {n : ℕ} (p : OrderedFinpartition n) (j : Fin p.length) :
    (orderedPart p j).card = p.partSize j := by
  simp [orderedPart, Finset.card_image_of_injective _ (p.emb_strictMono j).injective]

private theorem orderedPart_max {n : ℕ} (p : OrderedFinpartition n) (j : Fin p.length) :
    let s := orderedPart p j
    s.max' (Finset.card_pos.mp (orderedPart_card p j ▸ p.partSize_pos j)) =
      p.emb j ⟨p.partSize j - 1, Nat.sub_one_lt_of_lt (p.partSize_pos j)⟩ := by
  intro s
  apply (Finset.max'_eq_iff _ _ _).2
  refine ⟨(orderedPart_mem p j _).2 (Set.mem_range_self _), ?_⟩
  intro i hi
  obtain ⟨k, rfl⟩ := (orderedPart_mem p j i).1 hi
  apply (p.emb_strictMono j).monotone
  exact Nat.le_sub_one_of_lt k.isLt

private theorem orderedPart_last_eq_of_eq {n : ℕ} {p q : OrderedFinpartition n}
    {i : Fin p.length} {j : Fin q.length}
    (h : orderedPart p i = orderedPart q j) :
    p.emb i ⟨p.partSize i - 1, Nat.sub_one_lt_of_lt (p.partSize_pos i)⟩ =
      q.emb j ⟨q.partSize j - 1, Nat.sub_one_lt_of_lt (q.partSize_pos j)⟩ := by
  have he := congrArg (fun B : Finset (Fin n) => B.max) h
  have hi := congrArg (fun x : Fin n => (x : WithBot (Fin n))) (orderedPart_max p i)
  have hj := congrArg (fun x : Fin n => (x : WithBot (Fin n))) (orderedPart_max q j)
  simp only [Finset.max'_eq_sup', Finset.coe_sup', Function.comp_def, id_eq] at hi hj
  simp only [Finset.max] at he
  exact WithBot.coe_injective (hi.symm.trans (he.trans hj))

private theorem orderedPart_injective {n : ℕ} (p : OrderedFinpartition n) :
    Function.Injective (orderedPart p) := by
  intro i j hij
  exact p.parts_strictMono.injective (orderedPart_last_eq_of_eq hij)

private def orderedBlocks {n : ℕ} (p : OrderedFinpartition n) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (orderedPart p)

private theorem orderedBlocks_partition {n : ℕ} (p : OrderedFinpartition n) :
    IsCoefficientRgSetPartition (orderedBlocks p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.card_pos.mp ((orderedPart_card p j).trans_gt (p.partSize_pos j))
  · ext i
    obtain ⟨j, hj⟩ := p.cover i
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    exact ⟨orderedPart p j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      (orderedPart_mem p j _).2 hj⟩
  · intro B hB C hC hBC
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hC
    have hjk : j ≠ k := fun h => hBC (congrArg (orderedPart p) h)
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Set.disjoint_left.mp (p.disjoint (Set.mem_univ j) (Set.mem_univ k) hjk)
      ((orderedPart_mem p j _).mp hi) ((orderedPart_mem p k _).mp hj)

private def blockMax {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsCoefficientRgSetPartition P) (B : P) : Fin n :=
  B.val.max' (hP.1 B.val B.property)

private theorem blockMax_injective {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsCoefficientRgSetPartition P) : Function.Injective (blockMax hP) := by
  intro B C he
  apply Subtype.ext
  by_contra hne
  have hB : blockMax hP B ∈ B.val := Finset.max'_mem _ _
  have hC : blockMax hP C ∈ C.val := Finset.max'_mem _ _
  exact Finset.disjoint_left.mp (hP.2.2 B.val B.property C.val C.property hne) hB (he.symm ▸ hC)

private def sortedBlock {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsCoefficientRgSetPartition P) :
    Fin (Finset.univ.image (blockMax hP)).card ≃ P :=
  ((Finset.univ.image (blockMax hP)).orderIsoOfFin rfl).toEquiv.trans
    (Equiv.ofBijective (fun B : P =>
      (⟨blockMax hP B, Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩⟩ :
        ↥(Finset.univ.image (blockMax hP)))) (by
      refine ⟨fun _ _ h => blockMax_injective hP (congrArg Subtype.val h), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨B, rfl⟩)).symm

private theorem blockMax_sortedBlock {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsCoefficientRgSetPartition P) (j : Fin (Finset.univ.image (blockMax hP)).card) :
    blockMax hP (sortedBlock hP j) = (Finset.univ.image (blockMax hP)).orderEmbOfFin rfl j := by
  let A := Finset.univ.image (blockMax hP)
  let e : P ≃ A := Equiv.ofBijective (fun B : P =>
    ⟨blockMax hP B, Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩⟩) (by
      refine ⟨fun _ _ h => blockMax_injective hP (congrArg Subtype.val h), ?_⟩
      rintro ⟨x, hx⟩
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨B, rfl⟩)
  exact congrArg Subtype.val (e.apply_symm_apply (A.orderIsoOfFin rfl j))

private def sortedPartition {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsCoefficientRgSetPartition P) : OrderedFinpartition n where
  length := (Finset.univ.image (blockMax hP)).card
  partSize j := (sortedBlock hP j).val.card
  partSize_pos j := Finset.card_pos.mpr (hP.1 _ (sortedBlock hP j).property)
  emb j := (sortedBlock hP j).val.orderEmbOfFin rfl
  emb_strictMono j := ((sortedBlock hP j).val.orderEmbOfFin rfl).strictMono
  parts_strictMono := by
    have he (j : Fin (Finset.univ.image (blockMax hP)).card) :
        (sortedBlock hP j).val.orderEmbOfFin rfl
          ⟨(sortedBlock hP j).val.card - 1, Nat.sub_one_lt_of_lt
            (Finset.card_pos.mpr (hP.1 _ (sortedBlock hP j).property))⟩ =
          blockMax hP (sortedBlock hP j) :=
      Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr (hP.1 _ (sortedBlock hP j).property))
    simp_rw [he, blockMax_sortedBlock]
    exact ((Finset.univ.image (blockMax hP)).orderEmbOfFin rfl).strictMono
  disjoint := by
    intro i _ j _ hij
    change Disjoint (Set.range ((sortedBlock hP i).val.orderEmbOfFin rfl))
      (Set.range ((sortedBlock hP j).val.orderEmbOfFin rfl))
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.disjoint_coe]
    exact hP.2.2 _ (sortedBlock hP i).property _ (sortedBlock hP j).property
      (fun h => hij ((sortedBlock hP).injective (Subtype.ext h)))
  cover x := by
    have hx : x ∈ P.biUnion (fun B => B) := by rw [hP.2.1]; simp
    obtain ⟨B, hB, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj⟩ := (sortedBlock hP).surjective ⟨B, hB⟩
    refine ⟨j, ?_⟩
    rw [Finset.range_orderEmbOfFin, hj]
    exact hx

private theorem orderedBlocks_sortedPartition {n : ℕ} {P : Finset (Finset (Fin n))}
    (hP : IsCoefficientRgSetPartition P) : orderedBlocks (sortedPartition hP) = P := by
  have he (j : Fin (sortedPartition hP).length) :
      orderedPart (sortedPartition hP) j = (sortedBlock hP j).val := by
    unfold orderedPart
    exact Finset.image_orderEmbOfFin_univ _ rfl
  ext B
  simp only [orderedBlocks, Finset.mem_image, Finset.mem_univ, true_and, he]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ (sortedBlock hP j).property,
    fun hB => ⟨(sortedBlock hP).symm ⟨B, hB⟩,
      congrArg Subtype.val ((sortedBlock hP).apply_symm_apply ⟨B, hB⟩)⟩⟩

private theorem orderedBlocks_injective {n : ℕ} :
    Function.Injective (orderedBlocks (n := n)) := by
  intro p q hpq
  have hc (p : OrderedFinpartition n) : (orderedBlocks p).card = p.length := by
    simp [orderedBlocks, Finset.card_image_of_injective _ (orderedPart_injective p)]
  have hl : p.length = q.length := (hc p).symm.trans ((congrArg Finset.card hpq).trans (hc q))
  let f (p : OrderedFinpartition n) (i : Fin p.length) :=
    p.emb i ⟨p.partSize i - 1, Nat.sub_one_lt_of_lt (p.partSize_pos i)⟩
  have hrange : Set.range (f p) = Set.range (f q ∘ Fin.cast hl) := by
    have hc : Set.range (Fin.cast hl) = Set.univ :=
      (Fin.castOrderIso hl).surjective.range_eq
    rw [Set.range_comp, hc, Set.image_univ]
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      have hi : orderedPart p i ∈ orderedBlocks q :=
        hpq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨j, orderedPart_last_eq_of_eq hj⟩
    · rintro ⟨j, rfl⟩
      have hj : orderedPart q j ∈ orderedBlocks p :=
        hpq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact ⟨i, orderedPart_last_eq_of_eq hi⟩
  have hf : f p = f q ∘ Fin.cast hl :=
    (p.parts_strictMono.range_inj_of_wellFoundedLT
      (q.parts_strictMono.comp (Fin.castOrderIso hl).strictMono)).1 hrange
  have hb (i : Fin p.length) : orderedPart p i = orderedPart q (Fin.cast hl i) := by
    have hi : orderedPart p i ∈ orderedBlocks q :=
      hpq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have hj' : f q j = f p i := orderedPart_last_eq_of_eq hj
    exact hj.symm.trans (congrArg (orderedPart q)
      (q.parts_strictMono.injective (hj'.trans (congrFun hf i))))
  cases p with
  | mk length partSize partSize_pos emb emb_strictMono parts_strictMono disjoint cover =>
    cases q with
    | mk length' partSize' partSize_pos' emb' emb_strictMono' parts_strictMono' disjoint' cover' =>
      dsimp only at hl
      subst length'
      have hp : partSize = partSize' := by
        funext j
        have h := congrArg Finset.card (hb j)
        rw [orderedPart_card, orderedPart_card] at h
        exact h
      subst partSize'
      have he : emb = emb' := by
        funext j
        apply ((emb_strictMono j).range_inj_of_wellFoundedLT (emb_strictMono' j)).mp
        ext x
        have h := Finset.ext_iff.mp (hb j) x
        rw [orderedPart_mem, orderedPart_mem] at h
        exact h
      subst emb'
      rfl

/-- Ordering blocks by their greatest label and entries by their labels
gives the partition indexing used by the iterated chain rule. -/
def hmsosOrderedPartitionEquiv (n : ℕ) :
    OrderedFinpartition n ≃ {P : Finset (Finset (Fin n)) // IsCoefficientRgSetPartition P} :=
  Equiv.ofBijective (fun p => ⟨orderedBlocks p, orderedBlocks_partition p⟩)
    ⟨fun _ _ h => orderedBlocks_injective (congrArg Subtype.val h), fun P =>
      ⟨sortedPartition P.property, Subtype.ext (orderedBlocks_sortedPartition P.property)⟩⟩

/-- Reindex a product over the blocks of a labelled partition by the
increasing enumerations used in the iterated chain rule. -/
theorem hmsosSetPartition_sum_eq_ordered {n : ℕ} (a : ℕ → ℂ)
    (M : Finset (Fin n) → ℂ) :
    (∑ P ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
      IsCoefficientRgSetPartition, a P.card * ∏ B ∈ P, M B) =
      ∑ p : OrderedFinpartition n,
        a p.length * ∏ j : Fin p.length, M (Finset.univ.image (p.emb j)) := by
  rw [Finset.sum_subtype (p := IsCoefficientRgSetPartition) _
    (fun P => by simp) (fun P => a P.card * ∏ B ∈ P, M B)]
  symm
  apply Fintype.sum_equiv (hmsosOrderedPartitionEquiv n)
  intro p
  change a p.length * (∏ j : Fin p.length, M (orderedPart p j)) =
    a (orderedBlocks p).card * (∏ B ∈ orderedBlocks p, M B)
  rw [orderedBlocks, Finset.card_image_of_injective _ (orderedPart_injective p),
    Finset.card_univ, Fintype.card_fin, Finset.prod_image (orderedPart_injective p).injOn]

/-- The mixed derivative of a scalar composition, indexed by the
unlabelled blocks of the original labelled occurrences. -/
theorem hmsosPartition_iteratedFDeriv_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → ℂ} {g : ℂ → ℂ} {x : E}
    (hg : ContDiffAt ℂ n g (f x)) (hf : ContDiffAt ℂ n f x) (v : Fin n → E) :
    iteratedFDeriv ℂ n (g ∘ f) x v =
      ∑ p : OrderedFinpartition n,
        iteratedDeriv p.length g (f x) *
          ∏ j : Fin p.length, iteratedFDeriv ℂ (p.partSize j) f x (v ∘ p.emb j) := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  simp only [FormalMultilinearSeries.taylorComp, sum_apply,
    FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
    OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

end
end TiltedIsing.Impl.Transfer
end
