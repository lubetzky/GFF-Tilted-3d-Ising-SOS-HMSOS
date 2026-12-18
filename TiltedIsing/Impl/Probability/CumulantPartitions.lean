-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-! # Labelled partitions for the moment–cumulant formula -/

public section

open Classical
open TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Probability

private def blocks {n : ℕ} (c : OrderedFinpartition n) (j : Fin c.length) :
    Finset (Fin n) := Finset.univ.image (c.emb j)

private theorem mem_blocks {n : ℕ} (c : OrderedFinpartition n) (j : Fin c.length)
    (a : Fin n) : a ∈ blocks c j ↔ a ∈ Set.range (c.emb j) := by
  simp [blocks]

private theorem blocks_card {n : ℕ} (c : OrderedFinpartition n) (j : Fin c.length) :
    (blocks c j).card = c.partSize j := by
  rw [blocks, Finset.card_image_of_injective _ (c.emb_strictMono j).injective]
  simp

private theorem blocks_max {n : ℕ} (c : OrderedFinpartition n) (j : Fin c.length) :
    (blocks c j).max' (Finset.card_pos.mp ((blocks_card c j).symm ▸ c.partSize_pos j)) =
      c.emb j ⟨c.partSize j - 1, Nat.sub_one_lt_of_lt (c.partSize_pos j)⟩ := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := (mem_blocks c j _).mp (Finset.max'_mem _ _)
    rw [← hk]
    apply (c.emb_strictMono j).monotone
    have hk := k.isLt
    exact Fin.le_iff_val_le_val.mpr (show k.val ≤ c.partSize j - 1 by omega)
  · exact Finset.le_max' _ _ ((mem_blocks c j _).mpr ⟨_, rfl⟩)

private theorem max_eq_of_eq {n : ℕ} {A B : Finset (Fin n)} (h : A = B)
    (hA : A.Nonempty) (hB : B.Nonempty) : A.max' hA = B.max' hB := by
  subst B
  rfl

private theorem blocks_injective {n : ℕ} (c : OrderedFinpartition n) :
    Function.Injective (blocks c) := by
  intro i j h
  apply c.parts_strictMono.injective
  dsimp only
  rw [← blocks_max c i, ← blocks_max c j]
  exact max_eq_of_eq h _ _

private noncomputable def labelled {n : ℕ} (c : OrderedFinpartition n) :
    {π // IsCoefficientRgSetPartition (m := n) π} :=
  ⟨Finset.univ.image (blocks c), by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.card_pos.mp ((blocks_card c j).symm ▸ c.partSize_pos j)
    · ext a
      obtain ⟨j, hj⟩ := c.cover a
      simp only [Finset.mem_univ, iff_true]
      exact Finset.mem_biUnion.mpr
        ⟨blocks c j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, (mem_blocks c j _).mpr hj⟩
    · intro B hB C hC hne
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact Set.disjoint_left.mp (c.disjoint (Set.mem_univ i) (Set.mem_univ j)
        (fun e => hne (congrArg (blocks c) e))) ((mem_blocks c i _).mp ha)
          ((mem_blocks c j _).mp hb)⟩

private noncomputable def maximum {n : ℕ} (π : {π // IsCoefficientRgSetPartition (m := n) π})
    (B : π.val) : Fin n := B.val.max' (π.property.1 _ B.property)

private theorem maximum_injective {n : ℕ}
    (π : {π // IsCoefficientRgSetPartition (m := n) π}) :
    Function.Injective (maximum π) := by
  intro B C h
  apply Subtype.ext
  by_contra hne
  exact Finset.disjoint_left.mp (π.property.2.2 _ B.property _ C.property hne)
    (show maximum π B ∈ B.val from Finset.max'_mem _ _)
    (h.symm ▸ (show maximum π C ∈ C.val from Finset.max'_mem _ _))

private noncomputable def sortedBlocks {n : ℕ}
    (π : {π // IsCoefficientRgSetPartition (m := n) π}) :
    Fin π.val.card ≃ π.val :=
  let s := Finset.univ.image (maximum π)
  let h : s.card = π.val.card := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ (maximum_injective π)]
    simp
  let e : (↥s : Type) ≃ Set.range (maximum π) :=
    Equiv.subtypeEquivRight fun _ => by simp [s]
  (s.orderIsoOfFin h).toEquiv.trans
    (e.trans (Equiv.ofInjective (maximum π) (maximum_injective π)).symm)

private theorem sortedBlocks_strictMono {n : ℕ}
    (π : {π // IsCoefficientRgSetPartition (m := n) π}) :
    StrictMono (fun j => maximum π (sortedBlocks π j)) := by
  intro i j hij
  have he (k : Fin π.val.card) : maximum π (sortedBlocks π k) =
      (Finset.univ.image (maximum π)).orderEmbOfFin _ k :=
    Equiv.apply_ofInjective_symm (maximum_injective π) _
  dsimp only
  rw [he, he]
  exact (Finset.orderEmbOfFin (Finset.univ.image (maximum π)) _).strictMono hij

private noncomputable def ordered {n : ℕ}
    (π : {π // IsCoefficientRgSetPartition (m := n) π}) : OrderedFinpartition n where
  length := π.val.card
  partSize j := (sortedBlocks π j).val.card
  partSize_pos j := Finset.card_pos.mpr (π.property.1 _ (sortedBlocks π j).property)
  emb j := (sortedBlocks π j).val.orderEmbOfFin rfl
  emb_strictMono j := (Finset.orderEmbOfFin _ rfl).strictMono
  parts_strictMono := by
    intro i j hij
    dsimp only
    rw [Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr (π.property.1 _ (sortedBlocks π i).property)),
      Finset.orderEmbOfFin_last rfl (Finset.card_pos.mpr (π.property.1 _ (sortedBlocks π j).property))]
    exact sortedBlocks_strictMono π hij
  disjoint := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin, Finset.disjoint_coe]
    exact π.property.2.2 _ (sortedBlocks π i).property _ (sortedBlocks π j).property
      (fun he => hij ((sortedBlocks π).injective (Subtype.ext he)))
  cover a := by
    have ha : a ∈ π.val.biUnion (fun B => B) := by rw [π.property.2.1]; simp
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp ha
    obtain ⟨j, hj⟩ := (sortedBlocks π).surjective ⟨B, hB⟩
    exact ⟨j, by rw [Finset.range_orderEmbOfFin, hj]; exact haB⟩

private theorem ordered_blocks {n : ℕ}
    (π : {π // IsCoefficientRgSetPartition (m := n) π}) (j : Fin π.val.card) :
    blocks (ordered π) j = (sortedBlocks π j).val :=
  Finset.image_orderEmbOfFin_univ _ rfl

private theorem labelled_ordered {n : ℕ}
    (π : {π // IsCoefficientRgSetPartition (m := n) π}) : labelled (ordered π) = π := by
  apply Subtype.ext
  change Finset.univ.image (fun j : Fin π.val.card => blocks (ordered π) j) = π.val
  ext B
  simp only [Finset.mem_image, Finset.mem_univ, true_and, ordered_blocks]
  exact ⟨fun ⟨j, hj⟩ => hj ▸ (sortedBlocks π j).property, fun h => by
    obtain ⟨j, hj⟩ := (sortedBlocks π).surjective ⟨B, h⟩
    exact ⟨j, congrArg Subtype.val hj⟩⟩

private theorem orderEmb_apply_congr {n k : ℕ} {A B : Finset (Fin n)}
    (h : A = B) (hA : A.card = k) (hB : B.card = k) (a : Fin k) :
    A.orderEmbOfFin hA a = B.orderEmbOfFin hB a := by
  subst B
  rfl

private theorem labelled_injective {n : ℕ} : Function.Injective (@labelled n) := by
  intro c d he
  have hsets : Finset.univ.image (blocks c) = Finset.univ.image (blocks d) :=
    congrArg Subtype.val he
  have hlen : c.length = d.length := by
    simpa [Finset.card_image_of_injective _ (blocks_injective _)] using
      congrArg Finset.card hsets
  let e : Fin c.length ≃ Fin d.length := Fin.castOrderIso hlen |>.toEquiv
  have hmaxRange : Set.range (fun i => (blocks c i).max'
        (Finset.card_pos.mp ((blocks_card c i).symm ▸ c.partSize_pos i))) =
      Set.range (fun i => (blocks d (e i)).max'
        (Finset.card_pos.mp ((blocks_card d (e i)).symm ▸ d.partSize_pos (e i)))) := by
    ext a
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : blocks c i ∈ Finset.univ.image (blocks d) := by rw [← hsets]; simp
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨e.symm j, by
        simpa only [Equiv.apply_symm_apply] using max_eq_of_eq hj _ _⟩
    · rintro ⟨j, rfl⟩
      have hj : blocks d (e j) ∈ Finset.univ.image (blocks c) := by rw [hsets]; simp
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact ⟨i, max_eq_of_eq hi _ _⟩
  simp_rw [blocks_max] at hmaxRange
  have hmono : StrictMono (fun i => d.emb (e i)
      ⟨d.partSize (e i) - 1, Nat.sub_one_lt_of_lt (d.partSize_pos (e i))⟩) :=
    d.parts_strictMono.comp (Fin.castOrderIso hlen).strictMono
  have hmax := (c.parts_strictMono.range_inj_of_wellFoundedLT hmono).mp hmaxRange
  have hblocks (i : Fin c.length) : blocks c i = blocks d (e i) := by
    have hi : blocks c i ∈ Finset.univ.image (blocks d) := by rw [← hsets]; simp
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    have h := max_eq_of_eq hj
      (Finset.card_pos.mp ((blocks_card d j).symm ▸ d.partSize_pos j))
      (Finset.card_pos.mp ((blocks_card c i).symm ▸ c.partSize_pos i))
    rw [blocks_max, blocks_max, congrFun hmax i] at h
    rw [← d.parts_strictMono.injective h]
    exact hj.symm
  have hsize (i : Fin c.length) : c.partSize i = d.partSize (e i) := by
    rw [← blocks_card, hblocks, blocks_card]
  have hemb (i : Fin c.length) (a : Fin (c.partSize i)) :
      c.emb i a = d.emb (e i) (Fin.cast (hsize i) a) := by
    have hc := Finset.orderEmbOfFin_unique (blocks_card c i)
      (fun x => (mem_blocks c i _).mpr ⟨x, rfl⟩) (c.emb_strictMono i)
    have hd := Finset.orderEmbOfFin_unique ((blocks_card d (e i)).trans (hsize i).symm)
      (f := fun x => d.emb (e i) (Fin.cast (hsize i) x))
      (fun x => (mem_blocks d (e i) _).mpr ⟨_, rfl⟩)
      ((d.emb_strictMono (e i)).comp (Fin.castOrderIso (hsize i)).strictMono)
    rw [congrFun hc a, congrFun hd a]
    exact orderEmb_apply_congr (hblocks i) _ _ a
  obtain ⟨l, p, hp, b, hbm, hpm, hdis, hcov⟩ := c
  obtain ⟨l', p', hp', b', hbm', hpm', hdis', hcov'⟩ := d
  dsimp at hlen
  subst l'
  have hp_eq : p = p' := funext hsize
  subst p'
  have hb_eq : b = b' := funext fun i => funext (hemb i)
  subst b'
  rfl

/-- Enumerate the project's labelled partitions by the ordered partitions in Faà di Bruno.
Block order is determined by the greatest label in each block. -/
noncomputable def orderedFinpartitionEquiv (n : ℕ) :
    OrderedFinpartition n ≃ {π // IsCoefficientRgSetPartition (m := n) π} :=
  Equiv.ofBijective labelled ⟨labelled_injective, fun π => ⟨ordered π, labelled_ordered π⟩⟩

/-- Both partition presentations give the same block product, with the same number of blocks. -/
theorem sum_orderedFinpartition_eq_setPartition {R : Type*} [CommSemiring R] (n : ℕ)
    (weight values : ℕ → R) :
    (∑ c : OrderedFinpartition n, weight c.length * ∏ j, values (c.partSize j)) =
      ∑ π : {π // IsCoefficientRgSetPartition (m := n) π},
        weight π.val.card * ∏ B ∈ π.val, values B.card := by
  classical
  apply Fintype.sum_equiv (orderedFinpartitionEquiv n)
  intro c
  change _ = weight (Finset.univ.image (blocks c)).card *
    ∏ B ∈ Finset.univ.image (blocks c), values B.card
  rw [Finset.card_image_of_injective _ (blocks_injective c), Finset.card_univ,
    Fintype.card_fin, Finset.prod_image (g := blocks c) (fun i _ j _ h => blocks_injective c h)]
  simp only [blocks_card]

end TiltedIsing.Impl.Probability
