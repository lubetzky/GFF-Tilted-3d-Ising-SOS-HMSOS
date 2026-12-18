-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTraceProductLabelSplit
public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedProductLabels
import Mathlib.Tactic

/-! # Independent splitting of the original coupling and source labels -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The original coupling labels in the list with three marked slots. -/
@[expose] def referenceUV_baseCouplingLabel (r q : ℕ) : Fin r ↪ Fin ((r+q)+3) :=
  (Function.Embedding.inl : Fin r ↪ Fin r ⊕ Fin q).trans
    (finSumFinEquiv.toEmbedding.trans (Fin.castAddEmb 3))

/-- The original source labels in that same list. -/
@[expose] def referenceUV_baseSourceLabel (r q : ℕ) : Fin q ↪ Fin ((r+q)+3) :=
  (Function.Embedding.inr : Fin q ↪ Fin r ⊕ Fin q).trans
    (finSumFinEquiv.toEmbedding.trans (Fin.castAddEmb 3))

/-- Recombine the two species of unmarked labels in the chosen block. -/
@[expose] def referenceUV_bareLabelSubset {r q : ℕ}
    (C : Finset (Fin r)) (J : Finset (Fin q)) : Finset (Fin ((r+q)+3)) :=
  C.map (referenceUV_baseCouplingLabel r q) ∪ J.map (referenceUV_baseSourceLabel r q)

private theorem baseLabel_ne {r q : ℕ} (i : Fin r) (j : Fin q) :
    referenceUV_baseCouplingLabel r q i ≠ referenceUV_baseSourceLabel r q j := by
  intro h
  have e : (Sum.inl i : Fin r ⊕ Fin q) = .inr j :=
    (finSumFinEquiv.toEmbedding.trans (Fin.castAddEmb 3)).injective h
  cases e

/-- Membership of a coupling label depends only on its coupling subset. -/
theorem referenceUV_baseCouplingLabel_mem_bareLabelSubset {r q : ℕ}
    (C : Finset (Fin r)) (J : Finset (Fin q)) (i : Fin r) :
    referenceUV_baseCouplingLabel r q i ∈ referenceUV_bareLabelSubset C J ↔ i ∈ C := by
  unfold referenceUV_bareLabelSubset
  rw [Finset.mem_union, Finset.mem_map' ]
  refine or_iff_left_of_imp ?_
  intro h
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h
  exact (baseLabel_ne i j hj.symm).elim

/-- Membership of a source label depends only on its source subset. -/
theorem referenceUV_baseSourceLabel_mem_bareLabelSubset {r q : ℕ}
    (C : Finset (Fin r)) (J : Finset (Fin q)) (j : Fin q) :
    referenceUV_baseSourceLabel r q j ∈ referenceUV_bareLabelSubset C J ↔ j ∈ J := by
  unfold referenceUV_bareLabelSubset
  rw [Finset.mem_union, Finset.mem_map']
  refine or_iff_right_of_imp ?_
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
  exact (baseLabel_ne i j hi).elim

private theorem baseLabel_subset_base {r q : ℕ} (C : Finset (Fin r)) (J : Finset (Fin q)) :
    referenceUV_bareLabelSubset C J ⊆ (Finset.univ : Finset (Fin (r+q))).map (Fin.castAddEmb 3) := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨finSumFinEquiv (.inl i),Finset.mem_univ _, rfl⟩
  · obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨finSumFinEquiv (.inr j),Finset.mem_univ _, rfl⟩

/-- The complementary block is obtained by complementing the two
unmarked species separately. -/
theorem referenceUV_bareLabelSubset_sdiff {r q : ℕ}
    (C : Finset (Fin r)) (J : Finset (Fin q)) :
    ((Finset.univ : Finset (Fin (r+q))).map (Fin.castAddEmb 3)) \ referenceUV_bareLabelSubset C J =
      referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J) := by
  classical
  let S := (Finset.univ : Finset (Fin (r+q))).map (Fin.castAddEmb 3)
  ext x
  by_cases hx : x ∈ S
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective i
    rcases i with i | i
    · have hx' : referenceUV_baseCouplingLabel r q i ∈ S := hx
      change referenceUV_baseCouplingLabel r q i ∈ S \ referenceUV_bareLabelSubset C J ↔
        referenceUV_baseCouplingLabel r q i ∈ referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J)
      simp only [Finset.mem_sdiff, hx', true_and, referenceUV_baseCouplingLabel_mem_bareLabelSubset,
        Finset.mem_univ]
    · have hx' : referenceUV_baseSourceLabel r q i ∈ S := hx
      change referenceUV_baseSourceLabel r q i ∈ S \ referenceUV_bareLabelSubset C J ↔
        referenceUV_baseSourceLabel r q i ∈ referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J)
      simp only [Finset.mem_sdiff, hx', true_and, referenceUV_baseSourceLabel_mem_bareLabelSubset,
        Finset.mem_univ]
  · exact ⟨fun h => (hx (Finset.mem_sdiff.mp h).1).elim,
      fun h => (hx (baseLabel_subset_base _ _ h)).elim⟩

/-- The powerset sum in the differentiated log can be grouped as
independent choices of coupling labels and source labels, without
changing either block's tests or the complementary block. -/
theorem referenceUV_sum_bareLabelSubset {r q : ℕ} {A : Type*} [AddCommMonoid A]
    (F : Finset (Fin ((r+q)+3)) → Finset (Fin ((r+q)+3)) → A) :
    let S := (Finset.univ : Finset (Fin (r+q))).map (Fin.castAddEmb 3)
    (∑ U ∈ S.powerset, F U (S \ U)) =
      ∑ J : Finset (Fin q), ∑ C : Finset (Fin r),
        F (referenceUV_bareLabelSubset C J) (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J)) := by
  classical
  intro S
  symm
  rw [← Fintype.sum_prod_type']
  let join (B : Finset (Fin q) × Finset (Fin r)) := referenceUV_bareLabelSubset B.2 B.1
  apply Finset.sum_bij (fun B _ => join B)
  · intro B _
    exact Finset.mem_powerset.mpr (baseLabel_subset_base _ _)
  · intro B _ B' _ h
    apply Prod.ext
    · ext j
      rw [← referenceUV_baseSourceLabel_mem_bareLabelSubset B.2 B.1 j,
        ← referenceUV_baseSourceLabel_mem_bareLabelSubset B'.2 B'.1 j]
      change _ ∈ join B ↔ _ ∈ join B'
      rw [h]
    · ext i
      rw [← referenceUV_baseCouplingLabel_mem_bareLabelSubset B.2 B.1 i,
        ← referenceUV_baseCouplingLabel_mem_bareLabelSubset B'.2 B'.1 i]
      change _ ∈ join B ↔ _ ∈ join B'
      rw [h]
  · intro U hU
    let C : Finset (Fin r) := Finset.univ.filter fun i => referenceUV_baseCouplingLabel r q i ∈ U
    let J : Finset (Fin q) := Finset.univ.filter fun i => referenceUV_baseSourceLabel r q i ∈ U
    refine ⟨(J,C),Finset.mem_univ _,?_⟩
    change referenceUV_bareLabelSubset C J = U
    ext x
    by_cases hx : x ∈ S
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective i
      rcases i with i | i
      · change referenceUV_baseCouplingLabel r q i ∈ referenceUV_bareLabelSubset C J ↔
          referenceUV_baseCouplingLabel r q i ∈ U
        simp [C, referenceUV_baseCouplingLabel_mem_bareLabelSubset]
      · change referenceUV_baseSourceLabel r q i ∈ referenceUV_bareLabelSubset C J ↔
          referenceUV_baseSourceLabel r q i ∈ U
        simp [J, referenceUV_baseSourceLabel_mem_bareLabelSubset]
    · exact ⟨fun h => (hx (baseLabel_subset_base C J h)).elim,
        fun h => (hx ((Finset.mem_powerset.mp hU) h)).elim⟩
  · intro B _
    exact congrArg (F (join B)) (referenceUV_bareLabelSubset_sdiff B.2 B.1).symm

/-- Enumerating the two subsets separately and mapping the combined
word list gives exactly their original marked-label subset. -/
theorem referenceUV_bareLabelSubset_eq_map_of_restrictions
    {r q r' q' : ℕ} (C : Finset (Fin r)) (J : Finset (Fin q))
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (hC : (Finset.univ : Finset (Fin r')).map e = C)
    (hJ : (Finset.univ : Finset (Fin q')).map t = J) :
    referenceUV_bareLabelSubset C J =
      (Finset.univ : Finset (Fin (r'+q'))).map
        ((referenceUV_bareBlockEmbedding e t).trans (Fin.castAddEmb 3)) := by
  let a := (finSumFinEquiv (m := r') (n := q')).symm.toEmbedding
  let b := (e.sumMap t).trans ((finSumFinEquiv (m := r) (n := q)).toEmbedding.trans (Fin.castAddEmb 3))
  have h : (referenceUV_bareBlockEmbedding e t).trans (Fin.castAddEmb 3) = a.trans b := rfl
  rw [h, ← Finset.map_map, Finset.map_univ_equiv, ← Finset.univ_disjSum_univ, Finset.map_disjSum,
    Finset.disjUnion_eq_union]
  unfold referenceUV_bareLabelSubset
  change C.map (referenceUV_baseCouplingLabel r q) ∪ J.map (referenceUV_baseSourceLabel r q) =
    Finset.univ.map (e.trans (referenceUV_baseCouplingLabel r q)) ∪
      Finset.univ.map (t.trans (referenceUV_baseSourceLabel r q))
  rw [← Finset.map_map, ← Finset.map_map, hC, hJ]

/-- Enumerate a finite label subset with a contiguous list of slots. -/
@[expose] noncomputable def referenceUV_finsetLabelEmbedding {V : Type*} (C : Finset V) : Fin C.card ↪ V :=
  (((finCongr (show C.card = Fintype.card C by simp)).trans (Fintype.equivFin C).symm).toEmbedding).trans
    (Function.Embedding.subtype (· ∈ C))

@[simp] theorem referenceUV_finsetLabelEmbedding_map_univ {V : Type*} (C : Finset V) :
    (Finset.univ : Finset (Fin C.card)).map (referenceUV_finsetLabelEmbedding C) = C := by
  classical
  unfold referenceUV_finsetLabelEmbedding
  rw [← Finset.map_map, Finset.map_univ_equiv]
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact i.property
  · intro hx
    exact Finset.mem_map.mpr ⟨⟨x,hx⟩,Finset.mem_univ _, rfl⟩

end TiltedIsing.Impl.RG
