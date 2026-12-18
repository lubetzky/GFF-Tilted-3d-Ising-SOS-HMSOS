-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RGMarkedLabels

/-!
# Counting collections of patterns attached to a root set

A finite-combinatorics lemma behind the count of the supports of the fat envelope in the condition
`it:rg-marked` (Definition 4.4 [`def:rg-witness`]; the proof of Lemma 4.12 [`lem:marked-union-envelopes`]): the number of collections of patterns from a family
`S`, each meeting a given root set `X` and of total size at most `μ`, is at most
`exp(θ μ + |X| a)` whenever the rooted damped sums `∑_{P ∋ v} e^{-θ|P|}` of the family are at most `a`.
The proof is the generating-function (exponential Markov) inequality
`1 ≤ e^{θ(μ - ∑|P|)}` followed by `∏(1+t) ≤ e^{∑ t}` (the proof of Lemma 4.12 [`lem:marked-union-envelopes`] uses the same inequality for the
absolute insertion sum). The carrier is arbitrary; no geometry enters.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

noncomputable section

attribute [local instance] Classical.propDecidable

/-- The collections of patterns of `S` meeting `X` of total size at most `μ`. -/
def attachedCollections {α V : Type*} [Fintype α]
    (supp : α → Finset V) (size : α → ℕ) (X : Finset V) (S : α → Prop) (μ : ℝ) :
    Finset (Finset α) :=
  (((Finset.univ : Finset α).filter (fun P => S P ∧ ¬ Disjoint (supp P) X)).powerset).filter
    (fun C => (∑ P ∈ C, (size P : ℝ)) ≤ μ)

/-- The damped sum of the patterns of `S` through the vertex `v`. -/
def attachedRootSum {α V : Type*} [Fintype α]
    (supp : α → Finset V) (size : α → ℕ) (S : α → Prop) (θ : ℝ) (v : V) : ℝ :=
  ∑ P ∈ (Finset.univ : Finset α).filter (fun P => S P ∧ v ∈ supp P),
    Real.exp (-θ * (size P : ℝ))

/-- Membership in `attachedCollections`, free of decidability instances. -/
theorem mem_attachedCollections_iff {α V : Type*} [Fintype α]
    (supp : α → Finset V) (size : α → ℕ) (X : Finset V) (S : α → Prop) (μ : ℝ)
    (C : Finset α) :
    C ∈ attachedCollections supp size X S μ ↔
      (∀ P ∈ C, S P ∧ ¬ Disjoint (supp P) X) ∧ (∑ P ∈ C, (size P : ℝ)) ≤ μ := by
  unfold attachedCollections
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ,
    true_and]

/-- Collections of patterns of `S` meeting `X`, of total size at most `μ`, are counted by
`exp(θ μ + |X| a)` when the rooted damped sums of `S` are at most `a`. -/
theorem card_attachedCollections_le {α V : Type*} [Fintype α]
    (supp : α → Finset V) (size : α → ℕ) (X : Finset V) (S : α → Prop)
    (θ μ a : ℝ) (hθ : 0 ≤ θ) (_ha : 0 ≤ a)
    (hroot : ∀ v : V, attachedRootSum supp size S θ v ≤ a) :
    (((attachedCollections supp size X S μ).card : ℕ) : ℝ) ≤
      Real.exp (θ * μ + (X.card : ℝ) * a) := by
  unfold attachedCollections
  unfold attachedRootSum at hroot
  classical
  let 𝒮 : Finset α := (Finset.univ : Finset α).filter (fun P => S P ∧ ¬ Disjoint (supp P) X)
  let 𝓒 : Finset (Finset α) := 𝒮.powerset.filter (fun C => (∑ P ∈ C, (size P : ℝ)) ≤ μ)
  let d : α → ℝ := fun P => Real.exp (-θ * (size P : ℝ))
  have hd : ∀ P, 0 ≤ d P := fun P => Real.exp_nonneg _
  have hprod (C : Finset α) : (∏ P ∈ C, d P) = Real.exp (-θ * ∑ P ∈ C, (size P : ℝ)) := by
    simp only [d]
    rw [← Real.exp_sum, ← Finset.mul_sum]
  have hone (C : Finset α) (hC : C ∈ 𝓒) : (1 : ℝ) ≤ Real.exp (θ * μ) * ∏ P ∈ C, d P := by
    rw [hprod, ← Real.exp_add]
    apply Real.one_le_exp
    have hh := (Finset.mem_filter.mp hC).2
    nlinarith [mul_le_mul_of_nonneg_left hh hθ]
  have h1 : ((𝓒.card : ℕ) : ℝ) ≤ Real.exp (θ * μ) * ∑ C ∈ 𝓒, ∏ P ∈ C, d P := by
    calc ((𝓒.card : ℕ) : ℝ) = ∑ C ∈ 𝓒, (1 : ℝ) := by simp
      _ ≤ ∑ C ∈ 𝓒, Real.exp (θ * μ) * ∏ P ∈ C, d P := Finset.sum_le_sum hone
      _ = _ := (Finset.mul_sum _ _ _).symm
  have h2 : (∑ C ∈ 𝓒, ∏ P ∈ C, d P) ≤ ∏ P ∈ 𝒮, (1 + d P) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro C _ _
    exact Finset.prod_nonneg fun P _ => hd P
  have h3 : (∏ P ∈ 𝒮, (1 + d P)) ≤ Real.exp (∑ P ∈ 𝒮, d P) :=
    Real.prod_one_add_le_exp_sum 𝒮 hd
  have h4 : (∑ P ∈ 𝒮, d P) ≤ (X.card : ℝ) * a := by
    have hpt (P : α) (hP : P ∈ 𝒮) : d P ≤ ∑ v ∈ X, (if v ∈ supp P then d P else 0) := by
      obtain ⟨v, hvP, hvX⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hP).2.2
      apply le_trans _ (Finset.single_le_sum (f := fun v => if v ∈ supp P then d P else 0)
        (fun v _ => by split_ifs; exact hd P; exact le_rfl) hvX)
      simp [hvP]
    calc (∑ P ∈ 𝒮, d P) ≤ ∑ P ∈ 𝒮, ∑ v ∈ X, (if v ∈ supp P then d P else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ v ∈ X, ∑ P ∈ 𝒮, (if v ∈ supp P then d P else 0) := Finset.sum_comm
      _ ≤ ∑ v ∈ X, a := by
          apply Finset.sum_le_sum
          intro v _
          rw [← Finset.sum_filter]
          refine le_trans ?_ (hroot v)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro P hP
            obtain ⟨hP, hv⟩ := Finset.mem_filter.mp hP
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hP).2.1, hv⟩
          · intro P _ _
            exact hd P
      _ = (X.card : ℝ) * a := by simp
  calc ((𝓒.card : ℕ) : ℝ) ≤ Real.exp (θ * μ) * ∑ C ∈ 𝓒, ∏ P ∈ C, d P := h1
    _ ≤ Real.exp (θ * μ) * Real.exp (∑ P ∈ 𝒮, d P) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (Real.exp_nonneg _)
    _ ≤ Real.exp (θ * μ) * Real.exp ((X.card : ℝ) * a) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) (Real.exp_nonneg _)
    _ = _ := (Real.exp_add _ _).symm

end

end TiltedIsing.Impl.RG

end
