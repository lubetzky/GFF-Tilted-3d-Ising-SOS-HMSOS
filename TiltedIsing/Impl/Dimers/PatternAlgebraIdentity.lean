-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraFamilies
import Mathlib.Tactic

/-!
# Finite pattern Berezin identity

The finite matching expansion of Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann
open Classical

/-- The graph kernel, extended by zero on nonedges (Lemma 4.2 [`lem:pattern-algebra`]). -/
noncomputable def bipartiteSourceKernel {n : ℕ} (G : FiniteBipartiteGraph n)
    (K A : Fin n × Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun b w => if (b, w) ∈ G.edges then bipartiteSourceWeight K A (b, w) else 0

/-- The edge quadratic sum is the bilinear form of the zero-extended kernel. -/
theorem bipartiteQuadraticTerms_sum {n : ℕ} (G : FiniteBipartiteGraph n)
    (K A : Fin n × Fin n → ℂ) :
    (bipartiteQuadraticTerms (G := G) K A).sum =
      bilinearForm n (bipartiteSourceKernel G K A) := by
  classical
  unfold bipartiteQuadraticTerms bilinearForm bipartiteSourceKernel
  rw [Finset.sum_map_toList, ← Finset.sum_product']
  simp only [Finset.univ_product_univ]
  change (∑ e ∈ G.edges, bipartiteEdgeGrassmannTerm K A e) =
    ∑ e : Fin n × Fin n,
      (if e ∈ G.edges then bipartiteSourceWeight K A e else 0) • pair e.1 e.2
  simp only [ite_smul, zero_smul]
  rw [← Finset.sum_filter]
  simp [bipartiteEdgeGrassmannTerm]

/-- The free edge factors are exactly the quadratic exponential. -/
theorem bipartiteQuadratic_prod {n : ℕ} (G : FiniteBipartiteGraph n)
    (K A : Fin n × Fin n → ℂ) :
    ((bipartiteQuadraticTerms (G := G) K A).map fun x => 1 + x).prod =
      bilinearExp n (bipartiteSourceKernel G K A) := by
  let l := bipartiteQuadraticTerms (G := G) K A
  have hc : ∀ x ∈ l, ∀ y ∈ l, Commute x y := by
    intro x hx y _
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact bipartiteEdgeGrassmannTerm_commute K A e y
  have hs : ∀ x ∈ l, x ^ 2 = 0 := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact bipartiteEdgeGrassmannTerm_sq_zero K A e
  rw [← finiteExp_list_sum_sq_zero l hc hs]
  have hz := list_sum_sq_zero_pow l hc hs
  have hsum : l.sum = bilinearForm n (bipartiteSourceKernel G K A) :=
    bipartiteQuadraticTerms_sum G K A
  rw [hsum] at hz ⊢
  rw [bilinearExp_eq_finiteExp (d := l.length + n + 1) _ (by omega)]
  exact (finiteExp_stable _ hz (by omega)).symm

/-- Separate the free and interacting exponentials, both in the fixed pair order. -/
theorem bipartiteGrassmannExponential_eq_free_mul {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartiteGrassmannExponential c K A =
      bilinearExp n (bipartiteSourceKernel G K A) * bipartitePatternPotentialExp c K A := by
  rw [bipartiteGrassmannExponential_eq_prod, bipartitePatternPotentialExp_eq_prod]
  simp only [bipartiteGrassmannExponentTerms, List.map_append, List.prod_append]
  rw [bipartiteQuadratic_prod]

/-- The weighted pair product of an edge list retains repeated-edge multiplicities. -/
noncomputable def bipartiteWeightedPairs {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (l : List (Fin n × Fin n)) : Algebra n :=
  (l.map fun e => W e.1 e.2).prod • (l.map fun e => pair e.1 e.2).prod

/-- Concatenating edge lists multiplies their weighted pair products. -/
theorem bipartiteWeightedPairs_append {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (l r : List (Fin n × Fin n)) :
    bipartiteWeightedPairs W (l ++ r) =
      bipartiteWeightedPairs W l * bipartiteWeightedPairs W r := by
  simp [bipartiteWeightedPairs, List.map_append, List.prod_append, smul_smul, mul_comm]

/-- The weights in a pattern monomial agree with the zero-extended graph kernel. -/
theorem bipartitePatternGrassmannMonomial_eq_weightedPairs {n : ℕ}
    {G : FiniteBipartiteGraph n} (K A : Fin n × Fin n → ℂ)
    (P : BipartitePattern G) :
    bipartitePatternGrassmannMonomial K A P =
      bipartiteWeightedPairs (bipartiteSourceKernel G K A) P.1.toList := by
  classical
  unfold bipartitePatternGrassmannMonomial bipartiteWeightedPairs
  congr 1
  rw [← List.prod_toFinset _ (Finset.nodup_toList P.1)]
  simp only [Finset.toList_toFinset]
  apply Finset.prod_congr rfl
  intro e he
  simp [bipartiteSourceKernel, P.2.2.1 he]

/-- Factoring coefficients out of an ordered family leaves the weighted product of its full
edge list, including multiplicities (the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
theorem bipartitePatternListTerm {n : ℕ} {G : FiniteBipartiteGraph n}
    (c : BipartitePattern G → ℂ) (K A : Fin n × Fin n → ℂ)
    (L : List (BipartitePattern G)) :
    (L.map fun P => c P • bipartitePatternGrassmannMonomial K A P).prod =
      (L.map c).prod • bipartiteWeightedPairs (bipartiteSourceKernel G K A)
        (L.flatMap fun P => P.1.toList) := by
  induction L with
  | nil => simp [bipartiteWeightedPairs]
  | cons P L ih =>
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons]
    rw [ih, bipartitePatternGrassmannMonomial_eq_weightedPairs,
      bipartiteWeightedPairs_append]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- The family coefficient is the coefficient product in `F(M)`. -/
theorem bipartitePatternFamilyTerm_eq_weightedPairs {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (C : Finset (BipartitePattern G)) :
    bipartitePatternFamilyTerm c K A C =
      (∏ P ∈ C, c P) • bipartiteWeightedPairs (bipartiteSourceKernel G K A)
        (bipartiteFamilyEdges C) := by
  classical
  change ((bipartiteFamilyList C).map
    fun P => c P • bipartitePatternGrassmannMonomial K A P).prod = _
  rw [bipartitePatternListTerm]
  have hfin : (bipartiteFamilyList C).toFinset = C := by ext; simp
  rw [← List.prod_toFinset c (bipartiteFamilyList_nodup C), hfin]
  rfl

/-- In a matching, the product of sourced edge weights equals the single exponential of the
source sum. -/
theorem bipartiteMatchingTerm_eq_kernel_prod {n : ℕ}
    {G : FiniteBipartiteGraph n} (K A : Fin n × Fin n → ℂ)
    (M : BipartitePerfectMatching G) :
    bipartiteMatchingTerm K A M = (Equiv.Perm.sign M.1 : ℂ) *
      ∏ b, bipartiteSourceKernel G K A b (M.1 b) := by
  classical
  have h : ∀ b, bipartiteSourceKernel G K A b (M.1 b) =
      K (b, M.1 b) * Complex.exp (A (b, M.1 b)) := by
    intro b
    simp [bipartiteSourceKernel, bipartiteSourceWeight, M.2 b]
  simp_rw [h]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  simp only [bipartiteMatchingTerm, bipartiteMatchingSourceSum, mul_assoc]

/-- The zero extension removes all permutations using a nonedge, leaving precisely the
perfect matchings of the graph. The factor `f` can select any matching property. -/
theorem bipartitePermSum_eq_matchingSum {n : ℕ} (G : FiniteBipartiteGraph n)
    (K A : Fin n × Fin n → ℂ) (f : Equiv.Perm (Fin n) → ℂ) :
    (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
      (∏ b, bipartiteSourceKernel G K A b (σ b)) * f σ) =
    ∑ M : BipartitePerfectMatching G, bipartiteMatchingTerm K A M * f M.1 := by
  classical
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => ∀ b, (b, σ b) ∈ G.edges)
  let term := fun σ : Equiv.Perm (Fin n) => (Equiv.Perm.sign σ : ℂ) *
    (∏ b, bipartiteSourceKernel G K A b (σ b)) * f σ
  have hsum : (∑ σ, term σ) = ∑ σ ∈ S, term σ := by
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro σ _ hσ
    have hbad : ¬ ∀ b, (b, σ b) ∈ G.edges := by simpa [S] using hσ
    obtain ⟨b, hb⟩ := not_forall.mp hbad
    have hz : (∏ b, bipartiteSourceKernel G K A b (σ b)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ b)
      simp [bipartiteSourceKernel, hb]
    simp [term, hz]
  change (∑ σ, term σ) = _
  rw [hsum, Finset.sum_subtype (p := fun σ : Equiv.Perm (Fin n) =>
      ∀ b, (b, σ b) ∈ G.edges) S (by simp [S]) term]
  apply Finset.sum_congr rfl
  intro M _
  rw [bipartiteMatchingTerm_eq_kernel_prod]

/-- Integrating a selected family gives its coefficient times the matching terms in which
that family is allowed (the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
theorem bipartitePatternFamily_integral {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (C : Finset (BipartitePattern G)) :
    berezin n (bipartitePatternFamilyTerm c K A C *
      bilinearExp n (bipartiteSourceKernel G K A)) =
    (∏ P ∈ C, c P) * ∑ M : BipartitePerfectMatching G,
      if IsAllowedBipartitePatternFamily M C then bipartiteMatchingTerm K A M else 0 := by
  classical
  rw [bipartitePatternFamilyTerm_eq_weightedPairs, smul_mul_assoc, map_smul,
    smul_eq_mul]
  congr 1
  rw [bipartiteWeightedPairs, bipartiteWeightedInsertion]
  let test := fun σ : Equiv.Perm (Fin n) =>
    ((bipartiteFamilyEdges C).map Prod.fst).Nodup ∧
      ∀ e ∈ bipartiteFamilyEdges C, σ e.1 = e.2
  have hs := bipartitePermSum_eq_matchingSum G K A
    (fun σ => if test σ then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at hs
  rw [hs]
  apply Finset.sum_congr rfl
  intro M _
  simp only [test, bipartiteFamilyEdges_survival_iff]

/-- The finite Berezin identity of Lemma 4.2 [`lem:pattern-algebra`]. Coefficients are arbitrary complex
numbers, and the edge kernel may be singular. -/
theorem bipartitePatternBerezinIdentity {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) :
    bipartitePatternBerezinIntegral c K A = bipartitePatternMatchingSum c K A := by
  classical
  unfold bipartitePatternBerezinIntegral
  rw [bipartiteGrassmannExponential_eq_free_mul,
    bipartitePatternPotentialExp_eq_family_sum, Finset.mul_sum, map_sum]
  simp_rw [(bilinearExp_commute _ _).eq, bipartitePatternFamily_integral,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold bipartitePatternMatchingSum bipartitePatternPolynomial
  apply Finset.sum_congr rfl
  intro M _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro C _
  split_ifs <;> ring

end TiltedIsing.Impl.Dimers

end
