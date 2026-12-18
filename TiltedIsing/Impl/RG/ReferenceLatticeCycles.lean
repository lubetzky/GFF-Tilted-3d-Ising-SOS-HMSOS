-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubble
public import TiltedIsing.Impl.RG.ReferenceDensityTorusCycleInsertionLimit
import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-!
# Symmetrized chiral cycles on a general period lattice 

On the torus `ℝ² / Bℤ²` the symmetrized chiral cycle with at least three propagators and a
nonzero periodic transfer vanishes after ultraviolet removal, at fixed `B`:

* for at least four propagators, by Ward telescoping: the reciprocal-difference identity of the
 uncut propagator at the marked transfer, summed over the insertion edges, telescopes to the
 difference of a summable product and its translate by the transfer
 (`referenceLatticeUncutCycleInsertion_tsum_eq_zero`);
* for three propagators, by pairing the two cyclic orders under the central inversion
 `k ↦ -k - 𝟙` composed with the translation by the total transfer
 (`referenceLatticeUncutCubicCycle_tsum_eq_zero`); the inversion negates every antiperiodic
 momentum on every lattice, so no quarter turn is used.

The ultraviolet limit is dominated convergence for absolutely summable cycle products. This is
the general-lattice version of `ReferenceDensityTorusCycleWard.lean`,
`ReferenceDensityTorusCycleInsertionLimit.lean` and `ReferenceDensityTorusOrderedCycles.lean`
(§5.7.3 [`sec:height-gaussianity`]), whose results are recovered at `B = L • 1`
(`referenceLatticeCutoffOrderedCycle_tendsto_zero_smul_one`,
`referenceLatticeUncutCubicCycle_tsum_eq_zero_smul_one`).
-/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-! ### Ward telescoping -/

/-- The uncut loop sum over the insertions of a nonzero transfer vanishes, given summability of
the shorter product. -/
theorem referenceLatticeUncutCycleInsertion_tsum_eq_zero_of_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ 0)
    (s : List (ℤ × ℤ))
    (hs : Summable (fun k : ℤ × ℤ =>
      (s.map (fun a => referenceLatticeUncutMultiplier B ω (k + a))).prod)) :
    (∑' k : ℤ × ℤ, referenceDensityCycleInsertionSum
      (fun a => referenceLatticeUncutMultiplier B ω (k + a))
      (fun a => referenceLatticeUncutMultiplier B ω (k + a + p)) s) = 0 := by
  let F (k : ℤ × ℤ) := (s.map (fun a => referenceLatticeUncutMultiplier B ω (k + a))).prod
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight p
  have he (k : ℤ × ℤ) : e k = k + p := rfl
  have hshift : Summable (F ∘ e) := e.summable_iff.mpr hs
  let d := referenceDensityDiracDispersion ω (referenceLatticePeriodicComplexMomentum B p)
  have hd : d ≠ 0 := referenceLatticePeriodicDiracDispersion_ne_zero B hB ω hp
  have hinsert (k : ℤ × ℤ) :
      d * referenceDensityCycleInsertionSum
        (fun a => referenceLatticeUncutMultiplier B ω (k + a))
        (fun a => referenceLatticeUncutMultiplier B ω (k + a + p)) s =
        F k - (F ∘ e) k := by
    rw [referenceDensityCycleInsertionSum_mul _ _ _ (fun a =>
      referenceLatticeUncutMultiplier_ward B hB ω (k + a) p)]
    simp only [F, Function.comp_apply, he, add_right_comm]
  apply (mul_eq_zero.mp ?_).resolve_left hd
  rw [← tsum_mul_left]
  simp_rw [hinsert]
  rw [hs.tsum_sub hshift]
  change (∑' k, F k) - (∑' k, F (e k)) = 0
  rw [e.tsum_eq F, sub_self]

/-! ### Absolute summability and the ultraviolet limit -/

private theorem latticeCycleProd_norm_le_sum_pow {A : Type*} (f : A → ℂ) (s : List A)
    (hs : 0 < s.length) :
    ‖(s.map f).prod‖ ≤ ∑ i : Fin s.length, ‖f (s.get i)‖ ^ s.length := by
  have hprod : (s.map f).prod = ∏ i : Fin s.length, f (s.get i) := by
    rw [← List.ofFn_getElem_eq_map, List.prod_ofFn]
    rfl
  rw [hprod, norm_prod]
  obtain ⟨i, hi, hi_max⟩ := Finset.exists_max_image Finset.univ
    (fun i : Fin s.length => ‖f (s.get i)‖)
    ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  calc
    _ ≤ ∏ _ : Fin s.length, ‖f (s.get i)‖ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hi_max
    _ = ‖f (s.get i)‖ ^ s.length := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun j : Fin s.length => ‖f (s.get j)‖ ^ s.length)
      (fun _ _ => by positivity) hi

private theorem latticeNorm_cycle_prod_le {A : Type*} (f g : A → ℂ)
    (h : ∀ a, ‖f a‖ ≤ ‖g a‖) (s : List A) :
    ‖(s.map f).prod‖ ≤ ‖(s.map g).prod‖ := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_mul (h a) ih (norm_nonneg _) (norm_nonneg _)

/-- A product of at least three shifted uncut propagators is absolutely summable. -/
theorem referenceLatticeUncutCycleProduct_norm_summable
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (s : List (ℤ × ℤ))
    (hs : 2 < s.length) :
    Summable (fun k : ℤ × ℤ =>
      ‖(s.map (fun a => referenceLatticeUncutMultiplier B ω (k + a))).prod‖) := by
  have hsum : Summable (fun k : ℤ × ℤ => ∑ i : Fin s.length,
      ‖referenceLatticeUncutMultiplier B ω (k + s.get i)‖ ^ s.length) :=
    summable_sum (s := Finset.univ) (fun i _ =>
      referenceLatticeUncutMultiplier_norm_pow_summable B hB ω (s.get i) hs)
  apply hsum.of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact latticeCycleProd_norm_le_sum_pow _ s (by omega)

/-- At each cutoff a cycle product with at least three propagators is absolutely summable. -/
theorem referenceLatticeCutoffCycleProduct_norm_summable (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (s : List (ℤ × ℤ))
    (hs : 2 < s.length) :
    Summable (fun k : ℤ × ℤ =>
      ‖(s.map (fun a => referenceLatticeRawPropagatorMultiplier χ B N ω (k + a))).prod‖) := by
  apply (referenceLatticeUncutCycleProduct_norm_summable B hB ω s hs).of_norm_bounded
  intro k
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact latticeNorm_cycle_prod_le _ _
    (fun a => referenceLatticeRawPropagatorMultiplier_norm_le_uncut χ B N ω (k + a)) s

/-- At fixed `B` the absolute loop sum is bounded uniformly in the cutoff and in the transfers,
by the number of currents times the absolute uncut trace. -/
theorem referenceLatticeCutoffCycleProduct_tsum_norm_le (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (s : List (ℤ × ℤ))
    (hs : 2 < s.length) :
    (∑' k : ℤ × ℤ,
      ‖(s.map (fun a => referenceLatticeRawPropagatorMultiplier χ B N ω (k + a))).prod‖) ≤
      s.length * ∑' k : ℤ × ℤ, ‖referenceLatticeUncutMultiplier B ω k‖ ^ s.length := by
  let f (k : ℤ × ℤ) := ‖(s.map (fun a =>
    referenceLatticeRawPropagatorMultiplier χ B N ω (k + a))).prod‖
  let G (i : Fin s.length) (k : ℤ × ℤ) :=
    ‖referenceLatticeUncutMultiplier B ω (k + s.get i)‖ ^ s.length
  have hG (i : Fin s.length) : Summable (G i) :=
    referenceLatticeUncutMultiplier_norm_pow_summable B hB ω (s.get i) hs
  have hsum : Summable (fun k => ∑ i, G i k) :=
    summable_sum (s := Finset.univ) (fun i _ => hG i)
  have hle (k : ℤ × ℤ) : f k ≤ ∑ i, G i k :=
    (latticeNorm_cycle_prod_le _ _
      (fun a => referenceLatticeRawPropagatorMultiplier_norm_le_uncut χ B N ω (k + a)) s).trans
      (latticeCycleProd_norm_le_sum_pow _ s (by omega))
  have hf : Summable f := referenceLatticeCutoffCycleProduct_norm_summable χ B hB N ω s hs
  calc
    (∑' k, f k) ≤ ∑' k, ∑ i, G i k := hf.tsum_le_tsum hle hsum
    _ = ∑ i, ∑' k, G i k := Summable.tsum_finsetSum (fun i _ => hG i)
    _ = _ := by
      have hshift (i : Fin s.length) :
          (∑' k, G i k) = ∑' k : ℤ × ℤ,
            ‖referenceLatticeUncutMultiplier B ω k‖ ^ s.length :=
        (Equiv.addRight (s.get i)).tsum_eq
          (fun k : ℤ × ℤ => ‖referenceLatticeUncutMultiplier B ω k‖ ^ s.length)
      simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Ultraviolet removal of a fixed cycle product with at least three propagators, at fixed `B`. -/
theorem referenceLatticeCycleProduct_tendsto_uncut (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (s : List (ℤ × ℤ))
    (hs : 2 < s.length) :
    Tendsto (fun N : ℕ => ∑' k : ℤ × ℤ,
      (s.map (fun a => referenceLatticeRawPropagatorMultiplier χ B N ω (k + a))).prod)
      atTop (𝓝 (∑' k : ℤ × ℤ,
        (s.map (fun a => referenceLatticeUncutMultiplier B ω (k + a))).prod)) := by
  apply tendsto_tsum_of_dominated_convergence
    (referenceLatticeUncutCycleProduct_norm_summable B hB ω s hs)
  · intro k
    apply tendsto_const_nhds.congr'
    clear hs
    induction s with
    | nil => exact Filter.Eventually.of_forall fun _ => rfl
    | cons a s ih =>
      filter_upwards [referenceLatticeCutoffMultiplier_eventually_one χ B (k + a), ih]
        with N hN htail
      simp only [List.map_cons, List.prod_cons]
      rw [← htail, referenceLatticeRawPropagatorMultiplier_eq_cutoff_mul_uncut, hN,
        Complex.ofReal_one, one_mul]
  · exact Filter.Eventually.of_forall fun N k =>
      latticeNorm_cycle_prod_le _ _
        (fun a => referenceLatticeRawPropagatorMultiplier_norm_le_uncut χ B N ω (k + a)) s

/-- All insertions of a marked nonzero transfer into a cycle with at least three propagators sum to
zero after ultraviolet removal. -/
theorem referenceLatticeUncutCycleInsertion_tsum_eq_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (p : ℤ × ℤ) (hp : p ≠ 0)
    (s : List (ℤ × ℤ)) (hs : 2 < s.length) :
    (∑' k : ℤ × ℤ, referenceDensityCycleInsertionSum
      (fun a => referenceLatticeUncutMultiplier B ω (k + a))
      (fun a => referenceLatticeUncutMultiplier B ω (k + a + p)) s) = 0 :=
  referenceLatticeUncutCycleInsertion_tsum_eq_zero_of_summable B hB ω p hp s
    (referenceLatticeUncutCycleProduct_norm_summable B hB ω s hs).of_norm

/-- The ordered insertion weights of a marked nonzero transfer sum to zero after ultraviolet
removal, at fixed `B`. -/
theorem referenceLatticeUncutOrderedInsertionWeights_tsum_eq_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (p q : ℤ × ℤ) (hp : p ≠ 0)
    (t : List (ℤ × ℤ)) (ht : 2 ≤ t.length) :
    (∑' k : ℤ × ℤ, ((t.permutations'Aux p).map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceLatticeUncutMultiplier B ω (k + b))).prod)).sum) = 0 := by
  simp_rw [← referenceDensityCycleInsertionSum_eq_orderedWeights]
  simpa only [add_assoc] using referenceLatticeUncutCycleInsertion_tsum_eq_zero B hB ω p hp
    (referenceDensityCycleOffsets 0 (t ++ [q])) (by simp; omega)

/-! ### The cubic cycle by the central inversion -/

/-- The two cyclic orders of a cubic chiral loop cancel under the central inversion of the loop
label composed with the translation by the total transfer. -/
theorem referenceLatticeUncutCubicCycle_tsum_eq_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (p x : ℤ × ℤ) :
    (∑' k : ℤ × ℤ,
      (referenceLatticeUncutMultiplier B ω k *
        referenceLatticeUncutMultiplier B ω (k + p) *
        referenceLatticeUncutMultiplier B ω (k + (p + x)) +
      referenceLatticeUncutMultiplier B ω k *
        referenceLatticeUncutMultiplier B ω (k + x) *
        referenceLatticeUncutMultiplier B ω (k + (x + p)))) = 0 := by
  let G := referenceLatticeUncutMultiplier B ω
  let F (k : ℤ × ℤ) := G k * G (k + p) * G (k + (p + x))
  let R (k : ℤ × ℤ) := referenceLatticeInversion k - (p + x)
  have hR : Function.Involutive R := by
    intro k
    ext <;> dsimp [R, referenceLatticeInversion] <;> omega
  let e := hR.toPerm R
  have h₁ (k : ℤ × ℤ) : R k = referenceLatticeInversion (k + (x + p)) := by
    ext <;> dsimp [R, referenceLatticeInversion] <;> omega
  have h₂ (k : ℤ × ℤ) : R k + p = referenceLatticeInversion (k + x) := by
    ext <;> dsimp [R, referenceLatticeInversion] <;> omega
  have h₃ (k : ℤ × ℤ) : R k + (p + x) = referenceLatticeInversion k := by
    ext <;> dsimp [R, referenceLatticeInversion] <;> omega
  have hF (k : ℤ × ℤ) :
      G k * G (k + x) * G (k + (x + p)) = -(F (e k)) := by
    change _ = -(G (R k) * G (R k + p) * G (R k + (p + x)))
    rw [h₂ k, h₃ k, h₁ k]
    simp only [G, referenceLatticeUncutMultiplier_inversion]
    ring
  have hs : Summable F := by
    have H := (referenceLatticeUncutCycleProduct_norm_summable B hB ω [0, p, p + x]
      (by simp)).of_norm
    simpa [F, G, mul_assoc] using H
  have he : Summable (F ∘ e) := e.summable_iff.mpr hs
  change (∑' k : ℤ × ℤ, (F k + G k * G (k + x) * G (k + (x + p)))) = 0
  simp_rw [hF]
  have hneg : Summable (fun k => -(F (e k))) := he.neg
  rw [hs.tsum_add hneg, tsum_neg, e.tsum_eq, add_neg_cancel]

/-! ### The symmetrized cycle -/

private theorem latticeSum_map_flatMap {A C : Type*} (l : List A) (f : A → List C)
    (g : C → ℂ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem latticeTsum_list_sum {A : Type*} (l : List A) (f : A → (ℤ × ℤ) → ℂ)
    (hs : ∀ a ∈ l, Summable (f a)) :
    (∑' k, (l.map (fun a => f a k)).sum) = (l.map (fun a => ∑' k, f a k)).sum := by
  have hs' (l' : List A) (hl' : ∀ a ∈ l', Summable (f a)) :
      Summable (fun k => (l'.map (fun a => f a k)).sum) := by
    induction l' with
    | nil => simp
    | cons a l' ih =>
      exact (hl' a (by simp)).add (ih (fun b hb => hl' b (by simp [hb])))
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [(hs a (by simp)).tsum_add (hs' l (fun b hb => hs b (by simp [hb])))]
    rw [ih (fun b hb => hs b (by simp [hb]))]

private theorem latticeTsum_list_sum_eq_zero {A : Type*} (l : List A) (f : A → (ℤ × ℤ) → ℂ)
    (hs : ∀ a ∈ l, Summable (f a)) (hz : ∀ a ∈ l, (∑' k, f a k) = 0) :
    (∑' k, (l.map (fun a => f a k)).sum) = 0 := by
  rw [latticeTsum_list_sum _ _ hs]
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, hz a (by simp), zero_add]
    exact ih (fun b hb => hs b (by simp [hb])) (fun b hb => hz b (by simp [hb]))

/-- With a nonzero marked transfer and at least four currents, the uncut sum over all cyclic
orders vanishes at fixed `B`. -/
theorem referenceLatticeUncutOrderedCycleSum_tsum_eq_zero
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool) (p q : ℤ × ℤ) (hp : p ≠ 0)
    (t : List (ℤ × ℤ)) (ht : 2 ≤ t.length) :
    (∑' k : ℤ × ℤ, (((p :: t).permutations').map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceLatticeUncutMultiplier B ω (k + b))).prod)).sum) = 0 := by
  simp only [List.permutations', latticeSum_map_flatMap]
  apply latticeTsum_list_sum_eq_zero
  · intro u hu
    let G (k b : ℤ × ℤ) := referenceLatticeUncutMultiplier B ω (k + b)
    have hf (v : List (ℤ × ℤ)) (hv : 2 < v.length + 1) :
        Summable (fun k : ℤ × ℤ =>
          ((referenceDensityCycleOffsets 0 (v ++ [q])).map (G k)).prod) := by
      exact (referenceLatticeUncutCycleProduct_norm_summable B hB ω
        (referenceDensityCycleOffsets 0 (v ++ [q])) (by simpa using hv)).of_norm
    change Summable (fun k : ℤ × ℤ => ((u.permutations'Aux p).map fun v =>
      ((referenceDensityCycleOffsets 0 (v ++ [q])).map (G k)).prod).sum)
    have hlen : ∀ v ∈ u.permutations'Aux p, 2 < v.length + 1 := by
      intro v hv
      have hp' := (List.mem_permutations'.mp (show v ∈ (p :: u).permutations' from
        List.mem_flatMap.mpr ⟨u, List.mem_permutations'.mpr (List.Perm.refl u), hv⟩)).length_eq
      have hu' := (List.mem_permutations'.mp hu).length_eq
      simp only [List.length_cons] at hp'
      omega
    generalize u.permutations'Aux p = l at hlen ⊢
    induction l with
    | nil => simp
    | cons v l ih =>
      exact (hf v (hlen v (by simp))).add (ih (fun a ha => hlen a (by simp [ha])))
  · intro u hu
    have hu' := (List.mem_permutations'.mp hu).length_eq
    exact referenceLatticeUncutOrderedInsertionWeights_tsum_eq_zero B hB ω p q hp u (by omega)

private theorem latticeUncut_ordered_sum_zero (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (ω : Bool) (s : List (ℤ × ℤ)) (q : ℤ × ℤ) (hs : 2 ≤ s.length)
    (hclose : s.sum + q = 0) (hnonzero : q ≠ 0 ∨ ∃ p ∈ s, p ≠ 0) :
    (∑' k : ℤ × ℤ, (s.permutations'.map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceLatticeUncutMultiplier B ω (k + b))).prod)).sum) = 0 := by
  by_cases hlen : 3 ≤ s.length
  · have hmark : ∃ p ∈ s, p ≠ 0 := by
      by_contra! h
      have zero_sum (t : List (ℤ × ℤ)) (h : ∀ p ∈ t, p = 0) :
          t.sum = 0 := by
        induction t with
        | nil => rfl
        | cons a t ih =>
          simp only [List.sum_cons, h a (by simp), zero_add]
          exact ih (fun b hb => h b (by simp [hb]))
      have hq : q = 0 := by simpa [zero_sum s h] using hclose
      exact hnonzero.elim (fun he => he hq) (fun ⟨p, hp, hp0⟩ => hp0 (h p hp))
    obtain ⟨p, hp, hp0⟩ := hmark
    have hperm := List.perm_cons_erase hp
    have hlen' : 2 ≤ (s.erase p).length := by
      have hl := hperm.length_eq
      simp only [List.length_cons] at hl
      omega
    trans (∑' k : ℤ × ℤ, (((p :: s.erase p).permutations').map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map
        (fun b => referenceLatticeUncutMultiplier B ω (k + b))).prod)).sum)
    · apply tsum_congr
      intro k
      exact (hperm.permutations'.map _).sum_eq
    · exact referenceLatticeUncutOrderedCycleSum_tsum_eq_zero B hB ω p q hp0 _ hlen'
  · match s with
    | [] => simp at hs
    | [_] => simp at hs
    | p :: x :: t =>
      have ht : t = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hlen
        omega
      subst t
      simpa [List.permutations', List.permutations'Aux, referenceDensityCycleOffsets, mul_assoc]
        using referenceLatticeUncutCubicCycle_tsum_eq_zero B hB ω p x

/-- **Cycle vanishing on a general lattice.** At fixed `B`, the ultraviolet limit of the
symmetrized cycle with at least three propagators is zero as soon as one periodic transfer is
nonzero. The closing equation is conservation of the total transfer. -/
theorem referenceLatticeCutoffOrderedCycle_tendsto_zero_of_nonzeroTransfer
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (ω : Bool)
    (s : List (ℤ × ℤ)) (q : ℤ × ℤ) (hs : 2 ≤ s.length) (hclose : s.sum + q = 0)
    (hnonzero : q ≠ 0 ∨ ∃ p ∈ s, p ≠ 0) :
    Tendsto (fun N : ℕ => ∑' k : ℤ × ℤ, (s.permutations'.map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map (fun b =>
        referenceLatticeRawPropagatorMultiplier χ B N ω (k + b))).prod)).sum)
      atTop (𝓝 0) := by
  let l := s.permutations'
  let S (u : List (ℤ × ℤ)) := referenceDensityCycleOffsets 0 (u ++ [q])
  let F (N : ℕ) (u : List (ℤ × ℤ)) (k : ℤ × ℤ) :=
    ((S u).map (fun b => referenceLatticeRawPropagatorMultiplier χ B N ω (k + b))).prod
  let f (u : List (ℤ × ℤ)) (k : ℤ × ℤ) :=
    ((S u).map (fun b => referenceLatticeUncutMultiplier B ω (k + b))).prod
  have hl (u : List (ℤ × ℤ)) (hu : u ∈ l) : 2 < (S u).length := by
    have he := (List.mem_permutations'.mp hu).length_eq
    simp [S, he]
    omega
  have hf u (hu : u ∈ l) : Summable (f u) :=
    (referenceLatticeUncutCycleProduct_norm_summable B hB ω _ (hl u hu)).of_norm
  have hF N u (hu : u ∈ l) : Summable (F N u) :=
    (referenceLatticeCutoffCycleProduct_norm_summable χ B hB N ω _ (hl u hu)).of_norm
  have hz : (l.map (fun u => ∑' k, f u k)).sum = 0 :=
    (latticeTsum_list_sum l f hf).symm.trans
      (latticeUncut_ordered_sum_zero B hB ω s q hs hclose hnonzero)
  change Tendsto (fun N => ∑' k, (l.map (fun u => F N u k)).sum) _ _
  simp_rw [fun N : ℕ => latticeTsum_list_sum l (F N) (hF N)]
  rw [← hz]
  have h (u : List (ℤ × ℤ)) (hu : u ∈ l) :
      Tendsto (fun N => ∑' k, F N u k) atTop (𝓝 (∑' k, f u k)) :=
    referenceLatticeCycleProduct_tendsto_uncut χ B hB ω (S u) (hl u hu)
  have H (l' : List (List (ℤ × ℤ)))
      (h' : ∀ u ∈ l', Tendsto (fun N => ∑' k, F N u k) atTop (𝓝 (∑' k, f u k))) :
      Tendsto (fun N => (l'.map (fun u => ∑' k, F N u k)).sum) atTop
        (𝓝 ((l'.map (fun u => ∑' k, f u k)).sum)) := by
    induction l' with
    | nil => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    | cons u t ih =>
      exact (h' u (by simp)).add (ih (fun b hb => h' b (by simp [hb])))
  exact H l h

/-! ### Square instances -/

/-- The square statement `referenceDensityCutoffOrderedCycle_tendsto_zero_of_nonzeroTransfer`
is the lattice statement at `B = L • 1` with the honeycomb profile. -/
theorem referenceLatticeCutoffOrderedCycle_tendsto_zero_smul_one
    (L : ℝ) (hL : 0 < L) (ω : Bool) (s : List (ℤ × ℤ)) (q : ℤ × ℤ)
    (hs : 2 ≤ s.length) (hclose : s.sum + q = 0)
    (hnonzero : q ≠ 0 ∨ ∃ p ∈ s, p ≠ 0) :
    Tendsto (fun N : ℕ => ∑' k : ℤ × ℤ, (s.permutations'.map (fun u =>
      ((referenceDensityCycleOffsets 0 (u ++ [q])).map (fun b =>
        referenceDensityRawPropagatorMultiplier L hL N ω (k + b))).prod)).sum)
      atTop (𝓝 0) := by
  have h := referenceLatticeCutoffOrderedCycle_tendsto_zero_of_nonzeroTransfer
    referenceLatticeHoneycombProfile (L • 1) (referenceLattice_smul_one_det_ne_zero hL.ne') ω s q hs
    hclose hnonzero
  simp_rw [referenceLatticeRawPropagatorMultiplier_smul_one_eq hL] at h
  exact h

/-- The square cubic cancellation `referenceDensityUncutCubicCycle_tsum_eq_zero` (proved
there by two quarter turns) is the lattice statement at `B = L • 1`. -/
theorem referenceLatticeUncutCubicCycle_tsum_eq_zero_smul_one
    (L : ℝ) (hL : 0 < L) (ω : Bool) (p x : ℤ × ℤ) :
    (∑' k : ℤ × ℤ,
      (referenceDensityUncutMultiplier L ω k *
        referenceDensityUncutMultiplier L ω (k + p) *
        referenceDensityUncutMultiplier L ω (k + (p + x)) +
      referenceDensityUncutMultiplier L ω k *
        referenceDensityUncutMultiplier L ω (k + x) *
        referenceDensityUncutMultiplier L ω (k + (x + p)))) = 0 := by
  have h := referenceLatticeUncutCubicCycle_tsum_eq_zero (L • 1)
    (referenceLattice_smul_one_det_ne_zero hL.ne') ω p x
  rwa [referenceLatticeUncutMultiplier_smul_one_eq hL.ne'] at h

/-! ### Cycle vanishing on a general lattice

```lean
theorem referenceLatticeCutoffOrderedCycle_tendsto_zero_of_nonzeroTransfer
 (χ : ReferenceLatticeProfile) (B: Matrix (Fin 2) (Fin 2) ℝ) (hB: B.det ≠ 0) (ω : Bool)
 (s: List (ℤ × ℤ)) (q: ℤ × ℤ) (hs: 2 ≤ s.length) (hclose: s.sum + q = 0)
 (hnonzero: q ≠ 0 ∨ ∃ p ∈ s, p ≠ 0):
 Tendsto (fun N: ℕ => ∑' k: ℤ × ℤ, (s.permutations'.map (fun u =>
 ((referenceDensityCycleOffsets 0 (u ++ [q])).map (fun b =>
 referenceLatticeRawPropagatorMultiplier χ B N ω (k + b))).prod)).sum)
 atTop (𝓝 0)
```

- Source: §5.7.3 [`sec:height-gaussianity`] (higher chiral cycles vanish after ultraviolet removal); for the general-lattice mechanism (Ward telescoping for `m ≥ 4`, central inversion for
 `m = 3`).
- Quantifiers: for every admissible profile `χ`, every invertible `B`, every chirality, every list
 `s` of at least two transfers closed by `q`, with one nonzero transfer; the limit is `N → ∞` at
 fixed `B`. No uniformity in `B` is asserted (this is a fixed-volume statement; the limit value
 `0` does not depend on `B`).
- Premises: `hB` (the torus is nondegenerate), `hs`, `hclose`, `hnonzero` are the hypotheses of
 the square statement; none is added.
- Square instance: `referenceLatticeCutoffOrderedCycle_tendsto_zero_smul_one` is literally the
 square statement.
-/

end TiltedIsing.Impl.RG
