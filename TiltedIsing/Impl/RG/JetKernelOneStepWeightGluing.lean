-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelWeights
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic

/-!
# Diameter-weight gluing along selected tree lines

(W1)–(W2); the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. A rooted ordering of
clusters attaches each new cluster to the preceding union by its actual
selected line. Every child diameter and every line is charged once.
The endpoints need not be the child anchors.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The successive union of the root cluster and its first `n` children. -/
@[expose] def jetKernelOneStepClusterUnion {E : Type*}
    (X : ℕ → Set E) : ℕ → Set E
  | 0 => X 0
  | n + 1 => jetKernelOneStepClusterUnion X n ∪ X (n + 1)

/-- Each cluster belongs to the union once it has been attached. -/
theorem jetKernelOneStepClusterUnion_subset {E : Type*}
    (X : ℕ → Set E) (i n : ℕ) (hi : i ≤ n) :
    X i ⊆ jetKernelOneStepClusterUnion X n := by
  induction n with
  | zero =>
    have he : i = 0 := Nat.le_zero.mp hi
    subst i
    exact Set.Subset.rfl
  | succ n ih =>
    by_cases h : i ≤ n
    · exact (ih h).trans Set.subset_union_left
    · have he : i = n + 1 := by omega
      subst i
      exact Set.subset_union_right

/-- The two line endpoints lie in the two sets being
joined. The parameters are nonnegative. The conclusion is (W2) for one
attachment, with no factor per field, occurrence or derivative label. -/
theorem jetKernelOneStep_weight_union {E : Type*} [PseudoMetricSpace E]
    (X Y : Set E) (a b : E) (ha : a ∈ X) (hb : b ∈ Y)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (X ∪ Y))) ≤
      Real.exp (κ * Real.sqrt (s * Metric.diam X)) *
      Real.exp (κ * Real.sqrt (s * dist a b)) *
      Real.exp (κ * Real.sqrt (s * Metric.diam Y)) := by
  have hd := Metric.diam_union ha hb
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  exact hm.trans ((jetStretchedWeight_add κ s
    (Metric.diam X + dist a b) (Metric.diam Y) hκ hs
    (add_nonneg Metric.diam_nonneg dist_nonneg) Metric.diam_nonneg).trans
      (mul_le_mul_of_nonneg_right
        (jetStretchedWeight_add κ s (Metric.diam X) (dist a b)
          hκ hs Metric.diam_nonneg dist_nonneg) (Real.exp_pos _).le))

/-- `X` are the actual finite child point sets, `parent i`
is an earlier child, and `a i,b i` are the actual endpoints of its tree
line. Each attachment uses one child and one line. The conclusion glues
the complete diameter weight using each factor exactly once. Finiteness
is unnecessary for this inequality, so no boundedness premise is added. -/
theorem jetKernelOneStep_weight_tree_order {E : Type*} [PseudoMetricSpace E]
    (X : ℕ → Set E) (parent : ℕ → ℕ) (hp : ∀ i, parent i ≤ i)
    (a b : ℕ → E) (ha : ∀ i, a i ∈ X (parent i))
    (hb : ∀ i, b i ∈ X (i + 1))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (n : ℕ) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (jetKernelOneStepClusterUnion X n))) ≤
      (∏ i ∈ Finset.range (n + 1), Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
      ∏ i ∈ Finset.range n, Real.exp (κ * Real.sqrt (s * dist (a i) (b i))) := by
  induction n with
  | zero => simp [jetKernelOneStepClusterUnion]
  | succ n ih =>
    have hmem := jetKernelOneStepClusterUnion_subset X (parent n) n (hp n) (ha n)
    have h := jetKernelOneStep_weight_union (jetKernelOneStepClusterUnion X n)
      (X (n + 1)) (a n) (b n) hmem (hb n) κ s hκ hs
    apply h.trans
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ih
        (Real.exp_pos (κ * Real.sqrt (s * dist (a n) (b n)))).le)
        (Real.exp_pos (κ * Real.sqrt (s * Metric.diam (X (n + 1))))).le
    convert hm using 1 <;> simp only [Finset.prod_range_succ] <;> ring

/-- (W2) on a finite rooted ordering, without an extension of the
child family outside its actual finite carrier. -/
theorem jetKernelOneStep_weight_tree_fin {E : Type*} [PseudoMetricSpace E]
    (n : ℕ) (X : Fin (n + 1) → Set E)
    (parent : Fin n → Fin (n + 1)) (hp : ∀ i, (parent i).val ≤ i.val)
    (a b : Fin n → E) (ha : ∀ i, a i ∈ X (parent i))
    (hb : ∀ i, b i ∈ X i.succ)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam (⋃ i, X i))) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
      ∏ i, Real.exp (κ * Real.sqrt (s * dist (a i) (b i))) := by
  induction n with
  | zero =>
    have hu : (⋃ i : Fin 1, X i) = X 0 := by
      ext z
      simp only [Set.mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => (Subsingleton.elim i 0) ▸ hi, fun hi => ⟨0, hi⟩⟩
    simp [hu]
  | succ n ih =>
    let X' : Fin (n + 1) → Set E := fun i => X i.castSucc
    let parent' : Fin n → Fin (n + 1) := fun i =>
      ⟨(parent i.castSucc).val, by have h := hp i.castSucc; simp only [Fin.val_castSucc] at h; omega⟩
    have hparent (i : Fin n) : (parent' i).castSucc = parent i.castSucc := Fin.ext rfl
    have hp' (i : Fin n) : (parent' i).val ≤ i.val := hp i.castSucc
    have ha' (i : Fin n) : a i.castSucc ∈ X' (parent' i) := by
      change a i.castSucc ∈ X (parent' i).castSucc
      rw [hparent]
      exact ha i.castSucc
    have hb' (i : Fin n) : b i.castSucc ∈ X' i.succ := by
      simpa only [X', Fin.succ_castSucc] using hb i.castSucc
    have hi := ih X' parent' hp' (fun i => a i.castSucc) (fun i => b i.castSucc)
      ha' hb'
    let j : Fin (n + 1) := ⟨(parent (Fin.last n)).val, by
      have h := hp (Fin.last n); simp only [Fin.val_last] at h; omega⟩
    have hj : j.castSucc = parent (Fin.last n) := Fin.ext rfl
    have hm : a (Fin.last n) ∈ ⋃ i, X' i := by
      apply Set.mem_iUnion.mpr
      refine ⟨j, ?_⟩
      change a (Fin.last n) ∈ X j.castSucc
      rw [hj]
      exact ha _
    have hlast : b (Fin.last n) ∈ X (Fin.last (n + 1)) := by
      simpa using hb (Fin.last n)
    have hu : (⋃ i, X i) = (⋃ i, X' i) ∪ X (Fin.last (n + 1)) := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last _, hi⟩
    rw [hu]
    apply (jetKernelOneStep_weight_union _ _ _ _ hm hlast κ s hκ hs).trans
    have hm' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hi
        (Real.exp_pos (κ * Real.sqrt (s * dist (a (Fin.last n)) (b (Fin.last n))))).le)
      (Real.exp_pos (κ * Real.sqrt (s * Metric.diam (X (Fin.last (n + 1)))))).le
    rw [Fin.prod_univ_castSucc (fun i => Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))),
      Fin.prod_univ_castSucc (fun i => Real.exp (κ * Real.sqrt (s * dist (a i) (b i))))]
    convert hm' using 1 <;> dsimp only [X'] <;> ring

/-- The tuple diameter is exactly the metric diameter of its embedded
finite point set. This identifies the norm's actual weight with (W2). -/
theorem jetKernelOneStep_diameter_eq_range {n : ℕ}
    (x : Fin n → ℤ × ℤ) :
    (jetPositionDiameter x : ℝ) =
      Metric.diam (Set.range (fun i => rgIntegerDisplacement (x i))) := by
  have he (i j : Fin n) :
      dist (rgIntegerDisplacement (x i)) (rgIntegerDisplacement (x j)) =
        ‖rgIntegerDisplacement (x i - x j)‖ := by
    rw [dist_eq_norm]
    congr 1
    ext <;> simp [rgIntegerDisplacement]
  apply le_antisymm
  · have h : jetPositionDiameter x ≤
        ⟨Metric.diam (Set.range (fun i => rgIntegerDisplacement (x i))),
          Metric.diam_nonneg⟩ := by
      unfold jetPositionDiameter
      apply Finset.sup_le
      intro ij _
      change ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖ ≤ _
      rw [← he]
      exact Metric.dist_le_diam_of_mem (Set.finite_range _).isBounded
        (Set.mem_range_self _) (Set.mem_range_self _)
    exact h
  · apply Metric.diam_le_of_forall_dist_le (NNReal.coe_nonneg _)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [he]
    exact_mod_cast (Finset.le_sup (s := Finset.univ)
      (f := fun ij : Fin n × Fin n =>
        ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊)
      (Finset.mem_univ (i,j)))

/-- A finite union of finite child tuples is bounded. -/
theorem jetKernelOneStep_clusterUnion_bounded
    (f : ℕ → ℕ) (x : (i : ℕ) → Fin (f i) → ℤ × ℤ) (n : ℕ) :
    Bornology.IsBounded (jetKernelOneStepClusterUnion
      (fun i => Set.range (fun j => rgIntegerDisplacement (x i j))) n) := by
  induction n with
  | zero => exact (Set.finite_range _).isBounded
  | succ n ih => exact ih.union (Set.finite_range _).isBounded

/-- The children `x`, selected parent endpoints `u,v`,
and retained output `z` are actual lattice tuples. `hz` says precisely
that output occurrences were retained from the complete input words.
The bound charges each complete child weight and each selected tree
line once, with no dependence on the retained degree. -/
theorem jetKernelOneStep_weight_retained_tree
    (f : ℕ → ℕ) (x : (i : ℕ) → Fin (f i) → ℤ × ℤ)
    (parent : ℕ → ℕ) (hp : ∀ i, parent i ≤ i)
    (u : (i : ℕ) → Fin (f (parent i)))
    (v : (i : ℕ) → Fin (f (i + 1)))
    (n m : ℕ) (z : Fin m → ℤ × ℤ)
    (hz : ∀ j, ∃ i, i ≤ n ∧ ∃ k, x i k = z j)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    jetPositionWeight κ s z ≤
      (∏ i ∈ Finset.range (n + 1), jetPositionWeight κ s (x i)) *
      ∏ i ∈ Finset.range n,
        Real.exp (κ * Real.sqrt (s *
          ‖rgIntegerDisplacement (x (parent i) (u i) - x (i + 1) (v i))‖)) := by
  let X := fun i => Set.range (fun j => rgIntegerDisplacement (x i j))
  have hsub : Set.range (fun j => rgIntegerDisplacement (z j)) ⊆
      jetKernelOneStepClusterUnion X n := by
    rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi, k, hk⟩ := hz j
    apply jetKernelOneStepClusterUnion_subset X i n hi
    exact ⟨k, congrArg rgIntegerDisplacement hk⟩
  have hd := Metric.diam_mono hsub (jetKernelOneStep_clusterUnion_bounded f x n)
  have hmono := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  rw [← jetKernelOneStep_diameter_eq_range] at hmono
  apply hmono.trans
  have ht := jetKernelOneStep_weight_tree_order X parent hp
    (fun i => rgIntegerDisplacement (x (parent i) (u i)))
    (fun i => rgIntegerDisplacement (x (i + 1) (v i)))
    (fun i => Set.mem_range_self _) (fun i => Set.mem_range_self _) κ s hκ hs n
  have hdif (a b : ℤ × ℤ) :
      rgIntegerDisplacement a - rgIntegerDisplacement b = rgIntegerDisplacement (a - b) := by
    ext <;> simp [rgIntegerDisplacement]
  dsimp only [X] at ht
  simp_rw [← jetKernelOneStep_diameter_eq_range, dist_eq_norm, hdif] at ht
  exact ht

end TiltedIsing.Impl.RG
