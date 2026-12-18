-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.RootedPolymerConvergence

import Mathlib.Tactic

/-!
# Anchored cluster sums over arbitrary contour types by finite exhaustion

`eq:ising-anchored-clusters` (§6.6.1 [`sec:ising-bubbles`]) is proved for finite contour
families from the rooted estimate of the input `RootedPolymerConvergenceInput`, and
extended here to arbitrary contour types by finite exhaustion. The input requires global
summability of the weights, which fails for translation-invariant families on the plane or on an
infinite cylinder; this module therefore applies it only to the finite polymer type of contours
occurring in a given finite set of ordered clusters, and bounds every finite partial sum.

The relabelling and anchoring lemmas below are the permutation symmetry of the Ursell coefficient
and the rooting step that distinguishes a contour touching the plaquette as root, before
eq. (6.41) [`eq:ising-anchored-clusters`] (§6.6.1 [`sec:ising-bubbles`]), which turns `1/k!` into `1/(k-1)!`; they repeat,
for an arbitrary finite polymer type, the private lemmas of `Ising/ClusterConvergence.lean`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.RGExternalDraft

noncomputable section

/-- The graph on the relabelled vertices, represented in the repository's canonical
`i < j` edge format. -/
private noncomputable def relabelFiniteGraph {k : ℕ} (E : FiniteGraph k)
    (e : Equiv.Perm (Fin (k + 1))) : FiniteGraph k := by
  classical
  exact Finset.univ.filter fun edge : FiniteGraphEdge k =>
    graphAdjacent E (e edge.1.1) (e edge.1.2)
private theorem graphAdjacent_symm {k : ℕ} (E : FiniteGraph k)
    (i j : Fin (k + 1)) : graphAdjacent E i j ↔ graphAdjacent E j i := by
  by_cases hij : i = j
  · subst j
    simp [graphAdjacent]
  · rcases lt_or_gt_of_ne hij with hij | hji
    · simp [graphAdjacent, hij, not_lt_of_gt hij]
    · simp [graphAdjacent, hji, not_lt_of_gt hji]

private theorem graphAdjacent_relabel {k : ℕ} (E : FiniteGraph k)
    (e : Equiv.Perm (Fin (k + 1))) (i j : Fin (k + 1)) :
    graphAdjacent (relabelFiniteGraph E e) i j ↔
      graphAdjacent E (e i) (e j) := by
  by_cases hij : i < j
  · rw [graphAdjacent]
    simp only [dif_pos hij]
    change (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ relabelFiniteGraph E e ↔ _
    simp [relabelFiniteGraph]
  · by_cases hji : j < i
    · rw [graphAdjacent]
      simp only [dif_neg hij, dif_pos hji]
      change (⟨(j, i), hji⟩ : FiniteGraphEdge k) ∈ relabelFiniteGraph E e ↔ _
      simp only [relabelFiniteGraph, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (graphAdjacent_symm E (e i) (e j)).symm
    · have heq : i = j := by omega
      subst j
      simp [graphAdjacent]
private theorem reflTransGen_mapEquiv {α : Type*} {r s : α → α → Prop}
    (e : Equiv.Perm α) (hrel : ∀ i j, r i j ↔ s (e i) (e j))
    {i j : α} (h : Relation.ReflTransGen r i j) :
    Relation.ReflTransGen s (e i) (e j) := by
  induction h with
  | refl => exact .refl
  | @tail a b hprev hstep ih => exact .tail ih ((hrel a b).mp hstep)

private theorem reflTransGen_unmapEquiv {α : Type*} {r s : α → α → Prop}
    (e : Equiv.Perm α) (hrel : ∀ i j, r i j ↔ s (e i) (e j))
    {i j : α} (h : Relation.ReflTransGen s i j) :
    Relation.ReflTransGen r (e.symm i) (e.symm j) := by
  induction h with
  | refl => exact .refl
  | @tail a b hprev hstep ih =>
      exact .tail ih ((hrel (e.symm a) (e.symm b)).mpr (by simpa using hstep))
private theorem graphConnected_relabel {k : ℕ} (E : FiniteGraph k)
    (e : Equiv.Perm (Fin (k + 1))) :
    graphConnected (relabelFiniteGraph E e) ↔ graphConnected E := by
  let r : Fin (k + 1) → Fin (k + 1) → Prop :=
    graphAdjacent (relabelFiniteGraph E e)
  let s : Fin (k + 1) → Fin (k + 1) → Prop :=
    fun i j => graphAdjacent E (e i) (e j)
  have hrs : ∀ i j, r i j ↔ s i j := graphAdjacent_relabel E e
  constructor
  · intro h i j
    have hpath := h (e.symm i) (e.symm j)
    have hpath' := reflTransGen_mapEquiv e (graphAdjacent_relabel E e) hpath
    simpa using hpath'
  · intro h i j
    have hpath := h (e i) (e j)
    have hpath' := reflTransGen_unmapEquiv e (graphAdjacent_relabel E e) hpath
    simpa using hpath'

private noncomputable def graphPairFactor {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop) (xs : Fin (k + 1) → P)
    (E : FiniteGraph k) (pair : Fin (k + 1) × Fin (k + 1)) : ℂ := by
  classical
  exact if h : pair.1 < pair.2 then
    if (⟨pair, h⟩ : FiniteGraphEdge k) ∈ E then
      if incompatible (xs pair.1) (xs pair.2) then -1 else 0
    else 1
  else 1
private noncomputable def graphEdgeFactor {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop) (xs : Fin (k + 1) → P)
    (edge : FiniteGraphEdge k) : ℂ := by
  classical
  exact if incompatible (xs edge.1.1) (xs edge.1.2) then -1 else 0
private def graphEdgePairs {k : ℕ} (E : FiniteGraph k) :
    Finset (Fin (k + 1) × Fin (k + 1)) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter fun pair =>
    ∃ h : pair.1 < pair.2, (⟨pair, h⟩ : FiniteGraphEdge k) ∈ E

private theorem graphWeight_eq_product_edges {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop) (xs : Fin (k + 1) → P) (E : FiniteGraph k) :
    graphWeight incompatible xs E =
      ∏ edge ∈ E, graphEdgeFactor incompatible xs edge := by
  classical
  calc
    graphWeight incompatible xs E =
        ∏ pair ∈ Finset.univ ×ˢ Finset.univ, graphPairFactor incompatible xs E pair := by
      unfold graphWeight graphPairFactor
      rw [← Finset.prod_product']
    _ = ∏ pair ∈ graphEdgePairs E, graphPairFactor incompatible xs E pair := by
      symm
      apply Finset.prod_subset
      · exact Finset.filter_subset _ _
      · intro pair hpair hnot
        rcases pair with ⟨i, j⟩
        by_cases hij : i < j
        · by_cases hedge : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ E
          · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ⟨hij, hedge⟩⟩)).elim
          · simp [graphPairFactor, hij, hedge]
        · simp [graphPairFactor, hij]
    _ = ∏ edge ∈ E, graphEdgeFactor incompatible xs edge := by
      symm
      apply Finset.prod_bij (fun edge hedge => edge.1) ?_ ?_ ?_ ?_
      · intro edge hedge
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
          ⟨edge.2, hedge⟩⟩
      · intro edge₁ h₁ edge₂ h₂ heq
        apply Subtype.ext
        exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      · intro pair hpair
        rcases Finset.mem_filter.mp hpair with ⟨_, ⟨hij, hedge⟩⟩
        exact ⟨⟨pair, hij⟩, hedge, rfl⟩
      · intro edge hedge
        simp [graphPairFactor, graphEdgeFactor, edge.2, hedge]
private noncomputable def finiteGraphEdgeRelabel {k : ℕ}
    (e : Equiv.Perm (Fin (k + 1))) (edge : FiniteGraphEdge k) : FiniteGraphEdge k := by
  rcases edge with ⟨⟨i, j⟩, hij⟩
  by_cases h : e i < e j
  · exact ⟨(e i, e j), h⟩
  · have hneq : e i ≠ e j := fun heq => hij.ne (e.injective heq)
    have hji : e j < e i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hneq)
    exact ⟨(e j, e i), hji⟩

private theorem finiteGraphEdgeRelabel_symm {k : ℕ}
    (e : Equiv.Perm (Fin (k + 1))) (edge : FiniteGraphEdge k) :
    finiteGraphEdgeRelabel e.symm (finiteGraphEdgeRelabel e edge) = edge := by
  rcases edge with ⟨⟨i, j⟩, hij⟩
  by_cases h : e i < e j
  · simp [finiteGraphEdgeRelabel, h, hij]
  · have hneq : e i ≠ e j := fun heq => hij.ne (e.injective heq)
    have hji : e j < e i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hneq)
    have hnot : ¬ j < i := not_lt_of_gt hij
    simp [finiteGraphEdgeRelabel, h, hji, hnot, hij]
private noncomputable def finiteGraphEdgeRelabelEquiv {k : ℕ}
    (e : Equiv.Perm (Fin (k + 1))) : FiniteGraphEdge k ≃ FiniteGraphEdge k where
  toFun := finiteGraphEdgeRelabel e
  invFun := finiteGraphEdgeRelabel e.symm
  left_inv := finiteGraphEdgeRelabel_symm e
  right_inv := fun edge => finiteGraphEdgeRelabel_symm e.symm edge

private theorem finiteGraphEdgeRelabel_mem {k : ℕ}
    (E : FiniteGraph k) (e : Equiv.Perm (Fin (k + 1)))
    (edge : FiniteGraphEdge k) :
    finiteGraphEdgeRelabel e edge ∈ E ↔
      graphAdjacent E (e edge.1.1) (e edge.1.2) := by
  rcases edge with ⟨⟨i, j⟩, hij⟩
  by_cases h : e i < e j
  · simp [finiteGraphEdgeRelabel, h, graphAdjacent]
  · have hneq : e i ≠ e j := fun heq => hij.ne (e.injective heq)
    have hji : e j < e i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hneq)
    simp [finiteGraphEdgeRelabel, h, hji, graphAdjacent]
private theorem relabelFiniteGraph_mem {k : ℕ}
    (E : FiniteGraph k) (e : Equiv.Perm (Fin (k + 1)))
    (edge : FiniteGraphEdge k) :
    edge ∈ relabelFiniteGraph E e ↔ finiteGraphEdgeRelabel e edge ∈ E := by
  rcases edge with ⟨⟨i, j⟩, hij⟩
  have hmem : (⟨(i, j), hij⟩ : FiniteGraphEdge k) ∈ relabelFiniteGraph E e ↔
      graphAdjacent (relabelFiniteGraph E e) i j := by
    simp [graphAdjacent, hij]
  rw [hmem, graphAdjacent_relabel]
  exact (finiteGraphEdgeRelabel_mem E e ⟨(i, j), hij⟩).symm

private theorem finiteGraphEdgeRelabel_of_lt {k : ℕ}
    (e : Equiv.Perm (Fin (k + 1))) (i j : Fin (k + 1))
    (hij : i < j) (h : e i < e j) :
    finiteGraphEdgeRelabel e ⟨(i, j), hij⟩ = ⟨(e i, e j), h⟩ := by
  simp [finiteGraphEdgeRelabel, h]
private theorem finiteGraphEdgeRelabel_of_gt {k : ℕ}
    (e : Equiv.Perm (Fin (k + 1))) (i j : Fin (k + 1))
    (hij : i < j) (h : e j < e i) :
    finiteGraphEdgeRelabel e ⟨(i, j), hij⟩ = ⟨(e j, e i), h⟩ := by
  have hnot : ¬ e i < e j := not_lt_of_gt h
  simp [finiteGraphEdgeRelabel, hnot, h]
private theorem graphEdgeFactor_relabel {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (xs : Fin (k + 1) → P) (e : Equiv.Perm (Fin (k + 1)))
    (edge : FiniteGraphEdge k) :
    graphEdgeFactor incompatible (fun i => xs (e i)) edge =
      graphEdgeFactor incompatible xs (finiteGraphEdgeRelabel e edge) := by
  rcases edge with ⟨⟨i, j⟩, hij⟩
  by_cases h : e i < e j
  · rw [finiteGraphEdgeRelabel_of_lt e i j hij h]
    rfl
  · have hneq : e i ≠ e j := fun heq => hij.ne (e.injective heq)
    have hji : e j < e i := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hneq)
    rw [finiteGraphEdgeRelabel_of_gt e i j hij hji]
    dsimp [graphEdgeFactor]
    by_cases hI : incompatible (xs (e i)) (xs (e j))
    · have hrev := hsymm (xs (e i)) (xs (e j)) hI
      simp [hI, hrev]
    · have hrev : ¬ incompatible (xs (e j)) (xs (e i)) := by
        intro hrev
        exact hI (hsymm (xs (e j)) (xs (e i)) hrev)
      simp [hI, hrev]

private theorem graphWeight_relabel {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (xs : Fin (k + 1) → P) (e : Equiv.Perm (Fin (k + 1)))
    (E : FiniteGraph k) :
    graphWeight incompatible (fun i => xs (e i)) E =
      graphWeight incompatible xs (relabelFiniteGraph E e.symm) := by
  classical
  rw [graphWeight_eq_product_edges, graphWeight_eq_product_edges]
  apply Finset.prod_equiv (finiteGraphEdgeRelabelEquiv e)
  · intro edge
    rw [relabelFiniteGraph_mem]
    change edge ∈ E ↔
      finiteGraphEdgeRelabel e.symm (finiteGraphEdgeRelabel e edge) ∈ E
    rw [finiteGraphEdgeRelabel_symm]
  · intro edge hedge
    exact graphEdgeFactor_relabel incompatible hsymm xs e edge
private theorem relabelFiniteGraph_inv {k : ℕ} (E : FiniteGraph k)
    (e : Equiv.Perm (Fin (k + 1))) :
    relabelFiniteGraph (relabelFiniteGraph E e) e.symm = E := by
  classical
  ext edge
  rw [relabelFiniteGraph_mem, relabelFiniteGraph_mem]
  change finiteGraphEdgeRelabel e (finiteGraphEdgeRelabel e.symm edge) ∈ E ↔
    edge ∈ E
  have hinv := finiteGraphEdgeRelabel_symm e.symm edge
  have hpair : finiteGraphEdgeRelabel e (finiteGraphEdgeRelabel e.symm edge) = edge := by
    simpa using hinv
  rw [hpair]

private noncomputable def finiteGraphRelabelEquiv {k : ℕ}
    (e : Equiv.Perm (Fin (k + 1))) : FiniteGraph k ≃ FiniteGraph k where
  toFun := fun E => relabelFiniteGraph E e
  invFun := fun E => relabelFiniteGraph E e.symm
  left_inv := fun E => relabelFiniteGraph_inv E e
  right_inv := fun E => relabelFiniteGraph_inv E e.symm
private theorem ursellCoefficient_perm {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (xs : Fin (k + 1) → P) (e : Equiv.Perm (Fin (k + 1))) :
    ursellCoefficient incompatible (fun i => xs (e i)) =
      ursellCoefficient incompatible xs := by
  classical
  unfold ursellCoefficient
  calc
    (∑ E : FiniteGraph k,
      if graphConnected E then graphWeight incompatible (fun i => xs (e i)) E else 0) =
      ∑ E : FiniteGraph k,
        if graphConnected (relabelFiniteGraph E e.symm) then
          graphWeight incompatible xs (relabelFiniteGraph E e.symm) else 0 := by
      apply Finset.sum_congr rfl
      intro E hE
      rw [← graphConnected_relabel E e.symm,
        graphWeight_relabel incompatible hsymm xs e E]
    _ = ∑ E : FiniteGraph k,
        if graphConnected E then graphWeight incompatible xs E else 0 := by
      exact Equiv.sum_comp (finiteGraphRelabelEquiv e.symm)
        (fun E => if graphConnected E then graphWeight incompatible xs E else 0)

private noncomputable def tuplePermuteEquiv {P : Type*} {k : ℕ}
    (e : Equiv.Perm (Fin (k + 1))) :
    (Fin (k + 1) → P) ≃ (Fin (k + 1) → P) where
  toFun xs i := xs (e i)
  invFun xs i := xs (e.symm i)
  left_inv xs := by
    funext i
    simp
  right_inv xs := by
    funext i
    simp
private noncomputable def tupleTailEquiv {k : ℕ} (i : Fin (k + 1)) :
    Fin k ≃ {j : Fin (k + 1) // j ≠ i} where
  toFun j := ⟨Equiv.swap 0 i j.succ, by
    intro h
    have h' : j.succ = Equiv.swap 0 i i := (Equiv.swap_apply_eq_iff).mp h
    simp at h'⟩
  invFun j :=
    (Equiv.swap 0 i j.1).pred (by
      intro hzero
      have hx : j.1 = i := by
        calc
          j.1 = Equiv.swap 0 i (Equiv.swap 0 i j.1) :=
            (Equiv.swap_apply_self 0 i j.1).symm
          _ = Equiv.swap 0 i 0 := by rw [hzero]
          _ = i := Equiv.swap_apply_left 0 i
      exact j.2 hx)
  left_inv j := by
    apply Fin.succ_inj.mp
    simp
  right_inv j := by
    apply Subtype.ext
    simp [Equiv.swap_apply_self]

private theorem clusterSummandAbs_eq_rootedSlot {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (w : P → ℂ) (i : Fin (k + 1)) (xs : Fin (k + 1) → P) :
    clusterSummandAbs incompatible w ⟨k, xs⟩ =
      (‖w (xs i)‖ / (k + 1 : ℝ)) *
        rootedSummand incompatible w (xs i)
          ⟨k, fun j => xs (Equiv.swap 0 i j)⟩ := by
  classical
  let e : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
  let ys : Fin (k + 1) → P := fun j => xs (e j)
  have hprod : (∏ j : Fin (k + 1), ‖w (xs j)‖) =
      ‖w (xs i)‖ * ∏ j : Fin k, ‖w (ys j.succ)‖ := by
    rw [← Finset.mul_prod_erase (Finset.univ) (fun j : Fin (k + 1) => ‖w (xs j)‖)
      (Finset.mem_univ i)]
    congr 1
    calc
      (∏ j ∈ Finset.univ.erase i, ‖w (xs j)‖) =
          ∏ j : {j : Fin (k + 1) // j ≠ i}, ‖w (xs j.1)‖ := by
        symm
        apply Finset.prod_bij (fun j _ => j.1)
        · intro j hj
          simp [Finset.mem_erase, j.2]
        · intro j hj j' hj' h
          exact Subtype.ext h
        · intro j hj
          rcases Finset.mem_erase.mp hj with ⟨hne, _⟩
          exact ⟨⟨j, hne⟩, Finset.mem_univ _, rfl⟩
        · intro j hj
          rfl
      _ = ∏ j : Fin k, ‖w (ys j.succ)‖ := by
        exact (Equiv.prod_comp (tupleTailEquiv i) (fun j => ‖w (xs j.1)‖)).symm
  have hphi := ursellCoefficient_perm incompatible hsymm xs e
  rw [clusterSummandAbs, rootedSummand]
  dsimp [e, ys]
  simp [Equiv.swap_apply_left]
  rw [hphi, hprod]
  simp [ys, e]
  have hfact : (Nat.factorial (k + 1) : ℝ) =
      (k + 1 : ℝ) * (Nat.factorial k : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  rw [hfact]
  field_simp
private theorem clusterSummandAbs_perm {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (w : P → ℂ) (xs : Fin (k + 1) → P)
    (e : Equiv.Perm (Fin (k + 1))) :
    clusterSummandAbs incompatible w ⟨k, fun i => xs (e i)⟩ =
      clusterSummandAbs incompatible w ⟨k, xs⟩ := by
  classical
  unfold clusterSummandAbs
  rw [ursellCoefficient_perm incompatible hsymm xs e,
    Equiv.prod_comp e (fun i => ‖w (xs i)‖)]
private theorem clusterSlotSum_eq_zeroSlot {P : Type*} [Fintype P] {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (w : P → ℂ) (anchored : P → Prop) [DecidablePred anchored]
    (i : Fin (k + 1)) :
    (∑ xs : Fin (k + 1) → P,
      if anchored (xs i) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0) =
    ∑ xs : Fin (k + 1) → P,
      if anchored (xs 0) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0 := by
  classical
  let e : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i
  let E : (Fin (k + 1) → P) ≃ (Fin (k + 1) → P) :=
    tuplePermuteEquiv (P := P) e
  let f : (Fin (k + 1) → P) → ℝ := fun xs =>
    if anchored (xs 0) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0
  calc
    (∑ xs : Fin (k + 1) → P,
      if anchored (xs i) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0) =
      ∑ xs : Fin (k + 1) → P, f (E xs) := by
        apply Finset.sum_congr rfl
        intro xs hxs
        simp [f, E, tuplePermuteEquiv, e, Equiv.swap_apply_left,
          clusterSummandAbs_perm incompatible hsymm w xs e]
    _ = ∑ xs : Fin (k + 1) → P, f xs :=
      Equiv.sum_comp E f

private noncomputable def clusterSlotSum {P : Type*} [Fintype P] {k : ℕ}
    (incompatible : P → P → Prop) (w : P → ℂ) (anchored : P → Prop)
    [DecidablePred anchored] (i : Fin (k + 1)) : ℝ :=
  ∑ xs : Fin (k + 1) → P,
    if anchored (xs i) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0
private theorem clusterSummandAbs_nonneg {P : Type*} {k : ℕ}
    (incompatible : P → P → Prop) (w : P → ℂ) (xs : Fin (k + 1) → P) :
    0 ≤ clusterSummandAbs incompatible w ⟨k, xs⟩ := by
  unfold clusterSummandAbs
  exact mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (norm_nonneg _)
      (Finset.prod_nonneg fun i hi => norm_nonneg _))

private theorem anchoredClusterSum_le_slotSums {P : Type*} [Fintype P] {k : ℕ}
    (incompatible : P → P → Prop) (w : P → ℂ) (anchored : P → Prop)
    [DecidablePred anchored] :
    (∑ xs : Fin (k + 1) → P,
      if ∃ i, anchored (xs i) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0) ≤
    ∑ i : Fin (k + 1), clusterSlotSum incompatible w anchored i := by
  classical
  calc
    (∑ xs : Fin (k + 1) → P,
      if ∃ i, anchored (xs i) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0) ≤
      ∑ xs : Fin (k + 1) → P,
        ∑ i : Fin (k + 1),
          if anchored (xs i) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0 := by
      apply Finset.sum_le_sum
      intro xs hxs
      by_cases h : ∃ i, anchored (xs i)
      · rcases h with ⟨i, hi⟩
        simp only [if_pos (show ∃ j : Fin (k + 1), anchored (xs j) from ⟨i, hi⟩)]
        have hsingle := Finset.single_le_sum
          (s := Finset.univ)
          (f := fun j : Fin (k + 1) =>
            if anchored (xs j) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0)
          (fun j hj => by
            split_ifs
            · exact clusterSummandAbs_nonneg incompatible w xs
            · exact le_rfl)
          (Finset.mem_univ i)
        simpa [hi] using hsingle
      · simp only [if_neg h]
        exact Finset.sum_nonneg fun j hj => by
          split_ifs
          · unfold clusterSummandAbs
            apply mul_nonneg
            · positivity
            · exact mul_nonneg (norm_nonneg _)
                (Finset.prod_nonneg fun j hj => norm_nonneg _)
          · exact le_rfl
    _ = ∑ i : Fin (k + 1), clusterSlotSum incompatible w anchored i := by
      rw [Finset.sum_comm]
      rfl
private noncomputable def rootedTailSum {P : Type*} [Fintype P] (k : ℕ)
    (incompatible : P → P → Prop) (w : P → ℂ) (γ : P) : ℝ := by
  classical
  exact ∑ ys : Fin k → P, rootedSummand incompatible w γ ⟨k, Fin.cons γ ys⟩

private theorem rootedTailSum_eq_fullTupleSum {P : Type*} [Fintype P] {k : ℕ}
    (incompatible : P → P → Prop) (w : P → ℂ) (γ : P) :
    rootedTailSum k incompatible w γ =
      ∑ xs : Fin (k + 1) → P, rootedSummand incompatible w γ ⟨k, xs⟩ := by
  classical
  let E : (P × (Fin k → P)) ≃ (Fin (k + 1) → P) :=
    Fin.consEquiv (fun _ : Fin (k + 1) => P)
  calc
    rootedTailSum k incompatible w γ =
        ∑ q : P × (Fin k → P), rootedSummand incompatible w γ ⟨k, E q⟩ := by
      unfold rootedTailSum
      rw [Fintype.sum_prod_type]
      simp [rootedSummand, Fin.cons_zero, E, Fin.consEquiv]
    _ = ∑ xs : Fin (k + 1) → P, rootedSummand incompatible w γ ⟨k, xs⟩ := by
      exact Equiv.sum_comp E
        (fun xs : Fin (k + 1) → P => rootedSummand incompatible w γ ⟨k, xs⟩)
private theorem rootedTailTotal_eq_rootedClusterTsum {P : Type*} [Fintype P]
    (incompatible : P → P → Prop) (w : P → ℂ) (γ : P)
    (hroot : Summable (rootedSummand incompatible w γ)) :
    (∑' k : ℕ, rootedTailSum k incompatible w γ) =
      ∑' p, rootedSummand incompatible w γ p := by
  calc
    (∑' k : ℕ, rootedTailSum k incompatible w γ) =
        ∑' k : ℕ, ∑' xs : Fin (k + 1) → P,
          rootedSummand incompatible w γ ⟨k, xs⟩ := by
      apply tsum_congr
      intro k
      rw [tsum_fintype, rootedTailSum_eq_fullTupleSum]
    _ = ∑' p, rootedSummand incompatible w γ p := hroot.tsum_sigma.symm

private theorem clusterSlotZero_eq_rootedTailSums {P : Type*} [Fintype P] {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (w : P → ℂ) (anchored : P → Prop) [DecidablePred anchored] :
    clusterSlotSum (k := k) incompatible w anchored 0 =
      ∑ γ : P, if anchored γ then
        (‖w γ‖ / (k + 1 : ℝ)) * rootedTailSum k incompatible w γ else 0 := by
  classical
  let E : (P × (Fin k → P)) ≃ (Fin (k + 1) → P) :=
    Fin.consEquiv (fun _ : Fin (k + 1) => P)
  calc
    clusterSlotSum (k := k) incompatible w anchored 0 =
        ∑ q : P × (Fin k → P),
          if anchored q.1 then
            clusterSummandAbs incompatible w ⟨k, E q⟩ else 0 := by
      unfold clusterSlotSum
      exact (Equiv.sum_comp E _).symm
    _ = ∑ γ : P, ∑ ys : Fin k → P,
          if anchored γ then
            clusterSummandAbs incompatible w ⟨k, Fin.cons γ ys⟩ else 0 := by
      rw [Fintype.sum_prod_type]
      rfl
    _ = ∑ γ : P, if anchored γ then
          (‖w γ‖ / (k + 1 : ℝ)) * rootedTailSum k incompatible w γ else 0 := by
      apply Finset.sum_congr rfl
      intro γ hγ
      by_cases ha : anchored γ
      · simp only [if_pos ha]
        change (∑ ys : Fin k → P,
            clusterSummandAbs incompatible w ⟨k, Fin.cons γ ys⟩) =
          (‖w γ‖ / (k + 1 : ℝ)) *
            (∑ ys : Fin k → P,
              rootedSummand incompatible w γ ⟨k, Fin.cons γ ys⟩)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ys hys
        rw [clusterSummandAbs_eq_rootedSlot incompatible hsymm w 0 (Fin.cons γ ys)]
        simp [rootedTailSum, Fin.cons_zero, Fin.cons_succ]
      · simp [ha]
private theorem anchoredClusterSum_le_rootedTailSums {P : Type*} [Fintype P] {k : ℕ}
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (w : P → ℂ) (anchored : P → Prop) [DecidablePred anchored] :
    (∑ xs : Fin (k + 1) → P,
      if ∃ i, anchored (xs i) then clusterSummandAbs incompatible w ⟨k, xs⟩ else 0) ≤
      ∑ γ : P, if anchored γ then
        ‖w γ‖ * rootedTailSum k incompatible w γ else 0 := by
  classical
  calc
    _ ≤ ∑ i : Fin (k + 1), clusterSlotSum incompatible w anchored i :=
      anchoredClusterSum_le_slotSums incompatible w anchored
    _ = ∑ i : Fin (k + 1), clusterSlotSum (k := k) incompatible w anchored 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact clusterSlotSum_eq_zeroSlot incompatible hsymm w anchored i
    _ = (k + 1 : ℝ) * clusterSlotSum (k := k) incompatible w anchored 0 := by
      simp
    _ = ∑ γ : P, if anchored γ then
          ‖w γ‖ * rootedTailSum k incompatible w γ else 0 := by
      rw [clusterSlotZero_eq_rootedTailSums (k := k) incompatible hsymm w anchored]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro γ hγ
      split_ifs with ha
      · have hk : (k + 1 : ℝ) ≠ 0 := by positivity
        field_simp
      · simp
private theorem anchoredClusterTsum_le_rootedTsum {P : Type*} [Fintype P]
    (incompatible : P → P → Prop)
    (hsymm : ∀ x y, incompatible x y → incompatible y x)
    (w : P → ℂ) (a : P → ℝ) (anchored : P → Prop) [DecidablePred anchored]
    (hclusters : Summable (clusterSummandAbs incompatible w))
    (hrooted : rootedClusterBound incompatible w a) :
    (∑' p : Σ k : ℕ, Fin (k + 1) → P,
      if ∃ i, anchored (p.2 i) then clusterSummandAbs incompatible w p else 0) ≤
    ∑ γ : P, if anchored γ then ‖w γ‖ * Real.exp (a γ) else 0 := by
  classical
  let f : (Σ k : ℕ, Fin (k + 1) → P) → ℝ := fun p =>
    if ∃ i, anchored (p.2 i) then clusterSummandAbs incompatible w p else 0
  have hfsummable : Summable f := by
    apply hclusters.of_nonneg_of_le
    · intro p
      dsimp [f]
      split_ifs
      · exact clusterSummandAbs_nonneg incompatible w p.2
      · exact le_rfl
    · intro p
      dsimp [f]
      split_ifs
      · exact le_rfl
      · exact clusterSummandAbs_nonneg incompatible w p.2
  have hksigma := hfsummable.sigma'
    (fun k => (hasSum_fintype
      (fun xs : Fin (k + 1) → P => f ⟨k, xs⟩)).summable)
  have hksummable : Summable (fun k : ℕ =>
      ∑ xs : Fin (k + 1) → P, f ⟨k, xs⟩) := by
    simpa only [tsum_fintype] using hksigma
  have htailSummable : ∀ γ : P,
      Summable (fun k : ℕ => rootedTailSum k incompatible w γ) := by
    intro γ
    have hsigma := (hrooted γ).1.sigma'
      (fun k => (hasSum_fintype
        (fun xs : Fin (k + 1) → P => rootedSummand incompatible w γ ⟨k, xs⟩)).summable)
    refine hsigma.congr ?_
    intro k
    rw [tsum_fintype, rootedTailSum_eq_fullTupleSum]
  have hgsummable : Summable (fun k : ℕ =>
      ∑ γ : P, if anchored γ then ‖w γ‖ * rootedTailSum k incompatible w γ else 0) := by
    apply summable_sum (s := Finset.univ)
    intro γ hγ
    by_cases ha : anchored γ
    · simpa [ha] using (htailSummable γ).mul_left ‖w γ‖
    · simp [ha]
  have hpoint (k : ℕ) :
      (∑ xs : Fin (k + 1) → P, f ⟨k, xs⟩) ≤
        ∑ γ : P, if anchored γ then ‖w γ‖ * rootedTailSum k incompatible w γ else 0 := by
    simpa [f] using anchoredClusterSum_le_rootedTailSums
      (k := k) incompatible hsymm w anchored
  calc
    (∑' p : Σ k : ℕ, Fin (k + 1) → P, f p) =
        ∑' k : ℕ, ∑ xs : Fin (k + 1) → P, f ⟨k, xs⟩ := by
      rw [hfsummable.tsum_sigma]
      apply tsum_congr
      intro k
      rw [tsum_fintype]
    _ ≤ ∑' k : ℕ,
        ∑ γ : P, if anchored γ then ‖w γ‖ * rootedTailSum k incompatible w γ else 0 :=
      hksummable.tsum_le_tsum hpoint hgsummable
    _ = ∑ γ : P, if anchored γ then
          ‖w γ‖ * (∑' k : ℕ, rootedTailSum k incompatible w γ) else 0 := by
      rw [Summable.tsum_finsetSum (fun γ hγ => by
        by_cases ha : anchored γ
        · simpa [ha] using (htailSummable γ).mul_left ‖w γ‖
        · simp [ha])]
      apply Finset.sum_congr rfl
      intro γ hγ
      by_cases ha : anchored γ
      · simp only [if_pos ha]
        rw [tsum_mul_left]
      · simp [ha]
    _ ≤ ∑ γ : P, if anchored γ then ‖w γ‖ * Real.exp (a γ) else 0 := by
      apply Finset.sum_le_sum
      intro γ hγ
      by_cases ha : anchored γ
      · simp only [if_pos ha]
        rw [rootedTailTotal_eq_rootedClusterTsum incompatible w γ (hrooted γ).1]
        exact mul_le_mul_of_nonneg_left (hrooted γ).2 (norm_nonneg _)
      · simp [ha]

/-- The Ursell coefficient of a tuple only sees the incompatibility relation between its
entries; in particular it is unchanged by passing to a subtype of polymers. -/
theorem ursellCoefficient_comp {P Q : Type*} (inc : Q → Q → Prop) (f : P → Q) {k : ℕ}
    (xs : Fin (k + 1) → P) :
    ursellCoefficient (fun a b => inc (f a) (f b)) xs = ursellCoefficient inc (f ∘ xs) :=
  rfl

/-- **Anchored cluster sums by finite exhaustion** (§6.6.1 [`sec:ising-bubbles`]).

Let `inc` be a reflexive symmetric incompatibility on an arbitrary type of polymers with positive
integer sizes, and let the polymer weight be `exp (-(κ + 1) * size)`. Suppose that every finite
family of polymers incompatible with `γ` has `exp (-κ * size)`-weight at most `size γ` (the
Kotecký–Preiss hypothesis the proof of Proposition 6.23 [`prop:ising-one-sheet-contours`] with `a(γ) = |γ|`), and that every finite
family of anchored polymers has `exp (-κ * size)`-weight at most `B`. Then every finite set of
ordered clusters each of which has an anchored entry has total absolute cluster weight at most
`B`.

The input is applied to the finite polymer type of entries of the given clusters only, where
its global summability premise holds trivially; no summability over the whole polymer type is
assumed. -/
theorem anchoredClusterFinsetSum_le_of_finiteBudgets
    (hP : RootedPolymerConvergenceInput)
    {C : Type} (inc : C → C → Prop)
    (hrefl : ∀ γ, inc γ γ) (hsymm : ∀ γ δ, inc γ δ → inc δ γ)
    (size : C → ℕ) (κ : ℝ) (anchored : C → Prop) (B : ℝ)
    (hKP : ∀ (γ : C) (t : Finset C), (∀ δ ∈ t, inc γ δ) →
      (∑ δ ∈ t, Real.exp (-κ * (size δ : ℝ))) ≤ (size γ : ℝ))
    (hanchor : ∀ t : Finset C, (∀ δ ∈ t, anchored δ) →
      (∑ δ ∈ t, Real.exp (-κ * (size δ : ℝ))) ≤ B)
    (hsize : ∀ γ, 1 ≤ size γ)
    (F : Finset (Σ k : ℕ, Fin (k + 1) → C)) (hF : ∀ X ∈ F, ∃ i, anchored (X.2 i)) :
    (∑ X ∈ F, clusterSummandAbs inc
      (fun γ => ((Real.exp (-(κ + 1) * (size γ : ℝ)) : ℝ) : ℂ)) X) ≤ B := by
  classical
  let w : C → ℂ := fun γ => ((Real.exp (-(κ + 1) * (size γ : ℝ)) : ℝ) : ℂ)
  have hnorm (γ : C) : ‖w γ‖ * Real.exp (size γ : ℝ) = Real.exp (-κ * (size γ : ℝ)) := by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← Real.exp_add]
    congr 1
    ring
  let s : Finset C := F.biUnion fun X => Finset.univ.image X.2
  let P := {γ : C // γ ∈ s}
  let incP : P → P → Prop := fun γ δ => inc γ.1 δ.1
  let wP : P → ℂ := fun γ => w γ.1
  let aP : P → ℝ := fun γ => (size γ.1 : ℝ)
  let anchoredP : P → Prop := fun γ => anchored γ.1
  have hfiltered (pred : P → Prop) :
      (∑ γ : P, if pred γ then ‖wP γ‖ * Real.exp (aP γ) else 0) =
        ∑ δ ∈ (Finset.univ.filter pred).map (Function.Embedding.subtype _),
          Real.exp (-κ * (size δ : ℝ)) := by
    rw [Finset.sum_map, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ _
    exact hnorm γ.1
  have hKPP : rootedKPCondition incP wP aP := by
    unfold rootedKPCondition
    intro γ₀
    rw [tsum_fintype]
    have hsymm' : (∑ γ : P, if incP γ γ₀ then ‖wP γ‖ * Real.exp (aP γ) else 0) =
        ∑ γ : P, if incP γ₀ γ then ‖wP γ‖ * Real.exp (aP γ) else 0 := by
      apply Finset.sum_congr rfl
      intro γ _
      have hiff : incP γ γ₀ ↔ incP γ₀ γ := ⟨hsymm _ _, hsymm _ _⟩
      by_cases h : incP γ γ₀
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    rw [hsymm', hfiltered (fun γ => incP γ₀ γ)]
    apply hKP γ₀.1
    intro δ hδ
    rcases Finset.mem_map.mp hδ with ⟨γ, hγ, rfl⟩
    exact (Finset.mem_filter.mp hγ).2
  obtain ⟨hsum, -, -, hrooted⟩ := hP P incP wP aP (fun γ => hrefl γ.1)
    (fun γ δ h => hsymm _ _ h)
    (fun γ => by
      have := hsize γ.1
      dsimp [aP]
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this)
    (Summable.of_finite) hKPP
  have hmain := anchoredClusterTsum_le_rootedTsum incP (fun x y h => hsymm _ _ h) wP aP
    anchoredP hsum hrooted
  have hright : (∑ γ : P, if anchoredP γ then ‖wP γ‖ * Real.exp (aP γ) else 0) ≤ B := by
    rw [hfiltered anchoredP]
    apply hanchor
    intro δ hδ
    rcases Finset.mem_map.mp hδ with ⟨γ, hγ, rfl⟩
    exact (Finset.mem_filter.mp hγ).2
  let g : (Σ k : ℕ, Fin (k + 1) → P) → ℝ := fun p =>
    if ∃ i, anchoredP (p.2 i) then clusterSummandAbs incP wP p else 0
  have hg_nonneg : ∀ p, 0 ≤ g p := by
    intro p
    dsimp [g]
    split_ifs
    · exact clusterSummandAbs_nonneg incP wP p.2
    · exact le_rfl
  have hg_summable : Summable g := by
    apply hsum.of_nonneg_of_le hg_nonneg
    intro p
    dsimp [g]
    split_ifs
    · exact le_rfl
    · exact clusterSummandAbs_nonneg incP wP p.2
  let liftF : {X // X ∈ F} → (Σ k : ℕ, Fin (k + 1) → P) := fun X =>
    ⟨X.1.1, fun i => ⟨X.1.2 i, Finset.mem_biUnion.mpr
      ⟨X.1, X.2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩⟩⟩
  let unlift : (Σ k : ℕ, Fin (k + 1) → P) → (Σ k : ℕ, Fin (k + 1) → C) := fun p =>
    ⟨p.1, fun i => (p.2 i).1⟩
  have hunlift : ∀ X, unlift (liftF X) = X.1 := fun X => rfl
  have hliftInj : Function.Injective liftF := by
    intro X Y h
    apply Subtype.ext
    rw [← hunlift X, ← hunlift Y, h]
  have hvalue : ∀ X : {X // X ∈ F},
      clusterSummandAbs inc w X.1 = g (liftF X) := by
    intro X
    have hanch : ∃ i, anchoredP ((liftF X).2 i) := hF X.1 X.2
    simp only [g, if_pos hanch]
    rfl
  calc
    (∑ X ∈ F, clusterSummandAbs inc w X) = ∑ X ∈ F.attach, clusterSummandAbs inc w X.1 :=
      (Finset.sum_attach F _).symm
    _ = ∑ X ∈ F.attach, g (liftF X) := Finset.sum_congr rfl fun X _ => hvalue X
    _ = ∑ p ∈ F.attach.image liftF, g p :=
      (Finset.sum_image fun X _ Y _ h => hliftInj h).symm
    _ ≤ ∑' p, g p := hg_summable.sum_le_tsum _ (fun p _ => hg_nonneg p)
    _ ≤ B := hmain.trans hright

/-- The contact term `|b_X| e^{-3tm_X/4}` of an ordered cluster with `b_X = -φᵀ(X)/k!` and
`m_X = Σ_i |γ_i|` is at most its absolute cluster weight for the polymer weight
`e^{-3t|γ|/4}` (the proof of Proposition 6.24 [`prop:ising-admissible-perturbation`]). -/
theorem orderedClusterContactTerm_le_clusterSummandAbs {C : Type} (inc : C → C → Prop)
    (size : C → ℕ) (κ t : ℝ) (hκt : κ + 1 = 3 * t / 4) (X : Σ k : ℕ, Fin (k + 1) → C) :
    |-((ursellCoefficient inc X.2).re / (Nat.factorial (X.1 + 1) : ℝ))| *
        Real.exp (-(3 * t * ((∑ i, size (X.2 i) : ℕ) : ℝ) / 4)) ≤
      clusterSummandAbs inc (fun γ => ((Real.exp (-(κ + 1) * (size γ : ℝ)) : ℝ) : ℂ)) X := by
  have hprod : (∏ i : Fin (X.1 + 1),
      ‖((Real.exp (-(κ + 1) * (size (X.2 i) : ℝ)) : ℝ) : ℂ)‖) =
        Real.exp (-(3 * t * ((∑ i, size (X.2 i) : ℕ) : ℝ) / 4)) := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← Real.exp_sum, ← Finset.mul_sum]
    congr 1
    push_cast
    rw [hκt]
    ring
  unfold clusterSummandAbs
  rw [hprod]
  have hfact : (0 : ℝ) < (Nat.factorial (X.1 + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  rw [abs_neg, abs_div, abs_of_pos hfact]
  have hre : |(ursellCoefficient inc X.2).re| ≤ ‖ursellCoefficient inc X.2‖ :=
    Complex.abs_re_le_norm _
  calc
    |(ursellCoefficient inc X.2).re| / (Nat.factorial (X.1 + 1) : ℝ) *
        Real.exp (-(3 * t * ((∑ i, size (X.2 i) : ℕ) : ℝ) / 4)) ≤
      ‖ursellCoefficient inc X.2‖ / (Nat.factorial (X.1 + 1) : ℝ) *
        Real.exp (-(3 * t * ((∑ i, size (X.2 i) : ℕ) : ℝ) / 4)) := by
      gcongr
    _ = 1 / (Nat.factorial (X.1 + 1) : ℝ) *
        (‖ursellCoefficient inc X.2‖ *
          Real.exp (-(3 * t * ((∑ i, size (X.2 i) : ℕ) : ℝ) / 4))) := by
      ring

/-- **Anchored label loads by finite exhaustion.** A countable label family that injects into
ordered clusters, whose nonzero load terms are anchored clusters and are bounded by their
absolute cluster weights, has total (extended-real) load at most the anchored budget `B`. The
`ENNReal` sum is the supremum of its finite partial sums, each controlled by
`anchoredClusterFinsetSum_le_of_finiteBudgets` (§6.6.1 [`sec:ising-bubbles`]). -/
theorem anchoredLabelLoad_le_of_finiteBudgets
    (hP : RootedPolymerConvergenceInput)
    {Λ C : Type} (inc : C → C → Prop)
    (hrefl : ∀ γ, inc γ γ) (hsymm : ∀ γ δ, inc γ δ → inc δ γ)
    (size : C → ℕ) (κ : ℝ) (anchored : C → Prop) (B : ℝ)
    (hKP : ∀ (γ : C) (t : Finset C), (∀ δ ∈ t, inc γ δ) →
      (∑ δ ∈ t, Real.exp (-κ * (size δ : ℝ))) ≤ (size γ : ℝ))
    (hanchor : ∀ t : Finset C, (∀ δ ∈ t, anchored δ) →
      (∑ δ ∈ t, Real.exp (-κ * (size δ : ℝ))) ≤ B)
    (hsize : ∀ γ, 1 ≤ size γ)
    (toCluster : Λ → Σ k : ℕ, Fin (k + 1) → C) (hinj : Function.Injective toCluster)
    (f : Λ → ENNReal)
    (hsupp : ∀ x, f x ≠ 0 → ∃ i, anchored ((toCluster x).2 i))
    (hle : ∀ x, f x ≤ ENNReal.ofReal (clusterSummandAbs inc
      (fun γ => ((Real.exp (-(κ + 1) * (size γ : ℝ)) : ℝ) : ℂ)) (toCluster x))) :
    ∑' x, f x ≤ ENNReal.ofReal B := by
  classical
  let w : C → ℂ := fun γ => ((Real.exp (-(κ + 1) * (size γ : ℝ)) : ℝ) : ℂ)
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  let s' := s.filter fun x => f x ≠ 0
  have hnonneg : ∀ X : Σ k : ℕ, Fin (k + 1) → C, 0 ≤ clusterSummandAbs inc w X :=
    fun X => clusterSummandAbs_nonneg inc w X.2
  calc
    (∑ x ∈ s, f x) = ∑ x ∈ s', f x := (Finset.sum_filter_ne_zero s).symm
    _ ≤ ∑ x ∈ s', ENNReal.ofReal (clusterSummandAbs inc w (toCluster x)) :=
      Finset.sum_le_sum fun x _ => hle x
    _ = ENNReal.ofReal (∑ x ∈ s', clusterSummandAbs inc w (toCluster x)) :=
      (ENNReal.ofReal_sum_of_nonneg fun x _ => hnonneg _).symm
    _ = ENNReal.ofReal (∑ X ∈ s'.image toCluster, clusterSummandAbs inc w X) := by
      rw [Finset.sum_image fun x _ y _ h => hinj h]
    _ ≤ ENNReal.ofReal B := by
      apply ENNReal.ofReal_le_ofReal
      apply anchoredClusterFinsetSum_le_of_finiteBudgets hP inc hrefl hsymm size κ anchored B
        hKP hanchor hsize
      intro X hX
      rcases Finset.mem_image.mp hX with ⟨x, hx, rfl⟩
      exact hsupp x (Finset.mem_filter.mp hx).2

end

end TiltedIsing.Impl.Ising

end
