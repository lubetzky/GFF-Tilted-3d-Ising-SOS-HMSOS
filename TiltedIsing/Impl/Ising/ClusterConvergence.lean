-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterCriterion
public import TiltedIsing.Impl.Ising.GasRepresentationProof
public import TiltedIsing.External.RootedPolymerConvergence

import Mathlib.Tactic

/-!
# Conditional cluster expansion for the finite tilted-cylinder contour gas

The generic rooted cluster-expansion theorem is used only through the frozen input
`RootedPolymerConvergenceInput`. The contour count, KP criterion, and quarter-exponent reserve
remain internal (§6.6.1 [`sec:ising-bubbles`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.RGExternalDraft
open TiltedIsing.Impl.Tetris

noncomputable section

/-- Translation of two adjacent bond plaquettes preserves their elementary-square relation. -/
private theorem plaquetteAdj_translate (v : Cube) {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj (translateBond v b) (translateBond v b') := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  have hinj : Function.Injective (translateBond v) := by
    intro x y hxy
    rcases x with ⟨x, i⟩
    rcases y with ⟨y, j⟩
    change (x + v, i) = (y + v, j) at hxy
    have hx : x + v = y + v := congrArg Prod.fst hxy
    have hi : i = j := congrArg Prod.snd hxy
    exact Prod.ext (add_right_cancel hx) hi
  refine ⟨fun heq => hne (hinj heq), c + v, i, j, hij, ?_, ?_⟩
  · rcases hb with h | h | h | h <;> subst b <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]
  · rcases hb' with h | h | h | h <;> subst b' <;>
      simp [translateBond, add_assoc, add_comm, add_left_comm]
private theorem plaquetteAdj_symm {b b' : Bond}
    (h : TiltedIsing.PlaquetteAdj b b') :
    TiltedIsing.PlaquetteAdj b' b := by
  rcases h with ⟨hne, c, i, j, hij, hb, hb'⟩
  exact ⟨hne.symm, c, i, j, hij, hb', hb⟩

/-- The lifted same-plaquette relation is symmetric. -/
private theorem sameCylinderPlaquette_symm {n Θ₁ Θ₂ : ℕ+} {b b' : Bond}
    (h : SameCylinderPlaquette n Θ₁ Θ₂ b b') :
    SameCylinderPlaquette n Θ₁ Θ₂ b' b := by
  rcases h with ⟨v, hv, heq⟩
  refine ⟨-v, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hv, ?_⟩
  rcases b' with ⟨c', i'⟩
  change b = (c' + v, i') at heq
  change (c', i') = (b.1 + -v, b.2)
  rw [heq]
  apply Prod.ext
  · simp [add_assoc]
  · rfl
/-- Sharing a dual edge in the quotient cylinder is symmetric. -/
private theorem cylinderPlaquetteAdj_symm {n Θ₁ Θ₂ : ℕ+} {b b' : Bond}
    (h : CylinderPlaquetteAdj n Θ₁ Θ₂ b b') :
    CylinderPlaquetteAdj n Θ₁ Θ₂ b' b := by
  rcases h with ⟨v, hv, hadj⟩
  refine ⟨-v, TiltedIsing.Impl.Erasure.inPeriodLattice_neg n Θ₁ Θ₂ hv, ?_⟩
  have htranslated := plaquetteAdj_translate (-v) hadj
  have hshift : translateBond (-v) (translateBond v b') = b' := by
    rcases b' with ⟨c', i'⟩
    apply Prod.ext
    · simp [translateBond, add_assoc]
    · rfl
  rw [hshift] at htranslated
  exact plaquetteAdj_symm htranslated

/-- The source contour-incompatibility relation is reflexive and symmetric, as required by the
generic rooted input. -/
private theorem contoursIncompatible_refl (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : contoursIncompatible γ γ := by
  rcases γ.2 with ⟨τ, hτ, hdis, ⟨b, hb⟩, hconn⟩
  refine ⟨b, hb, b, hb, Or.inl ?_⟩
  refine ⟨(0, 0, 0), ⟨0, 0, by simp⟩, ?_⟩
  rcases b with ⟨c, i⟩
  simp [translateBond]
private theorem contoursIncompatible_symm (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    {γ δ : IsingContour n Θ₁ Θ₂ M} (h : contoursIncompatible γ δ) :
    contoursIncompatible δ γ := by
  rcases h with ⟨b, hb, b', hb', hrel⟩
  refine ⟨b', hb', b, hb, ?_⟩
  rcases hrel with hrel | hrel
  · exact Or.inl (sameCylinderPlaquette_symm hrel)
  · exact Or.inr (cylinderPlaquetteAdj_symm hrel)
/-- Every contour has strictly positive area, since its plaquette support is nonempty. -/
private theorem contourArea_pos' (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : 0 < contourArea n Θ₁ Θ₂ M γ := by
  rw [← contourPlaquetteSupport_card]
  exact Finset.card_pos.mpr (contourPlaquetteSupport_connected n Θ₁ Θ₂ M γ).1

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

private noncomputable def contoursContainingPlaquette (n Θ₁ Θ₂ : ℕ+)
    (M : ℕ) (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    Finset (IsingContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  exact Finset.univ.filter fun γ => q ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ
@[expose] noncomputable def plaquetteClosedNeighbors {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    Finset (CylinderPlaquetteQuotient n Θ₁ Θ₂) := by
  classical
  exact ((cylinderPlaquetteNeighborSet_finite_card_le q).1.toFinset) ∪ {q}

private theorem mem_plaquetteClosedNeighbors {n Θ₁ Θ₂ : ℕ+}
    (q q' : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    q' ∈ plaquetteClosedNeighbors q ↔
      q' = q ∨ (cylinderPlaquetteGraph n Θ₁ Θ₂).Adj q q' := by
  classical
  simp [plaquetteClosedNeighbors, SimpleGraph.mem_neighborSet]
private theorem plaquetteClosedNeighbors_card_le {n Θ₁ Θ₂ : ℕ+}
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
    (plaquetteClosedNeighbors q).card ≤ 19 := by
  classical
  have hneighbor := cylinderPlaquetteNeighborSet_finite_card_le q
  have hcard : (hneighbor.1.toFinset).card ≤ 18 := by
    rw [← Set.ncard_eq_toFinset_card _ hneighbor.1]
    exact hneighbor.2
  calc
    (plaquetteClosedNeighbors q).card ≤
        hneighbor.1.toFinset.card + ({q} : Finset _).card :=
      Finset.card_union_le _ _
    _ ≤ 18 + 1 := Nat.add_le_add hcard (by simp)
    _ = 19 := by norm_num

/-- A contour touches a quotient plaquette when its support contains it or a neighboring
plaquette sharing an edge. -/
def contourTouchesPlaquette {n Θ₁ Θ₂ : ℕ+} (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂)
    (γ : IsingContour n Θ₁ Θ₂ M) : Prop :=
  ∃ q' ∈ contourPlaquetteSupport n Θ₁ Θ₂ M γ,
    q' ∈ plaquetteClosedNeighbors q
private theorem contourRootWeight_sum_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (α : ℝ)
    (hα : 0 ≤ α) (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q,
      Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) ≤
      648 * Real.exp (-α) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  let s := contoursContainingPlaquette n Θ₁ Θ₂ M q
  let t := s.image (contourArea n Θ₁ Θ₂ M)
  let B := t.sup id
  have hmaps : ∀ γ ∈ s, contourArea n Θ₁ Θ₂ M γ ∈ t := by
    intro γ hγ
    exact Finset.mem_image.mpr ⟨γ, hγ, rfl⟩
  have hsplit :
      (∑ γ ∈ s, Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) =
        ∑ m ∈ t, ∑ γ ∈ s with contourArea n Θ₁ Θ₂ M γ = m,
          Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) := by
    exact (Finset.sum_fiberwise_of_maps_to hmaps
      (fun γ => Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)))).symm
  have htSub : t ⊆ Finset.Icc 1 B := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨γ, hγ, rfl⟩
    simp only [Finset.mem_Icc]
    exact ⟨contourArea_pos' n Θ₁ Θ₂ M γ, Finset.le_sup (f := id) (hmaps γ hγ)⟩
  have hfiber_bound (m : ℕ) :
      (s.filter fun γ => contourArea n Θ₁ Θ₂ M γ = m).card ≤ 324 ^ m := by
    have hset : s.filter (fun γ => contourArea n Θ₁ Θ₂ M γ = m) =
        contoursTouchingPlaquetteAtArea n Θ₁ Θ₂ M q m := by
      ext γ
      simp [s, contoursContainingPlaquette, contoursTouchingPlaquetteAtArea]
    rw [hset]
    exact isingContours_touchingPlaquette_count n Θ₁ Θ₂ M q m
  have hfiber (m : ℕ) :
      (∑ γ ∈ s with contourArea n Θ₁ Θ₂ M γ = m,
        Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) =
      ((s.filter fun γ => contourArea n Θ₁ Θ₂ M γ = m).card : ℝ) *
        Real.exp (-α * (m : ℝ)) := by
    calc
      _ = ∑ γ ∈ s.filter (fun γ => contourArea n Θ₁ Θ₂ M γ = m),
          Real.exp (-α * (m : ℝ)) := by
            apply Finset.sum_congr rfl
            intro γ hγ
            rw [Finset.mem_filter] at hγ
            rw [hγ.2]
      _ = _ := by simp
  have hweighted :
      (∑ γ ∈ s, Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ))) ≤
        ∑ m ∈ t, (324 : ℝ) ^ m * Real.exp (-α * (m : ℝ)) := by
    rw [hsplit]
    apply Finset.sum_le_sum
    intro m hm
    rw [hfiber m]
    have hcard : ((s.filter fun γ => contourArea n Θ₁ Θ₂ M γ = m).card : ℝ) ≤
        (324 : ℝ) ^ m := by exact_mod_cast hfiber_bound m
    exact mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
  have hfactor (m : ℕ) (hm : 1 ≤ m) :
      (324 : ℝ) ^ m * Real.exp (-α * (m : ℝ)) =
        (324 * Real.exp (-α)) *
          ((324 * Real.exp (-α)) ^ (m - 1)) := by
    have hexp : Real.exp (-α * (m : ℝ)) = Real.exp (-α) ^ m := by
      rw [show -α * (m : ℝ) = (m : ℝ) * -α by ring]
      exact Real.exp_nat_mul (-α) m
    let j := m - 1
    have hj : j + 1 = m := Nat.sub_add_cancel hm
    calc
      _ = (324 : ℝ) ^ m * Real.exp (-α) ^ m := by rw [hexp]
      _ = ((324 : ℝ) * Real.exp (-α)) ^ m := by rw [mul_pow]
      _ = ((324 : ℝ) * Real.exp (-α)) ^ j *
          ((324 : ℝ) * Real.exp (-α)) := by rw [← hj, pow_succ]
      _ = _ := by ring
  have hgeom :
      (∑ m ∈ Finset.Icc 1 B,
        ((324 : ℝ) * Real.exp (-α)) ^ (m - 1)) ≤ 2 := by
    let r : ℝ := 324 * Real.exp (-α)
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r < 1 := lt_of_le_of_lt hr (by norm_num)
    have hshift :
        (∑ m ∈ Finset.Icc 1 B, r ^ (m - 1)) = ∑ k ∈ Finset.range B, r ^ k := by
      have himage : (Finset.Icc 1 B).image (fun m => m - 1) = Finset.range B := by
        ext k
        simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range]
        constructor
        · rintro ⟨m, ⟨hm₁, hmB⟩, rfl⟩
          omega
        · intro hk
          refine ⟨k + 1, ⟨by omega, by omega⟩, by omega⟩
      rw [← himage, Finset.sum_image (by
        intro m hm m' hm' heq
        change m - 1 = m' - 1 at heq
        have hm₁ := (Finset.mem_Icc.mp hm).1
        have hm'₁ := (Finset.mem_Icc.mp hm').1
        have h₁ : m - 1 + 1 = m := Nat.sub_add_cancel hm₁
        have h₂ : m' - 1 + 1 = m' := Nat.sub_add_cancel hm'₁
        calc
          m = m - 1 + 1 := h₁.symm
          _ = m' - 1 + 1 := congrArg (fun k => k + 1) heq
          _ = m' := h₂)]
    calc
      _ = ∑ k ∈ Finset.range B, r ^ k := hshift
      _ ≤ (1 : ℝ) / (1 - r) := by
        rw [Finset.range_eq_Ico]
        simpa using (geom_sum_Ico_le_of_lt_one hr0 hr1 (m := 0) (n := B))
      _ ≤ 2 := by
        apply (div_le_iff₀ (by linarith)).2
        dsimp [r]
        nlinarith [hr]
  calc
    _ ≤ ∑ m ∈ t, (324 : ℝ) ^ m * Real.exp (-α * (m : ℝ)) := hweighted
    _ = ∑ m ∈ t,
        (324 * Real.exp (-α)) * ((324 * Real.exp (-α)) ^ (m - 1)) := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hfactor m (Finset.mem_Icc.mp (htSub hm)).1]
    _ ≤ ∑ m ∈ Finset.Icc 1 B,
        (324 * Real.exp (-α)) * ((324 * Real.exp (-α)) ^ (m - 1)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg htSub
      intro m hm hnot
      positivity
    _ = (324 * Real.exp (-α)) *
        ∑ m ∈ Finset.Icc 1 B, ((324 * Real.exp (-α)) ^ (m - 1)) := by
      rw [Finset.mul_sum]
    _ ≤ (324 * Real.exp (-α)) * 2 :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 648 * Real.exp (-α) := by ring

private theorem anchoredRootWeight_sum_le (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (q : CylinderPlaquetteQuotient n Θ₁ Θ₂) (α : ℝ)
    [Fintype (IsingContour n Θ₁ Θ₂ M)]
    [DecidablePred (contourTouchesPlaquette M q)]
    (hα : 0 ≤ α) (hr : 324 * Real.exp (-α) ≤ 1 / 2) :
    (∑ γ : IsingContour n Θ₁ Θ₂ M,
      if contourTouchesPlaquette M q γ then
        Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0) ≤
      12312 * Real.exp (-α) := by
  classical
  have hpoint (γ : IsingContour n Θ₁ Θ₂ M) :
      (if contourTouchesPlaquette M q γ then
        Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0) ≤
      ∑ q' ∈ plaquetteClosedNeighbors q,
        if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
          Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := by
    by_cases htouch : contourTouchesPlaquette M q γ
    · rcases htouch with ⟨q', hq', hnear⟩
      have htouch' : contourTouchesPlaquette M q γ := ⟨q', hq', hnear⟩
      have hmem : γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' := by
        simp [contoursContainingPlaquette, hq']
      have hnonneg : ∀ q'' ∈ plaquetteClosedNeighbors q,
          0 ≤ if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q'' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := by
        intro q'' hq''
        split_ifs <;> positivity
      simpa only [if_pos htouch', if_pos hmem] using
        (Finset.single_le_sum hnonneg hnear :
          (if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0) ≤ _)
    · have hnonneg : ∀ q'' ∈ plaquetteClosedNeighbors q,
          0 ≤ if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q'' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := by
        intro q'' hq''
        split_ifs <;> positivity
      simp only [if_neg htouch]
      exact Finset.sum_nonneg fun q' hq' => hnonneg q' hq'
  have hdouble :
      (∑ γ : IsingContour n Θ₁ Θ₂ M,
        if contourTouchesPlaquette M q γ then
          Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0) ≤
      ∑ γ : IsingContour n Θ₁ Θ₂ M,
        ∑ q' ∈ plaquetteClosedNeighbors q,
          if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 :=
    Finset.sum_le_sum fun γ hγ => hpoint γ
  have hswap :
      (∑ γ : IsingContour n Θ₁ Θ₂ M,
        ∑ q' ∈ plaquetteClosedNeighbors q,
          if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0) =
      ∑ q' ∈ plaquetteClosedNeighbors q,
        ∑ γ : IsingContour n Θ₁ Θ₂ M,
          if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := by
    rw [Finset.sum_comm]
  have hfilter (q' : CylinderPlaquetteQuotient n Θ₁ Θ₂) :
      (∑ γ : IsingContour n Θ₁ Θ₂ M,
        if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
          Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0) ≤
      ∑ γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q',
        Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) := by
    rw [← Finset.sum_filter]
    have hset : (Finset.univ.filter
        (fun γ : IsingContour n Θ₁ Θ₂ M =>
          γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q')) =
        contoursContainingPlaquette n Θ₁ Θ₂ M q' := by
      ext γ
      simp
    rw [hset]
  calc
    _ ≤ ∑ γ : IsingContour n Θ₁ Θ₂ M,
        ∑ q' ∈ plaquetteClosedNeighbors q,
          if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := hdouble
    _ = ∑ q' ∈ plaquetteClosedNeighbors q,
        ∑ γ : IsingContour n Θ₁ Θ₂ M,
          if γ ∈ contoursContainingPlaquette n Θ₁ Θ₂ M q' then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := hswap
    _ ≤ ∑ q' ∈ plaquetteClosedNeighbors q, 648 * Real.exp (-α) := by
      apply Finset.sum_le_sum
      intro q' hq'
      exact (hfilter q').trans (contourRootWeight_sum_le n Θ₁ Θ₂ M q' α hα hr)
    _ ≤ 12312 * Real.exp (-α) := by
      calc
        _ = (plaquetteClosedNeighbors q).card * (648 * Real.exp (-α)) := by simp
        _ ≤ 19 * (648 * Real.exp (-α)) := by
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast plaquetteClosedNeighbors_card_le q) (by positivity)
        _ = 12312 * Real.exp (-α) := by ring
/-- The complex activity used by the generic cluster-expansion input. -/
@[expose] def isingPolymerWeightComplex (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : ℂ :=
  (isingPolymerWeight β n Θ₁ Θ₂ M γ : ℝ)
/-- The physical contour activity `zβ(γ)=exp(-β|γ|)`, as a complex activity. -/
@[expose] def isingPhysicalWeightComplex (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (γ : IsingContour n Θ₁ Θ₂ M) : ℂ :=
  (contourActivity n Θ₁ Θ₂ M β γ : ℝ)

/-- Absolute cluster summand restricted to clusters containing a contour incompatible with the
fixed plaquette. This is the left side of `eq:ising-anchored-clusters`
(eq. (6.41) [`eq:ising-anchored-clusters`]), with the source weak activity. -/
@[expose] noncomputable def isingAnchoredClusterSummandAbs (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (q : CylinderPlaquetteQuotient n Θ₁ Θ₂)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M) : ℝ := by
  classical
  exact if ∃ i, contourTouchesPlaquette M q (p.2 i) then
    clusterSummandAbs contoursIncompatible
      (isingPolymerWeightComplex β n Θ₁ Θ₂ M) p else 0
private theorem isingPhysicalWeight_le_weakened (β : ℝ) (hβ : 0 ≤ β)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (γ : IsingContour n Θ₁ Θ₂ M) :
    |contourActivity n Θ₁ Θ₂ M β γ| ≤ |isingPolymerWeight β n Θ₁ Θ₂ M γ| := by
  simp only [contourActivity, isingPolymerWeight]
  rw [abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  have ha : 0 ≤ (contourArea n Θ₁ Θ₂ M γ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Applying the frozen input to the physical activity, using the internal KP estimate. -/
private theorem rootedInput_physical (hP : RootedPolymerConvergenceInput)
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (hβ : 0 ≤ β)
    (hKPweak : ∀ γ : IsingContour n Θ₁ Θ₂ M,
      (∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
        |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
          Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ)) ≤
        isingPolymerSize n Θ₁ Θ₂ M γ) :
    Summable (clusterSummandAbs contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)) ∧
    Summable (fun k : ℕ => globalClusterTermAbs contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) k) ∧
    (∀ Λ : Finset (IsingContour n Θ₁ Θ₂ M),
      Summable (finiteClusterSummand contoursIncompatible
        (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ) ∧
      Summable (fun k : ℕ => ‖finiteClusterTerm contoursIncompatible
        (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ k‖) ∧
      Complex.exp (finiteClusterSeries contoursIncompatible
        (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ) =
        finitePolymerPartition contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ) ∧
    rootedClusterBound contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)
      (isingPolymerSize n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  letI : Countable (IsingContour n Θ₁ Θ₂ M) := inferInstance
  have hKP : rootedKPCondition contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)
      (isingPolymerSize n Θ₁ Θ₂ M) := by
    change ∀ γ, (∑' δ, if contoursIncompatible δ γ then
      ‖isingPhysicalWeightComplex β n Θ₁ Θ₂ M δ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0) ≤ _
    intro γ
    rw [tsum_fintype]
    have hsum : (∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
        |contourActivity n Θ₁ Θ₂ M β δ| *
          Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ)) ≤
        isingPolymerSize n Θ₁ Θ₂ M γ := by
      calc
        _ ≤ ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
            |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
              Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) := by
              apply Finset.sum_le_sum
              intro δ hδ
              exact mul_le_mul_of_nonneg_right
                (isingPhysicalWeight_le_weakened β hβ n Θ₁ Θ₂ M δ)
                (Real.exp_nonneg _)
        _ ≤ _ := hKPweak γ
    have hEq : (∑ δ : IsingContour n Θ₁ Θ₂ M,
        if contoursIncompatible δ γ then
          ‖isingPhysicalWeightComplex β n Θ₁ Θ₂ M δ‖ *
            Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0) =
      ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
        |contourActivity n Θ₁ Θ₂ M β δ| *
          Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) := by
      calc
        _ = ∑ δ : IsingContour n Θ₁ Θ₂ M,
            if contoursIncompatible γ δ then
              ‖isingPhysicalWeightComplex β n Θ₁ Θ₂ M δ‖ *
                Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0 := by
              apply Finset.sum_congr rfl
              intro δ hδ
              by_cases h : contoursIncompatible γ δ
              · have hs : contoursIncompatible δ γ :=
                  contoursIncompatible_symm n Θ₁ Θ₂ M h
                simp [h, hs]
              · have hs : ¬ contoursIncompatible δ γ := by
                  intro hs
                  exact h (contoursIncompatible_symm n Θ₁ Θ₂ M hs)
                simp [h, hs]
        _ = ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
            |contourActivity n Θ₁ Θ₂ M β δ| *
              Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) := by
              simp [incompatibleContours, isingPhysicalWeightComplex,
                contourActivity, isingPolymerSize, Finset.sum_filter,
                Complex.norm_exp, Complex.ofReal_re,
                abs_of_nonneg (Real.exp_nonneg _)]
    rw [hEq]
    exact hsum
  have hsum : Summable (fun γ : IsingContour n Θ₁ Θ₂ M =>
      ‖isingPhysicalWeightComplex β n Θ₁ Θ₂ M γ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ M γ)) := by
    exact Summable.of_finite
  have hapos : ∀ γ : IsingContour n Θ₁ Θ₂ M,
      0 < isingPolymerSize n Θ₁ Θ₂ M γ := by
    intro γ
    change 0 < (contourArea n Θ₁ Θ₂ M γ : ℝ)
    exact_mod_cast contourArea_pos' n Θ₁ Θ₂ M γ
  have hsymm : ∀ γ γ' : IsingContour n Θ₁ Θ₂ M,
      contoursIncompatible γ γ' → contoursIncompatible γ' γ := by
    intro γ γ' h
    exact contoursIncompatible_symm n Θ₁ Θ₂ M h
  exact hP (IsingContour n Θ₁ Θ₂ M) contoursIncompatible
    (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)
    (isingPolymerSize n Θ₁ Θ₂ M)
    (fun γ => contoursIncompatible_refl n Θ₁ Θ₂ M γ)
    hsymm hapos hsum hKP
/-- The generic input instantiated on the finite-cylinder contour gas and the weakened activity
`w(γ)=exp(-3β|γ|/4)`. -/
private theorem rootedInput_weakened (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ),
        Summable (clusterSummandAbs contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ M)) ∧
        rootedClusterBound contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ M)
          (isingPolymerSize n Θ₁ Θ₂ M) := by
  obtain ⟨β₀, hβ₀, hbudget⟩ := isingContour_KPCriterion
  refine ⟨β₀, hβ₀, ?_⟩
  intro β hβ n Θ₁ Θ₂ M
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  letI : Countable (IsingContour n Θ₁ Θ₂ M) := inferInstance
  have hKP : rootedKPCondition contoursIncompatible
      (isingPolymerWeightComplex β n Θ₁ Θ₂ M)
      (isingPolymerSize n Θ₁ Θ₂ M) := by
    change ∀ γ, (∑' δ, if contoursIncompatible δ γ then
      ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M δ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0) ≤ _
    intro γ
    rw [tsum_fintype]
    have hsum := hbudget β hβ n Θ₁ Θ₂ M γ
    have hEq : (∑ δ : IsingContour n Θ₁ Θ₂ M,
        if contoursIncompatible δ γ then
          ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M δ‖ *
            Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0) =
      ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
        |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
          Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) := by
      calc
        _ = ∑ δ : IsingContour n Θ₁ Θ₂ M,
            if contoursIncompatible γ δ then
              ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M δ‖ *
                Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) else 0 := by
              apply Finset.sum_congr rfl
              intro δ hδ
              by_cases h : contoursIncompatible γ δ
              · have hs : contoursIncompatible δ γ :=
                  contoursIncompatible_symm n Θ₁ Θ₂ M h
                simp [h, hs]
              · have hs : ¬ contoursIncompatible δ γ := by
                  intro hs
                  exact h (contoursIncompatible_symm n Θ₁ Θ₂ M hs)
                simp [h, hs]
        _ = ∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
            |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
              Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ) := by
              simp [incompatibleContours, isingPolymerWeightComplex,
                isingPolymerWeight, isingPolymerSize, Finset.sum_filter,
                Complex.norm_exp, Complex.ofReal_re,
                abs_of_nonneg (Real.exp_nonneg _)]
    rw [hEq]
    simpa [isingPolymerSize] using hsum
  have hsum : Summable (fun γ : IsingContour n Θ₁ Θ₂ M =>
      ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M γ‖ *
        Real.exp (isingPolymerSize n Θ₁ Θ₂ M γ)) := by
    convert isingContour_weightedActivity_summable n Θ₁ Θ₂ M β using 1
    ext γ
    change ‖(Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ M γ : ℝ)) : ℂ)‖ *
        Real.exp (contourArea n Θ₁ Θ₂ M γ : ℝ) =
      |Real.exp (-(3 * β / 4) * (contourArea n Θ₁ Θ₂ M γ : ℝ))| *
        Real.exp (contourArea n Θ₁ Θ₂ M γ : ℝ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hapos : ∀ γ : IsingContour n Θ₁ Θ₂ M,
      0 < isingPolymerSize n Θ₁ Θ₂ M γ := by
    intro γ
    change 0 < (contourArea n Θ₁ Θ₂ M γ : ℝ)
    exact_mod_cast contourArea_pos' n Θ₁ Θ₂ M γ
  have hsymm : ∀ γ γ' : IsingContour n Θ₁ Θ₂ M,
      contoursIncompatible γ γ' → contoursIncompatible γ' γ := by
    intro γ γ' h
    exact contoursIncompatible_symm n Θ₁ Θ₂ M h
  have hresult := hP (IsingContour n Θ₁ Θ₂ M) contoursIncompatible
    (isingPolymerWeightComplex β n Θ₁ Θ₂ M)
    (isingPolymerSize n Θ₁ Θ₂ M)
    (fun γ => contoursIncompatible_refl n Θ₁ Θ₂ M γ)
    hsymm hapos hsum hKP
  exact ⟨hresult.1, hresult.2.2.2⟩

/-- Statement for `eq:ising-anchored-clusters` (eq. The source activity is represented by its weak activity and the plaquette
anchor is the quotient plaquette `q`. -/
theorem ising_anchored_clusters (hP : RootedPolymerConvergenceInput) :
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
          (q : CylinderPlaquetteQuotient n Θ₁ Θ₂),
          ∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
            isingAnchoredClusterSummandAbs β n Θ₁ Θ₂ M q p ≤
            C * Real.exp (-c * β) := by
  obtain ⟨βW, hβW, hweak⟩ := rootedInput_weakened hP
  let β₀ : ℝ := max 1000 βW
  refine ⟨12312 * Real.exp 1, 3 / 4, β₀, ?_, ?_, ?_, ?_⟩
  · positivity
  · norm_num
  · dsimp [β₀]
    exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  · intro β hβ n Θ₁ Θ₂ M q
    classical
    have hβ1000 : 1000 ≤ β := le_trans (le_max_left _ _) hβ
    have hβW : βW ≤ β := le_trans (le_max_right _ _) hβ
    have hweakβ := hweak β hβW n Θ₁ Θ₂ M
    letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
    letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
    let α : ℝ := 3 * β / 4 - 1
    have hα : 0 ≤ α := by dsimp [α]; nlinarith
    have hαlarge : 749 ≤ α := by dsimp [α]; nlinarith
    have hexp : 750 ≤ Real.exp α := by
      calc
        750 ≤ α + 1 := by linarith
        _ ≤ Real.exp α := Real.add_one_le_exp α
    have hexpNeg : Real.exp (-α) ≤ 1 / 750 := by
      rw [Real.exp_neg]
      simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hexp
    have hr : 324 * Real.exp (-α) ≤ 1 / 2 := by nlinarith
    letI : DecidablePred (contourTouchesPlaquette M q) := Classical.decPred _
    have hroot := anchoredClusterTsum_le_rootedTsum
      contoursIncompatible
      (fun γ γ' h => contoursIncompatible_symm n Θ₁ Θ₂ M h)
      (isingPolymerWeightComplex β n Θ₁ Θ₂ M)
      (isingPolymerSize n Θ₁ Θ₂ M)
      (contourTouchesPlaquette M q)
      hweakβ.1 hweakβ.2
    have hwgt (γ : IsingContour n Θ₁ Θ₂ M) :
        ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M γ‖ *
            Real.exp (isingPolymerSize n Θ₁ Θ₂ M γ) =
          Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) := by
      unfold isingPolymerWeightComplex isingPolymerWeight isingPolymerSize
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      congr 1
      dsimp [α]
      ring
    have hmassEq :
        (∑ γ : IsingContour n Θ₁ Θ₂ M,
          if contourTouchesPlaquette M q γ then
            ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M γ‖ *
              Real.exp (isingPolymerSize n Θ₁ Θ₂ M γ) else 0) =
        ∑ γ : IsingContour n Θ₁ Θ₂ M,
          if contourTouchesPlaquette M q γ then
            Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := by
      apply Finset.sum_congr rfl
      intro γ hγ
      split_ifs <;> simp [hwgt]
    calc
      _ = ∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
            if ∃ i, contourTouchesPlaquette M q (p.2 i) then
              clusterSummandAbs contoursIncompatible
                (isingPolymerWeightComplex β n Θ₁ Θ₂ M) p else 0 := by
        apply tsum_congr
        intro p
        rfl
      _ ≤ ∑ γ : IsingContour n Θ₁ Θ₂ M,
            if contourTouchesPlaquette M q γ then
              ‖isingPolymerWeightComplex β n Θ₁ Θ₂ M γ‖ *
                Real.exp (isingPolymerSize n Θ₁ Θ₂ M γ) else 0 := hroot
      _ = ∑ γ : IsingContour n Θ₁ Θ₂ M,
            if contourTouchesPlaquette M q γ then
              Real.exp (-α * (contourArea n Θ₁ Θ₂ M γ : ℝ)) else 0 := hmassEq
      _ ≤ 12312 * Real.exp (-α) :=
        anchoredRootWeight_sum_le n Θ₁ Θ₂ M q α hα hr
      _ = (12312 * Real.exp 1) * Real.exp (-(3 / 4 : ℝ) * β) := by
        rw [show -α = 1 + (-(3 * β / 4)) by dsimp [α]; ring, Real.exp_add]
        rw [show -(3 * β / 4) = -(3 / 4 : ℝ) * β by ring]
        ring

/-- The only external hypothesis is the frozen rooted input; the theorem
quantifies uniformly over finite quotients, their heights, and the physical finite-gas series. -/
theorem ising_cluster_convergence (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ),
        (∀ γ : IsingContour n Θ₁ Θ₂ M,
          (∑ δ ∈ incompatibleContours n Θ₁ Θ₂ M γ,
            |isingPolymerWeight β n Θ₁ Θ₂ M δ| *
              Real.exp (isingPolymerSize n Θ₁ Θ₂ M δ)) ≤
            isingPolymerSize n Θ₁ Θ₂ M γ) ∧
        rootedClusterBound contoursIncompatible
          (isingPolymerWeightComplex β n Θ₁ Θ₂ M)
          (isingPolymerSize n Θ₁ Θ₂ M) ∧
        (Summable (clusterSummandAbs contoursIncompatible
            (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)) ∧
          Summable (fun k : ℕ => globalClusterTermAbs contoursIncompatible
            (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) k) ∧
          (∀ Λ : Finset (IsingContour n Θ₁ Θ₂ M),
            Summable (finiteClusterSummand contoursIncompatible
              (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ) ∧
            Summable (fun k : ℕ => ‖finiteClusterTerm contoursIncompatible
              (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ k‖) ∧
            Complex.exp (finiteClusterSeries contoursIncompatible
              (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ) =
              finitePolymerPartition contoursIncompatible
                (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ)) := by
  rcases isingContour_KPCriterion with ⟨βKP, hβKP, hbudget⟩
  rcases rootedInput_weakened hP with ⟨βW, hβW, hrooted⟩
  let β₀ := max βKP βW
  refine ⟨β₀, lt_of_lt_of_le hβKP (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ M
  have hβkp : βKP ≤ β := le_trans (le_max_left _ _) hβ
  have hβw : βW ≤ β := le_trans (le_max_right _ _) hβ
  have hcriterion := hbudget β hβkp n Θ₁ Θ₂ M
  have hroot := (hrooted β hβw n Θ₁ Θ₂ M).2
  have hphysical := rootedInput_physical hP β n Θ₁ Θ₂ M
    (le_trans (le_of_lt hβKP) hβkp) hcriterion
  exact ⟨hcriterion, hroot,
    ⟨hphysical.1, hphysical.2.1, hphysical.2.2.1⟩⟩
/-- The Ursell summand in `eq:ising-U-clusters`, in the repository's complex-valued cluster
API. Taking its real part recovers the real source convention (eq. (6.42) [`eq:ising-U-clusters`]). -/
@[expose] noncomputable def isingBadInterfaceClusterSummand (β : ℝ)
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M)
    (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M) : ℂ := by
  classical
  exact if ∃ i, contourIncompatibleWithInterface (p.2 i) (disagreementBonds I.1.1) then
    clusterSummand contoursIncompatible (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) p else 0

private theorem isingClusterSeries_eq_sigma {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {M : ℕ}
    (Λ : Finset (IsingContour n Θ₁ Θ₂ M))
    (hs : Summable (finiteClusterSummand contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ)) :
    finiteClusterSeries contoursIncompatible (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ =
      ∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
        finiteClusterSummand contoursIncompatible
          (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ p := by
  unfold finiteClusterSeries finiteClusterTerm
  exact hs.tsum_sigma.symm
private theorem realLog_eq_re_of_exp {z : ℂ} {x : ℝ} (hx : 0 < x)
    (h : Complex.exp z = (x : ℂ)) : Real.log x = z.re := by
  have he : Real.exp z.re = x := by
    have hn := congrArg norm h
    simpa [Complex.norm_exp, Complex.norm_real, abs_of_pos hx] using hn
  rw [← Real.log_exp z.re, he]

private theorem sum_powerset_filter_eq {α : Type} [DecidableEq α] [Fintype α]
    (Q : α → Prop) [DecidablePred Q] (f : Finset α → ℂ) :
    ∑ F ∈ (Finset.univ.filter Q).powerset, f F =
      ∑ F : Finset α, if ∀ x ∈ F, Q x then f F else 0 := by
  classical
  calc
    _ = ∑ F : Finset α, if F ∈ (Finset.univ.filter Q).powerset then f F else 0 := by
      simpa using (Finset.sum_ite_mem Finset.univ (Finset.univ.filter Q).powerset f).symm
    _ = _ := by
      apply Fintype.sum_congr
      intro F
      simp [Finset.mem_powerset, Finset.subset_iff]
/-- Statement for `eq:ising-U-clusters` (eq. The complex cluster series is projected to its real part to match the source's
real activities and Ursell sum. -/
theorem ising_U_clusters (hP : RootedPolymerConvergenceInput) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
      ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (I : ErasureInterface n Θ₁ Θ₂ M),
        oneSheetNormalizedLogCorrection β n Θ₁ Θ₂ M I =
          - (∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
            isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I p).re := by
  classical
  rcases isingContour_KPCriterion with ⟨βK, hβK, hbudget⟩
  rcases rootedInput_weakened hP with ⟨βW, hβW, _⟩
  let β₀ := max βK βW
  refine ⟨β₀, lt_of_lt_of_le hβK (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ M I
  letI : Finite (IsingContour n Θ₁ Θ₂ M) := isingContours_finite n Θ₁ Θ₂ M
  letI : Fintype (IsingContour n Θ₁ Θ₂ M) := Fintype.ofFinite _
  have hKP := hbudget β (le_trans (le_max_left _ _) hβ) n Θ₁ Θ₂ M
  have hp := rootedInput_physical hP β n Θ₁ Θ₂ M
    (le_trans (le_of_lt hβK) (le_trans (le_max_left _ _) hβ)) hKP
  let Λ := Finset.univ.filter
    (fun γ : IsingContour n Θ₁ Θ₂ M =>
      ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1))
  have hA := hp.2.2.1 Finset.univ
  have hR := hp.2.2.1 Λ
  have hseriesA := isingClusterSeries_eq_sigma Finset.univ hA.1
  have hseriesR := isingClusterSeries_eq_sigma Λ hR.1
  have hpartA : finitePolymerPartition contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Finset.univ =
        (closedContourPartitionFunction n Θ₁ Θ₂ M β : ℂ) := by
    classical
    have hpowerset : (Finset.univ : Finset (IsingContour n Θ₁ Θ₂ M)).powerset =
        Finset.univ := by ext F; simp
    unfold finitePolymerPartition closedContourPartitionFunction
    rw [hpowerset]
    push_cast
    apply Fintype.sum_congr
    intro F
    by_cases hc : compatibleFamily contoursIncompatible F
    · have hc' : IsCompatibleContourFamily F := by
        change ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → ¬ contoursIncompatible γ δ
        exact hc
      simp [hc, hc', isingPhysicalWeightComplex,
        contourActivity, Complex.ofReal_prod, Complex.ofReal_exp]
    · have hc' : ¬ IsCompatibleContourFamily F := by
        change ¬ (∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → ¬ contoursIncompatible γ δ)
        exact hc
      simp [hc, hc']
  have hpartR : finitePolymerPartition contoursIncompatible
      (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ =
        (interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I : ℂ) := by
    classical
    unfold finitePolymerPartition interfaceCompatibleContourPartitionFunction
    rw [sum_powerset_filter_eq]
    push_cast
    apply Fintype.sum_congr
    intro F
    by_cases hc : compatibleFamily contoursIncompatible F
    · have hcPred : ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → ¬ contoursIncompatible γ δ := by
        simpa [compatibleFamily] using hc
      have hc' : IsCompatibleContourFamily F := by
        change ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → ¬ contoursIncompatible γ δ
        exact hcPred
      by_cases hg : ∀ γ ∈ F,
          ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)
      · rw [if_pos hg, if_pos hc, if_pos ⟨hc', hg⟩]
        simp [isingPhysicalWeightComplex, contourActivity,
          Complex.ofReal_prod, Complex.ofReal_exp]
      · have hbad : ¬ (IsCompatibleContourFamily F ∧ ∀ γ ∈ F,
            ¬ contourIncompatibleWithInterface γ (disagreementBonds I.1.1)) :=
          fun h => hg h.2
        rw [if_neg hg, if_neg hbad]
        rfl
    · have hcPred : ¬ (∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → ¬ contoursIncompatible γ δ) := by
        simpa [compatibleFamily] using hc
      have hc' : ¬ IsCompatibleContourFamily F := by
        change ¬ (∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → ¬ contoursIncompatible γ δ)
        exact hcPred
      simp [hc, hc']
  have hbad (p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M) :
      finiteClusterSummand contoursIncompatible (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)
          Finset.univ p -
        finiteClusterSummand contoursIncompatible (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)
          Λ p = isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I p := by
    by_cases hb : ∃ i, contourIncompatibleWithInterface (p.2 i) (disagreementBonds I.1.1)
    · have hn : ¬ ∀ i, p.2 i ∈ Λ := by
        intro hall
        rcases hb with ⟨i, hi⟩
        exact (Finset.mem_filter.mp (hall i)).2 hi
      simp [isingBadInterfaceClusterSummand, finiteClusterSummand, Λ, hb, hn]
    · have hall : ∀ i, p.2 i ∈ Λ := by
        intro i
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          intro hi
          exact hb ⟨i, hi⟩⟩
      simp [isingBadInterfaceClusterSummand, finiteClusterSummand, Λ, hb, hall]
  have hsplit :
      finiteClusterSeries contoursIncompatible (isingPhysicalWeightComplex β n Θ₁ Θ₂ M)
          Finset.univ -
        finiteClusterSeries contoursIncompatible (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ =
        ∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
          isingBadInterfaceClusterSummand β n Θ₁ Θ₂ M I p := by
    rw [hseriesA, hseriesR]
    calc
      _ = ∑' p : Σ k : ℕ, Fin (k + 1) → IsingContour n Θ₁ Θ₂ M,
          (finiteClusterSummand contoursIncompatible
            (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Finset.univ p -
           finiteClusterSummand contoursIncompatible
            (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ p) :=
        (hA.1.tsum_sub hR.1).symm
      _ = _ := tsum_congr hbad
  let S₀ := finiteClusterSeries contoursIncompatible
    (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Finset.univ
  let S₁ := finiteClusterSeries contoursIncompatible
    (isingPhysicalWeightComplex β n Θ₁ Θ₂ M) Λ
  have hZ : 0 < closedContourPartitionFunction n Θ₁ Θ₂ M β :=
    closedContourPartitionFunction_pos β n Θ₁ Θ₂ M
  have hXi : 0 < oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I :=
    oneSheetErasurePartitionFunction_pos β n Θ₁ Θ₂ M I
  have hexp₀ : Complex.exp S₀ =
      (closedContourPartitionFunction n Θ₁ Θ₂ M β : ℂ) := by
    rw [← hpartA]
    simpa [S₀] using hA.2.2
  have hexp₁ : Complex.exp S₁ =
      (interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I : ℂ) := by
    rw [← hpartR]
    simpa [S₁] using hR.2.2
  have hlog₀ := realLog_eq_re_of_exp hZ hexp₀
  have hXiR : 0 < interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I := by
    rw [← oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction]
    exact hXi
  have hlog₁ := realLog_eq_re_of_exp hXiR hexp₁
  unfold oneSheetNormalizedLogCorrection
  rw [oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction,
    hlog₁, hlog₀]
  rw [← Complex.sub_re, show S₁ - S₀ = -(S₀ - S₁) by ring, hsplit]
  simp

end

end TiltedIsing.Impl.Ising

end
