-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Anchored connected-graph summability

The infinite-volume step. The edge-increment map is
injective for a connected graph after anchoring one vertex. Pulling back
an absolutely summable product of independent edge variables therefore
gives an absolutely summable graph amplitude. This route even allows
every edge to pay an ℓ¹ norm, instead of reserving a spanning tree.
-/

public section
open Classical
open Filter
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A finite connected incidence graph with a distinguished anchor.
Edges retain their occurrence labels and orientation, so repeated Wick
contractions are separate edges. Connectivity ignores orientation.
-/
structure DiracConnectedIncidence (V : Type*) (edges : ℕ) where
  root : V
  source : Fin edges → V
  target : Fin edges → V
  connected : ∀ v, Relation.EqvGen
    (fun u w => ∃ i, source i = u ∧ target i = w) root v

/-- Actual position assignments with the anchor at the origin. -/
@[expose] def DiracAnchoredPositions {V : Type*} {edges : ℕ}
    (G : DiracConnectedIncidence V edges) :=
  {x : V → ℤ × ℤ // x G.root = 0}

/-- The actual spatial increments along labeled contraction edges. -/
@[expose] def DiracConnectedIncidence.increments {V : Type*} {edges : ℕ}
    (G : DiracConnectedIncidence V edges) (x : DiracAnchoredPositions G) : Fin edges → ℤ × ℤ :=
  fun i => x.val (G.source i) - x.val (G.target i)

/-- Connectivity and the anchor recover all positions from edge increments.
No spanning-tree or incidence-map injectivity premise is assumed. -/
theorem DiracConnectedIncidence.increments_injective {V : Type*} {edges : ℕ}
    (G : DiracConnectedIncidence V edges) : Function.Injective G.increments := by
  intro x y hxy
  have hrel : ∀ u v, Relation.EqvGen
      (fun u w => ∃ i, G.source i = u ∧ G.target i = w) u v →
      x.val u - y.val u = x.val v - y.val v := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨i, rfl, rfl⟩ := h
      have hh := congrFun hxy i
      exact sub_eq_sub_iff_sub_eq_sub.mp hh
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  apply Subtype.ext
  funext v
  have hh := (hrel G.root v (G.connected v)).symm
  rw [x.property, y.property, sub_self] at hh
  exact sub_eq_zero.mp hh

/-- A finite product of nonnegative summable one-edge functions is
summable on the carrier of independent edge increments. -/
theorem dirac_independent_edge_product_summable {X : Type*} (edges : ℕ)
    (f : Fin edges → X → ℝ) (hf : ∀ i, Summable (f i)) (hn : ∀ i x, 0 ≤ f i x) :
    Summable (fun z : Fin edges → X => ∏ i, f i (z i)) := by
  induction edges with
  | zero =>
    letI : Fintype (Fin 0 → X) := Fintype.ofSubsingleton (fun i => Fin.elim0 i)
    exact (hasSum_fintype _).summable
  | succ edges ih =>
    have ht : Summable (fun z : Fin edges → X => ∏ i, f i.succ (z i)) :=
      ih (fun i => f i.succ) (fun i => hf i.succ) (fun i => hn i.succ)
    have ht₀ : 0 ≤ (fun z : Fin edges → X => ∏ i, f i.succ (z i)) :=
      fun z => Finset.prod_nonneg (fun i _ => hn i.succ (z i))
    have hp : Summable (fun p : X × (Fin edges → X) => f 0 p.1 * ∏ i, f i.succ (p.2 i)) := by
      apply (summable_prod_of_nonneg (fun p : X × (Fin edges → X) =>
        mul_nonneg (hn 0 p.1) (ht₀ p.2))).2
      refine ⟨fun x => ht.mul_left (f 0 x), ?_⟩
      simpa only [ht.tsum_mul_left] using (hf 0).mul_right (∑' z : Fin edges → X, ∏ i, f i.succ (z i))
    have hh := hp.comp_injective (Fin.consEquiv (fun _ : Fin (edges + 1) => X)).symm.injective
    simpa only [Function.comp_def, Fin.prod_univ_succ, Fin.consEquiv,
      Equiv.coe_fn_symm_mk, Fin.tail] using hh

/-- Absolute convergence of the actual connected Wick graph amplitude.
The infinite-volume source coefficients are finite linear combinations
of such amplitudes at each fixed formal order.
-/
theorem diracConnectedGraph_absolute_summability {V : Type*} {edges : ℕ}
    (G : DiracConnectedIncidence V edges) (g : Fin edges → ℤ × ℤ → ℂ)
    (hg : ∀ i, Summable (fun z => ‖g i z‖)) :
    Summable (fun x : DiracAnchoredPositions G => ‖∏ i, g i (G.increments x i)‖) := by
  have hprod := dirac_independent_edge_product_summable edges
    (fun i z => ‖g i z‖) hg (fun _ _ => norm_nonneg _)
  have hh := hprod.comp_injective G.increments_injective
  simpa only [norm_prod, Function.comp_def] using hh

/-- Restriction of a connected graph's actual vertex positions to the
reflection-invariant lattice box of radius `N`. -/
@[expose] noncomputable def diracGraphBoxCutoff {V : Type*} [Fintype V] {edges : ℕ}
    (G : DiracConnectedIncidence V edges) (N : ℕ) (x : DiracAnchoredPositions G) : ℂ :=
  if ∀ v, (x.val v).1.natAbs ≤ N ∧ (x.val v).2.natAbs ≤ N then 1 else 0

/-- Exhausting the actual vertex boxes removes the cutoff in every
absolutely summable connected graph amplitude.
The bound and pointwise convergence of the cutoff are proved here.
-/
theorem diracConnectedGraph_box_limit {V : Type*} [Fintype V] {edges : ℕ}
    (G : DiracConnectedIncidence V edges) (g : Fin edges → ℤ × ℤ → ℂ)
    (hg : ∀ i, Summable (fun z => ‖g i z‖)) :
    Filter.Tendsto (fun N : ℕ => ∑' x : DiracAnchoredPositions G,
      diracGraphBoxCutoff G N x * ∏ i, g i (G.increments x i)) Filter.atTop
      (nhds (∑' x : DiracAnchoredPositions G, ∏ i, g i (G.increments x i))) := by
  apply tendsto_tsum_of_dominated_convergence (diracConnectedGraph_absolute_summability G g hg)
  · intro x
    let B := ∑ v, ((x.val v).1.natAbs + (x.val v).2.natAbs)
    have hevent : ∀ᶠ N : ℕ in Filter.atTop, diracGraphBoxCutoff G N x = 1 := by
      filter_upwards [Filter.eventually_ge_atTop B] with N hN
      apply if_pos
      intro v
      have hv := Finset.single_le_sum
        (f := fun v => (x.val v).1.natAbs + (x.val v).2.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      change (x.val v).1.natAbs + (x.val v).2.natAbs ≤ B at hv
      omega
    apply Filter.Tendsto.congr' (f₁ := fun _ : ℕ => ∏ i, g i (G.increments x i))
      (hevent.mono (fun N hN => by rw [hN, one_mul]))
      tendsto_const_nhds
  · apply Filter.Eventually.of_forall
    intro N x
    rw [norm_mul]
    have hc : ‖diracGraphBoxCutoff G N x‖ ≤ 1 := by
      unfold diracGraphBoxCutoff
      split_ifs <;> norm_num
    exact mul_le_of_le_one_left (norm_nonneg _) hc

end TiltedIsing.Impl.RG
