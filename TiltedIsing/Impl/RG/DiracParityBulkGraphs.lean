-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityInfrared
import Mathlib.Tactic

/-! # Reflection of the absolutely convergent bulk Wick graphs

External labels remain ordered. Their prescribed vertex
positions are imposed by an indicator, rather than summed out. The
quartic half-edge count gives `2*edges + 2*m = 4*vertices`, and hence the
parity of the propagator product is exactly `(-1)^m`.
-/

public section
open Classical Filter
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Simultaneous reversal of every relative vertex position of an
anchored connected graph. -/
@[expose] def diracAnchoredReflection {V : Type*} {edges : ℕ}
    (G : DiracConnectedIncidence V edges) : DiracAnchoredPositions G ≃ DiracAnchoredPositions G where
  toFun x := ⟨-x.val, by simp [x.property]⟩
  invFun x := ⟨-x.val, by simp [x.property]⟩
  left_inv x := by apply Subtype.ext; simp
  right_inv x := by apply Subtype.ext; simp

/-- The ordered external-position indicator of a contraction graph. -/
@[expose] noncomputable def diracGraphExternalIndicator {V : Type*} {edges m : ℕ}
    (G : DiracConnectedIncidence V edges) (external : Fin (2 * m) → V)
    (u : Fin (2 * m) → ℤ × ℤ) (x : DiracAnchoredPositions G) : ℂ :=
  if ∀ i, x.val (external i) = u i then 1 else 0

/-- A connected bulk Wick graph kernel, with its actual propagators and
ordered external positions. The anchor fixes the common translation.
No parity factor is included in the definition. -/
@[expose] noncomputable def diracBulkGraphKernel {V : Type*} {edges m : ℕ}
    (G : DiracConnectedIncidence V edges) (g : Fin edges → ℤ × ℤ → ℂ)
    (external : Fin (2 * m) → V) (u : Fin (2 * m) → ℤ × ℤ) : ℂ :=
  ∑' x : DiracAnchoredPositions G,
    diracGraphExternalIndicator G external u x * ∏ i, g i (G.increments x i)

/-- Fixing the ordered external positions preserves absolute graph
summability. This rules out assigning an arbitrary value to a divergent
bulk coefficient. -/
theorem diracBulkGraphKernel_absolute_summability {V : Type*} {edges m : ℕ}
    (G : DiracConnectedIncidence V edges) (g : Fin edges → ℤ × ℤ → ℂ)
    (hg : ∀ i, Summable (fun z => ‖g i z‖))
    (external : Fin (2 * m) → V) (u : Fin (2 * m) → ℤ × ℤ) :
    Summable (fun x : DiracAnchoredPositions G =>
      ‖diracGraphExternalIndicator G external u x * ∏ i, g i (G.increments x i)‖) := by
  apply (diracConnectedGraph_absolute_summability G g hg).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  rw [norm_mul]
  have hc : ‖diracGraphExternalIndicator G external u x‖ ≤ 1 := by
    unfold diracGraphExternalIndicator
    split_ifs <;> norm_num
  exact mul_le_of_le_one_left (norm_nonneg _) hc

/-- The external-position constraint reflects along with all vertices. -/
theorem diracGraphExternalIndicator_reflection {V : Type*} {edges m : ℕ}
    (G : DiracConnectedIncidence V edges) (external : Fin (2 * m) → V)
    (u : Fin (2 * m) → ℤ × ℤ) (x : DiracAnchoredPositions G) :
    diracGraphExternalIndicator G external (-u) (diracAnchoredReflection G x) =
      diracGraphExternalIndicator G external u x := by
  change (if ∀ i, -x.val (external i) = -u i then (1 : ℂ) else 0) =
    (if ∀ i, x.val (external i) = u i then 1 else 0)
  simp only [neg_inj]

/-- The half-edge count of complete quartic vertices implies the source
external parity, independently of the number of internal contractions. -/
theorem diracQuarticGraph_edge_parity (edges m vertices : ℕ)
    (hcount : 2 * edges + 2 * m = 4 * vertices) :
    (-1 : ℂ) ^ edges = (-1 : ℂ) ^ m := by
  have he : edges + m = 2 * vertices := by omega
  have hh : (-1 : ℂ) ^ edges * (-1 : ℂ) ^ m = 1 := by
    rw [← pow_add, he, pow_mul]
    norm_num
  calc
    _ = ((-1 : ℂ) ^ edges * (-1 : ℂ) ^ m) * (-1 : ℂ) ^ m := by
      rw [mul_assoc, ← mul_pow]
      norm_num
    _ = _ := by rw [hh, one_mul]

/-- Every connected quartic Wick graph has the claimed bulk kernel
parity. The proof reflects its actual spatial summation variables. -/
theorem diracBulkGraphKernel_reflection {V : Type*} [Fintype V] {edges m : ℕ}
    (G : DiracConnectedIncidence V edges) (g : Fin edges → ℤ × ℤ → ℂ)
    (hodd : ∀ i z, g i (-z) = -g i z)
    (hcount : 2 * edges + 2 * m = 4 * Fintype.card V)
    (external : Fin (2 * m) → V) (u : Fin (2 * m) → ℤ × ℤ) :
    diracBulkGraphKernel G g external (-u) = (-1 : ℂ) ^ m * diracBulkGraphKernel G g external u := by
  unfold diracBulkGraphKernel
  rw [← (diracAnchoredReflection G).tsum_eq
    (fun x => diracGraphExternalIndicator G external (-u) x * ∏ i, g i (G.increments x i))]
  have hprod (x : DiracAnchoredPositions G) :
      (∏ i, g i (G.increments (diracAnchoredReflection G x) i)) =
        (-1 : ℂ) ^ m * ∏ i, g i (G.increments x i) := by
    have he (i : Fin edges) : G.increments (diracAnchoredReflection G x) i = -(G.increments x i) := by
      change -x.val (G.source i) - -x.val (G.target i) = -(x.val (G.source i) - x.val (G.target i))
      abel
    simp_rw [he, hodd]
    rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin,
      diracQuarticGraph_edge_parity edges m (Fintype.card V) hcount]
  simp_rw [diracGraphExternalIndicator_reflection, hprod]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro x
  ring

/-- The actual reference propagators satisfy both the summability and
oddness hypotheses of the preceding graph theorems. -/
theorem diracReferencePropagator_odd (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (flavor : Fin 2) (x : ℤ × ℤ) :
    diracReferencePropagator D J flavor (-x) = -diracReferencePropagator D J flavor x := by
  unfold diracReferencePropagator
  simp_rw [linearShellCovariance_neg]
  rw [Finset.sum_neg_distrib]

/-- The source box cutoffs converge to the bulk kernel while keeping
all prescribed external positions fixed. -/
theorem diracBulkGraphKernel_box_limit {V : Type*} [Fintype V] {edges m : ℕ}
    (G : DiracConnectedIncidence V edges) (g : Fin edges → ℤ × ℤ → ℂ)
    (hg : ∀ i, Summable (fun z => ‖g i z‖))
    (external : Fin (2 * m) → V) (u : Fin (2 * m) → ℤ × ℤ) :
    Tendsto (fun N : ℕ => ∑' x : DiracAnchoredPositions G,
      diracGraphBoxCutoff G N x *
        (diracGraphExternalIndicator G external u x * ∏ i, g i (G.increments x i)))
      atTop (nhds (diracBulkGraphKernel G g external u)) := by
  apply tendsto_tsum_of_dominated_convergence
    (diracBulkGraphKernel_absolute_summability G g hg external u)
  · intro x
    let B := ∑ v, ((x.val v).1.natAbs + (x.val v).2.natAbs)
    have he : ∀ᶠ N : ℕ in atTop, diracGraphBoxCutoff G N x = 1 := by
      filter_upwards [eventually_ge_atTop B] with N hN
      apply if_pos
      intro v
      have hv := Finset.single_le_sum
        (f := fun v => (x.val v).1.natAbs + (x.val v).2.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      change (x.val v).1.natAbs + (x.val v).2.natAbs ≤ B at hv
      omega
    apply Tendsto.congr'
      (f₁ := fun _ : ℕ => diracGraphExternalIndicator G external u x * ∏ i, g i (G.increments x i))
      (he.mono (fun N hN => by rw [hN, one_mul])) tendsto_const_nhds
  · apply Eventually.of_forall
    intro N x
    rw [norm_mul]
    have hc : ‖diracGraphBoxCutoff G N x‖ ≤ 1 := by
      unfold diracGraphBoxCutoff
      split_ifs <;> norm_num
    exact mul_le_of_le_one_left (norm_nonneg _) hc

/-- For the actual finite sums of linear shells, every complete quartic
connected graph has an absolutely convergent ordered bulk kernel with
source parity and convergent reflection-invariant volume cutoffs.
-/
theorem diracParity_reference_bulk_graph {V : Type*} [Fintype V] {edges m : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ) (G : DiracConnectedIncidence V edges)
    (flavor : Fin edges → Fin 2)
    (hcount : 2 * edges + 2 * m = 4 * Fintype.card V)
    (external : Fin (2 * m) → V) (u : Fin (2 * m) → ℤ × ℤ) :
    let g := fun i => diracReferencePropagator D J (flavor i)
    Summable (fun x : DiracAnchoredPositions G =>
      ‖diracGraphExternalIndicator G external u x * ∏ i, g i (G.increments x i)‖) ∧
    diracBulkGraphKernel G g external (-u) = (-1 : ℂ) ^ m * diracBulkGraphKernel G g external u ∧
    Tendsto (fun N : ℕ => ∑' x : DiracAnchoredPositions G,
      diracGraphBoxCutoff G N x *
        (diracGraphExternalIndicator G external u x * ∏ i, g i (G.increments x i)))
      atTop (nhds (diracBulkGraphKernel G g external u)) := by
  let g := fun i => diracReferencePropagator D J (flavor i)
  have hg (i) : Summable (fun z => ‖g i z‖) :=
    diracParity_finiteShell_absolute_summability D J (flavor i)
  exact ⟨diracBulkGraphKernel_absolute_summability G g hg external u,
    diracBulkGraphKernel_reflection G g (fun i z => diracReferencePropagator_odd D J (flavor i) z)
      hcount external u,
    diracBulkGraphKernel_box_limit G g hg external u⟩

end TiltedIsing.Impl.RG
