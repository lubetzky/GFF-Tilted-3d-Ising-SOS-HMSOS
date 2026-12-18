-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitLong
import Mathlib.Tactic

/-! # The internal connecting length dominates the pattern size -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped Classical

/-- Adjacent honeycomb vertices have different colours. -/
private theorem honeycomb_adj_snd_ne {x y : HexVertex} (h : honeycomb.Adj x y) : x.2 ≠ y.2 := by
  rcases h with ⟨hx, hy, _⟩ | ⟨hx, hy, _⟩
  · rw [hx, hy]; decide
  · rw [hx, hy]; decide

/-- A tree inside the honeycomb graph on a finite vertex set, with edge weights at least `1`
unless the two endpoints sit at the same planar coordinate, has total weight at least half the
number of vertices minus one: the edges with equal coordinates form a matching. -/
theorem honeycomb_tree_weight_ge (S : Finset HexVertex)
    (G : SimpleGraph ↥(S : Set HexVertex)) [Fintype G.edgeSet]
    (hle : G ≤ (honeycomb.induce (S : Set HexVertex))) (hT : G.IsTree)
    (w : Sym2 ↥(S : Set HexVertex) → ℝ) (hw0 : ∀ e, 0 ≤ w e)
    (hw : ∀ x y : ↥(S : Set HexVertex), x.val.1 ≠ y.val.1 → 1 ≤ w s(x, y)) :
    (S.card : ℝ) / 2 - 1 ≤ ∑ e ∈ G.edgeFinset, w e := by
  let V := ↥(S : Set HexVertex)
  let G0 : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ x.val.1 = y.val.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have hG0 : G0 ≤ G := fun x y h => h.1
  have hdeg : ∀ x : V, G0.degree x ≤ 1 := by
    intro x
    unfold SimpleGraph.degree
    rw [Finset.card_le_one]
    intro y hy z hz
    rw [SimpleGraph.mem_neighborFinset] at hy hz
    have hy' : honeycomb.Adj x.val y.val := hle hy.1
    have hz' : honeycomb.Adj x.val z.val := hle hz.1
    have h1 := honeycomb_adj_snd_ne hy'
    have h2 := honeycomb_adj_snd_ne hz'
    have h3 : y.val.2 = z.val.2 := by
      rcases hb : x.val.2 <;> rcases hc : y.val.2 <;> rcases hd : z.val.2 <;> simp_all
    apply Subtype.ext
    exact Prod.ext (hy.2.symm.trans hz.2) h3
  have hhand := G0.sum_degrees_eq_twice_card_edges
  have hV : Fintype.card V = S.card := by simp [V]
  have hE0 : 2 * G0.edgeFinset.card ≤ S.card := by
    rw [← hhand, ← hV]
    calc ∑ v, G0.degree v ≤ ∑ _v : V, 1 := Finset.sum_le_sum fun v _ => hdeg v
      _ = _ := by simp
  have hsub : G0.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG0
  have hcard := hT.card_edgeFinset
  have hsum : ∑ _e ∈ G.edgeFinset \ G0.edgeFinset, (1 : ℝ) ≤ ∑ e ∈ G.edgeFinset, w e := by
    calc ∑ _e ∈ G.edgeFinset \ G0.edgeFinset, (1 : ℝ)
        ≤ ∑ e ∈ G.edgeFinset \ G0.edgeFinset, w e := by
          apply Finset.sum_le_sum
          intro e he
          rw [Finset.mem_sdiff] at he
          induction e using Sym2.inductionOn with
          | hf x y =>
            have hadj : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he.1
            have hne : x.val.1 ≠ y.val.1 := by
              intro heq
              exact he.2 (SimpleGraph.mem_edgeFinset.mpr (show G0.Adj x y from ⟨hadj, heq⟩))
            exact hw x y hne
      _ ≤ ∑ e ∈ G.edgeFinset, w e :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun e _ _ => hw0 e)
  refine le_trans ?_ hsum
  rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub, nsmul_eq_mul, mul_one]
  have h1 : G.edgeFinset.card + 1 = S.card := hcard.trans hV
  have h2 : G0.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
  rw [Nat.cast_sub h2]
  have h3 : (G.edgeFinset.card : ℝ) + 1 = S.card := by exact_mod_cast h1
  have h4 : (2 : ℝ) * G0.edgeFinset.card ≤ S.card := by exact_mod_cast hE0
  linarith

/-- The Euclidean length of a nonzero integer displacement is at least one. -/
private theorem momentumNorm_integer_ge_one {a b : ℤ × ℤ} (h : a ≠ b) :
    1 ≤ momentumNorm (rgIntegerDisplacement (a - b)) := by
  have hne : a - b ≠ 0 := sub_ne_zero.mpr h
  have hz : (a - b).1 ≠ 0 ∨ (a - b).2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Prod.ext hcon.1 hcon.2)
  have hpos : 0 < (a - b).1 ^ 2 + (a - b).2 ^ 2 := by
    rcases hz with hz | hz
    · have := sq_pos_of_ne_zero hz
      nlinarith [sq_nonneg (a - b).2]
    · have := sq_pos_of_ne_zero hz
      nlinarith [sq_nonneg (a - b).1]
  have hq : (1 : ℝ) ≤ ((a - b).1 : ℝ) ^ 2 + ((a - b).2 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (a - b).1 ^ 2 + (a - b).2 ^ 2 := hpos
    exact_mod_cast this
  unfold momentumNorm rgIntegerDisplacement
  exact Real.one_le_sqrt.mpr hq

/-- The internal connecting length of an input is at least its number of edges minus one. -/
theorem vacuumInputConnectingLength_edges_sub_one_le (P : TorusFirstTreesPlanarInput) :
    (P.edges.card : ℝ) - 1 ≤ vacuumInputConnectingLength P := by
  rcases P with A | e
  swap
  · have : (TorusFirstTreesPlanarInput.edges (Sum.inr e)).card = 1 := by
      simp [TorusFirstTreesPlanarInput.edges]
    rw [this]
    simpa using vacuumInputConnectingLength_nonneg (Sum.inr e)
  · have hs : (TorusFirstTreesPlanarInput.support (Sum.inl A)).card =
        2 * (TorusFirstTreesPlanarInput.edges (Sum.inl A)).card := by
      rw [TorusFirstTreesPlanarInput.support, TorusFirstTreesPlanarInput.edges,
        rgPlanarPatternSupportFinset_card, rgPlanarPatternEdges_card]
    obtain ⟨hle, hT⟩ := vacuumInputConnectingTree_spec (Sum.inl A)
    have h := honeycomb_tree_weight_ge (TorusFirstTreesPlanarInput.support (Sum.inl A))
      (vacuumInputConnectingTree (Sum.inl A)) hle hT
      (fun e => e.lift ⟨fun x y =>
        momentumNorm (rgIntegerDisplacement (x.val.1 - y.val.1)), by
          intro x y
          simp only [rgIntegerDisplacement, momentumNorm, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
          congr 1
          ring⟩)
      (fun e => by
        induction e using Sym2.inductionOn
        exact momentumNorm_nonneg _)
      (fun x y hxy => momentumNorm_integer_ge_one hxy)
    have h' : ((TorusFirstTreesPlanarInput.support (Sum.inl A)).card : ℝ) / 2 - 1 ≤
        vacuumInputConnectingLength (Sum.inl A) := h
    rw [hs] at h'
    push_cast at h'
    linarith

end TiltedIsing.Impl.RG.Packet3

