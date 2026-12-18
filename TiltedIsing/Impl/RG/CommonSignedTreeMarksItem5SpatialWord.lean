-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialTour
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampler
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.Dedup
import Mathlib.Tactic

/-! # From a joint spatial walk to a spanning tree on the ordered word -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators List

private theorem walkCost_repeat_self {X : Type*} [PseudoMetricSpace X]
    (b : X) (n : ℕ) (l : List X) :
    item5SpatialWalkCost b (List.replicate n b ++ l) = item5SpatialWalkCost b l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [List.replicate_succ, List.cons_append, item5SpatialWalkCost,
      dist_self, Real.sqrt_zero, zero_add] using ih

private theorem walkCost_repeat {X : Type*} [PseudoMetricSpace X]
    (a b : X) (n : ℕ) (l : List X) :
    item5SpatialWalkCost a (List.replicate (n + 1) b ++ l) =
      Real.sqrt (dist a b) + item5SpatialWalkCost b l := by
  rw [List.replicate_succ, List.cons_append, item5SpatialWalkCost, walkCost_repeat_self]

private theorem walkCost_repeated_blocks {I X : Type*} [PseudoMetricSpace X]
    (f : I → X) (a : X) (l : List X) (fiber : X → List I)
    (h : ∀ b ∈ l, ∃ n, (fiber b).map f = List.replicate (n + 1) b) :
    item5SpatialWalkCost a ((l.flatMap fiber).map f) = item5SpatialWalkCost a l := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨n, hn⟩ := h b List.mem_cons_self
    rw [List.flatMap_cons, List.map_append, hn, walkCost_repeat, item5SpatialWalkCost,
      ih b (fun c hc => h c (List.mem_cons_of_mem _ hc))]

private theorem walkCost_ordered_occurrences {I X : Type*} [Fintype I] [DecidableEq I]
    [PseudoMetricSpace X] (f : I → X) (a : X) (l : List X) (hl : ∀ i, f i ∈ l) :
    ∃ w : List I, w.Nodup ∧ (∀ i, i ∈ w) ∧
      item5SpatialWalkCost a (w.map f) ≤ item5SpatialWalkCost a l := by
  classical
  let fiber : X → List I := fun b => (Finset.univ.filter (fun i => f i = b)).toList
  let v := l.filter (fun b => decide (b ∈ Set.range f))
  let w := (v.flatMap fiber).dedup
  have hmem (i : I) : i ∈ w := by
    apply List.mem_dedup.mpr
    apply List.mem_flatMap.mpr
    exact ⟨f i, List.mem_filter.mpr ⟨hl i, by simp⟩, by simp [fiber]⟩
  refine ⟨w, List.nodup_dedup _, hmem, ?_⟩
  have hfiber (b : X) (hb : b ∈ v) : ∃ n, (fiber b).map f = List.replicate (n + 1) b := by
    obtain ⟨i, hi⟩ := of_decide_eq_true (List.mem_filter.mp hb).2
    have him : i ∈ fiber b := by simp [fiber, hi]
    have hm : ((fiber b).map f).length ≠ 0 := by
      rw [List.length_map]
      exact (List.length_pos_of_mem him).ne'
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine ⟨n, ?_⟩
    change ((fiber b).map f).length = n + 1 at hn
    rw [← hn]
    apply List.eq_replicate_of_mem
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    simpa [fiber] using hj
  calc
    _ ≤ item5SpatialWalkCost a ((v.flatMap fiber).map f) :=
      item5SpatialWalkCost_sublist ((List.dedup_sublist _).map f) a
    _ = item5SpatialWalkCost a v := walkCost_repeated_blocks f a v fiber hfiber
    _ ≤ _ := item5SpatialWalkCost_sublist List.filter_sublist a

private theorem walkCost_chain {X : Type*} [PseudoMetricSpace X] {r : ℕ}
    (a : X) (f : Fin (r + 1) → X) :
    item5SpatialWalkCost a (List.ofFn f) =
      Real.sqrt (dist a (f 0)) + ∑ i : Fin r, Real.sqrt (dist (f i.castSucc) (f i.succ)) := by
  induction r generalizing a with
  | zero => simp [List.ofFn_succ, item5SpatialWalkCost]
  | succ r ih =>
    rw [List.ofFn_succ, item5SpatialWalkCost, ih, Fin.sum_univ_succ]
    rfl

private theorem pathTreeCost {r : ℕ} (s : ℝ) (x : Fin (r + 1) → ℤ × ℤ) :
    conditionalRGPositionTreeCost s x (SimpleGraph.pathGraph (r + 1)) =
      ∑ i : Fin r, conditionalRGScaledEdgeLength s (x i.castSucc) (x i.succ) := by
  classical
  have h (i j : Fin (r + 1)) :
      i < j ∧ (SimpleGraph.pathGraph (r + 1)).Adj i j ↔ i.val + 1 = j.val := by
    simp only [SimpleGraph.pathGraph_adj, Fin.lt_def]
    omega
  unfold conditionalRGPositionTreeCost
  simp only [h]
  rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [← add_zero (∑ i : Fin r, conditionalRGScaledEdgeLength s (x i.castSucc) (x i.succ))]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i.succ]
    · simp
    · intro j _ hj
      have hne : i.val + 1 ≠ j.val := fun he => hj (Fin.ext he.symm)
      simp [hne]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hj := j.isLt
    simp only [Fin.val_last]
    rw [ite_eq_right (by omega)]

private theorem positionTreeCost_path_map {r : ℕ} (s : ℝ) (x : Fin (r + 1) → ℤ × ℤ)
    (e : Equiv.Perm (Fin (r + 1))) :
    conditionalRGPositionTreeCost s x ((SimpleGraph.pathGraph (r + 1)).map e.toEmbedding) =
      conditionalRGPositionTreeCost s (x ∘ e) (SimpleGraph.pathGraph (r + 1)) := by
  classical
  let T := SimpleGraph.pathGraph (r + 1)
  rw [initialEndpoint_positionTreeCost_eq, initialEndpoint_positionTreeCost_eq]
  trans ∑ a ∈ T.edgeFinset.map e.toEmbedding.sym2Map, initialEndpoint_scaledSym2Cost s x a
  · apply Finset.sum_congr
    · ext a
      simp only [SimpleGraph.mem_edgeFinset, Finset.mem_map]
      change a ∈ (T.map e.toEmbedding).edgeSet ↔ _
      rw [SimpleGraph.edgeSet_map]
      rfl
    · intro a _
      rfl
  · rw [Finset.sum_map]
    apply Finset.sum_congr (by ext a; simp only [T, SimpleGraph.mem_edgeFinset])
    intro a _
    induction a using Sym2.inductionOn
    rfl

private theorem scaledEdge_le_two_wickEdge (s : ℝ) (hs : 0 ≤ s) (x y : ℤ × ℤ) :
    conditionalRGScaledEdgeLength s x y ≤
      2 * Real.sqrt (dist (s • rgIntegerDisplacement x) (s • rgIntegerDisplacement y)) := by
  have he : (((x.1 : ℝ) - y.1), ((x.2 : ℝ) - y.2)) = rgIntegerDisplacement (x - y) := by
    ext <;> simp [rgIntegerDisplacement]
  have hd : dist (s • rgIntegerDisplacement x) (s • rgIntegerDisplacement y) =
      s * ‖rgIntegerDisplacement (x - y)‖ := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hs, jetIntegerDisplacement_sub]
  rw [conditionalRGScaledEdgeLength, hd, he]
  have htwo : Real.sqrt 2 ≤ 4 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  calc
    _ ≤ Real.sqrt (4 * (s * ‖rgIntegerDisplacement (x - y)‖)) := by
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ s * (Real.sqrt 2 * ‖rgIntegerDisplacement (x - y)‖) :=
          mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hs
        _ ≤ s * (4 * ‖rgIntegerDisplacement (x - y)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (norm_nonneg _)) hs
        _ = _ := by ring
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]

private theorem positionTreeLength_le_walk {r : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (x : Fin (r + 1) → ℤ × ℤ) (a : ℝ × ℝ) (l : List (ℝ × ℝ))
    (hl : ∀ i, s • rgIntegerDisplacement (x i) ∈ l) :
    conditionalRGPositionTreeLength s x ≤ 2 * item5SpatialWalkCost a l := by
  classical
  let f := fun i => s • rgIntegerDisplacement (x i)
  obtain ⟨w, hw, hall, hcost⟩ := walkCost_ordered_occurrences f a l hl
  let E := List.Nodup.getEquivOfForallMemList w hw hall
  have hlen : w.length = r + 1 := by simpa using Fintype.card_congr E
  let e : Equiv.Perm (Fin (r + 1)) := (finCongr hlen.symm).trans E
  have he : List.ofFn e = w := by
    change List.ofFn (fun i : Fin (r + 1) => w.get (Fin.cast hlen.symm i)) = w
    rw [← List.ofFn_congr hlen, List.ofFn_get]
  have hf : List.ofFn (f ∘ e) = w.map f := by
    rw [← List.map_ofFn, he]
  have hwalk : (∑ i : Fin r, Real.sqrt (dist (f (e i.castSucc)) (f (e i.succ)))) ≤
      item5SpatialWalkCost a l := by
    rw [← hf, walkCost_chain] at hcost
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hcost
  let T := (SimpleGraph.pathGraph (r + 1)).map e.toEmbedding
  have hT : T.IsTree := (SimpleGraph.Iso.map e _).isTree_iff.mp (SimpleGraph.isTree_pathGraph_add_one r)
  calc
    _ ≤ conditionalRGPositionTreeCost s x T := initialEndpoint_positionTreeLength_le s x T hT
    _ = ∑ i : Fin r, conditionalRGScaledEdgeLength s (x (e i.castSucc)) (x (e i.succ)) := by
      rw [positionTreeCost_path_map s x e, pathTreeCost]
      rfl
    _ ≤ 2 * ∑ i : Fin r, Real.sqrt (dist (f (e i.castSucc)) (f (e i.succ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => scaledEdge_le_two_wickEdge s hs _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hwalk (by norm_num)

/-- The source norm's spanning tree is controlled by the connected cover with
a fixed spatial reserve. Shortcutting the cover walk preserves every ordered
occurrence, including repetitions at the same site. -/
theorem item5_jointPositionTreeLength_le_cover {n : ℕ} (hn : 0 < n)
    (s : ℝ) (hs : 0 < s) (x : Fin n → ℤ × ℤ) :
    conditionalRGPositionTreeLength s x ≤ 12 * wickSpatialLength (wickSpatialSites s x) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let S := wickSpatialSites s x
  let a := s • rgIntegerDisplacement (x 0)
  have hmem (i : Fin (r + 1)) : s • rgIntegerDisplacement (x i) ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hcosts : (wickSpatialCosts S).Nonempty := by
    have hex : ∃ c, WickSpatialNetwork S c := by
      induction S using Finset.induction_on with
      | empty => exact ⟨_, .block ∅ (by simp)⟩
      | @insert b U hb ih =>
        obtain ⟨u, hu⟩ := ih
        by_cases hU : U.Nonempty
        · obtain ⟨c, hc⟩ := hU
          have he : U ∪ {c, b} = insert b U := by
            ext z
            simp
            grind
          rw [← he]
          exact ⟨_, .join ⟨c, by simp [hc]⟩ hu (.block _ ((Finset.card_insert_le _ _).trans (by simp)))⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hU]
          exact ⟨_, .block _ (by simp)⟩
    obtain ⟨c, hc⟩ := hex
    exact ⟨c, S, Finset.Subset.rfl, hc⟩
  rw [mul_comm (12 : ℝ), ← div_le_iff₀ (by norm_num : (0 : ℝ) < 12)]
  apply le_csInf hcosts
  rintro c ⟨U, hSU, hU⟩
  obtain ⟨l, _, hl, ht⟩ := hU.exists_closedWalk (hSU (hmem 0))
  have hnon := item5SpatialWalkCost_nonneg a l
  have h := positionTreeLength_le_walk s hs.le x a l (fun i => hl _ (hSU (hmem i)))
  linarith

end TiltedIsing.Impl.RG.Packet3
