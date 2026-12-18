-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesWeightedHistories
public import TiltedIsing.Impl.RG.FirstTreesContractionCoverage
import Mathlib.Tactic

/-! # Covering plans from the actual compatible contractions

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The graph keeps original occurrence labels, so repeated
physical sites do not identify vertices from different input words.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Edges selected by the successive distinct endpoint deletions, mapped
back to the original occurrence carrier (Step 5 of the proof of Proposition 5.12 [`st:first-trees`]). -/
def firstTreeHistoryEdges {A : Type*} : {r q : ℕ} →
    (Fin q → A) → (Fin q → A) → ContractionHistory q r → List (Sym2 A)
  | 0, _, _, _, _ => []
  | _+1, 0, _, _, h => nomatch h
  | _+1, _+1, black, white, (i,j,h) => s(black i,white j) ::
      firstTreeHistoryEdges (black ∘ i.succAbove) (white ∘ j.succAbove) h

theorem firstTreeHistoryEdges_cost {A : Type*} {q r : ℕ}
    (black white : Fin q → A) (f : A → FieldOccurrence) (h : ContractionHistory q r) :
    ((firstTreeHistoryEdges black white h).map (firstTreeMappedEdgeCost f)).sum =
      firstTreeHistoryCost (f ∘ black) (f ∘ white) h := by
  induction r generalizing q with
  | zero => rfl
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i,j,h⟩
      simp only [firstTreeHistoryEdges,List.map_cons,List.sum_cons,ih,
        firstTreeHistoryCost,Function.comp_def,firstTreeMappedEdgeCost,Sym2.lift_mk]

/-- Compatibility supplies an actual original-slot endpoint pair for
every edge of the prescribed tree, before occurrence distinctness is
relaxed. -/
theorem firstTreeHistoryEdges_covers {V A : Type*} [LinearOrder V]
    (es : List (ForestPair V)) {q : ℕ} (b w : Fin q → V)
    (black white : Fin q → A) (h : ContractionHistory q es.length)
    (hc : ContractionHistoryCompatible es b w h) :
    ∀ e ∈ es, ∃ i j, s(b i,w j) = s(e.1.1,e.1.2) ∧
      s(black i,white j) ∈ firstTreeHistoryEdges black white h := by
  induction es generalizing q with
  | nil => simp
  | cons e es ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i,j,h⟩
      obtain ⟨hij,hh⟩ := hc
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨i,j,hij,List.mem_cons_self⟩
      · obtain ⟨u,v,huv,hm⟩ := ih (b ∘ i.succAbove) (w ∘ j.succAbove)
          (black ∘ i.succAbove) (white ∘ j.succAbove) h hh a ha
        exact ⟨i.succAbove u,j.succAbove v,huv,List.mem_cons_of_mem _ hm⟩

/-- A finite list of actual contraction edges, retaining repetitions
in the cost list and discarding only loops in its simple graph. -/
noncomputable def firstTreeHistoryGraph {A : Type*} (edges : List (Sym2 A)) : SimpleGraph A where
  Adj x y := x ≠ y ∧ s(x,y) ∈ edges
  symm := ⟨by intro x y h; exact ⟨h.1.symm,by simpa only [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

private theorem sum_toFinset_le {A : Type*} [DecidableEq A]
    (l : List A) (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x ∈ l.toFinset, f x) ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : x ∈ l.toFinset
    · simpa only [List.toFinset_cons,Finset.insert_eq_of_mem hx,List.map_cons,List.sum_cons]
        using ih.trans (le_add_of_nonneg_left (hf x))
    · simpa only [List.toFinset_cons,Finset.sum_insert hx,List.map_cons,List.sum_cons]
        using add_le_add (le_refl (f x)) ih

/-- Identifying repeated or loop contraction edges can only reduce the
nonnegative graph cost; the history still pays each contraction once. -/
theorem firstTreeHistoryGraph_cost_le {A : Type*} [Fintype A] {q r : ℕ}
    (black white : Fin q → A) (f : A → FieldOccurrence) (h : ContractionHistory q r) :
    (∑ e ∈ (firstTreeHistoryGraph (firstTreeHistoryEdges black white h)).edgeFinset,
      firstTreeMappedEdgeCost f e) ≤ firstTreeHistoryCost (f ∘ black) (f ∘ white) h := by
  have hsub : (firstTreeHistoryGraph (firstTreeHistoryEdges black white h)).edgeFinset ⊆
      (firstTreeHistoryEdges black white h).toFinset := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy : (firstTreeHistoryGraph (firstTreeHistoryEdges black white h)).Adj x y :=
        SimpleGraph.mem_edgeFinset.mp he
      exact List.mem_toFinset.mpr hxy.2
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun e _ _ => firstTreeMappedEdgeCost_nonneg f e)).trans
      ((sum_toFinset_le _ _ (firstTreeMappedEdgeCost_nonneg f)).trans_eq
        (firstTreeHistoryEdges_cost black white f h))

/-- Joining internally connected input blocks by a compatible history
of a connected tree constructs a covering traversal, whose budget is
the internal support cost plus exactly the actual contraction cost. -/
theorem firstTreeHistory_exists_covering_plan
    {A V : Type*} [Fintype A] [Nonempty A] [LinearOrder V]
    (block : A → V) (inputs : SimpleGraph A) (T : SimpleGraph V)
    (hT : T.Connected)
    (hinput : ∀ x y, block x = block y → inputs.Reachable x y)
    (es : List (ForestPair V))
    (hes : ∀ i j, T.Adj i j → ∃ e ∈ es, s(i,j) = s(e.1.1,e.1.2))
    {q : ℕ} (b w : Fin q → V) (black white : Fin q → A)
    (hb : ∀ i, block (black i) = b i) (hw : ∀ j, block (white j) = w j)
    (h : ContractionHistory q es.length) (hc : ContractionHistoryCompatible es b w h)
    (f : A → FieldOccurrence) (root : A) :
    ∃ p : FirstTreeTraversalPlan,
      p.root = f root ∧ p.support = Finset.univ.image f ∧
      p.cost ≤ (∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost f e) +
        firstTreeHistoryCost (f ∘ black) (f ∘ white) h := by
  let H := firstTreeHistoryGraph (firstTreeHistoryEdges black white h)
  have hedge : ∀ i j, T.Adj i j → ∃ x y,
      block x = i ∧ block y = j ∧ H.Adj x y := by
    intro i j hij
    obtain ⟨e,he,heij⟩ := hes i j hij
    obtain ⟨u,v,huv,hmem⟩ := firstTreeHistoryEdges_covers es b w black white h hc e he
    rcases Sym2.eq_iff.mp (huv.trans heij.symm) with heq | heq
    · refine ⟨black u,white v,(hb u).trans heq.1,(hw v).trans heq.2,?_,hmem⟩
      intro hxy
      exact hij.ne (heq.1.symm.trans ((hb u).symm.trans
        ((congrArg block hxy).trans ((hw v).trans heq.2))))
    · refine ⟨white v,black u,(hw v).trans heq.2,(hb u).trans heq.1,?_,?_⟩
      · intro hxy
        exact hij.ne (heq.2.symm.trans ((hw v).symm.trans
          ((congrArg block hxy).trans ((hb u).trans heq.1))))
      · simpa only [Sym2.eq_swap] using hmem
  have hG := firstTreeContractionGraph_connected block inputs H T hT hinput hedge
  obtain ⟨p,hpr,hps,hpc⟩ := firstTreeWeightedSupport_exists_plan (inputs ⊔ H) hG f root
  refine ⟨p,hpr,hps,hpc.trans ?_⟩
  have hunion : (∑ e ∈ (inputs ⊔ H).edgeFinset, firstTreeMappedEdgeCost f e) ≤
      (∑ e ∈ inputs.edgeFinset, firstTreeMappedEdgeCost f e) +
        ∑ e ∈ H.edgeFinset, firstTreeMappedEdgeCost f e := by
    rw [SimpleGraph.edgeFinset_sup,← Finset.sum_union_inter]
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg (fun e _ => firstTreeMappedEdgeCost_nonneg f e))
  convert hunion.trans (add_le_add le_rfl (firstTreeHistoryGraph_cost_le black white f h)) using 1
  congr 2
  exact Subsingleton.elim _ _

end TiltedIsing.Impl.RG
