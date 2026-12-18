-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveWords
import Mathlib.Tactic

/-! # The two contributing child degrees for a two-pair printed contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem contour_unaryFastChildren_symbol_sum
    (j : ℕ) (z : ℝ) (P : TreeWords) (d : ℕ)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren j z (fun _ : Fin 1 => P)).symbol d γ k =
      (P.map (fun M => (contractFastWords j z (fun _ : Fin 1 => M)).symbol d γ k)).sum := by
  classical
  have h : (contractFastChildren j z (fun _ : Fin 1 => P)).symbol d γ k =
      ∑ t : Fin 1 → Fin P.length,
        (contractFastWords j z (fun i => P.get (t i))).symbol d γ k := by
    simp only [TreeWords.symbol, contractFastChildren, list_sum_map_flatMap, Finset.sum_map_toList]
  rw [h]
  let E : (Fin 1 → Fin P.length) ≃ Fin P.length :=
    ⟨fun f => f 0, fun i _ => i, fun f => funext fun i => by rw [Fin.eq_zero i], fun _ => rfl⟩
  rw [← E.symm.sum_comp]
  let F (M : WeightedWord) := (contractFastWords j z (fun _ : Fin 1 => M)).symbol d γ k
  change ∑ i : Fin P.length, F (P.get i) = (P.map F).sum
  exact (P.sumWords_eq_sum_get F).symm

private theorem contour_unaryFastChildren_symbol_filter
    (j : ℕ) (z : ℝ) (P : TreeWords) (d : ℕ) (h : ∀ M ∈ P, M.1 ≤ d + 1)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren j z (fun _ : Fin 1 => P)).symbol d γ k =
      (contractFastChildren j z
        (fun _ : Fin 1 => P.filter (fun M => M.1 == d + 1))).symbol d γ k := by
  simp only [contour_unaryFastChildren_symbol_sum]
  induction P with
  | nil => rfl
  | cons M P ih =>
    have hM := h M (by simp)
    have hP (N : WeightedWord) (hN : N ∈ P) := h N (List.mem_cons_of_mem _ hN)
    specialize ih hP
    by_cases hd : M.1 = d + 1
    · simp only [List.filter_cons, hd, beq_self_eq_true, ite_true, List.map_cons,
        List.sum_cons, ih]
    · have hz := contourFastSymbol_eq_zero_of_smallWord j z (fun _ : Fin 1 => M) d
        (by omega) γ k
      simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hd, Bool.false_eq_true, ite_false,
        List.map_cons, List.sum_cons, hz, zero_add, ih]

private theorem contour_prepare_filter_degree (P : TreeWords) (z : ℝ) (d : ℕ) :
    (P.flatMap (prepareWord z)).filter (fun M => M.1 == d) =
      (P.filter (fun M => M.1 == d)).flatMap (prepareWord z) := by
  induction P with
  | nil => rfl
  | cons M P ih =>
    simp only [List.flatMap_cons, List.filter_append, ih]
    by_cases hm : M.1 = d
    · rw [List.filter_cons_of_pos (p := fun N : WeightedWord => N.1 == d) (beq_iff_eq.mpr hm), List.flatMap_cons]
      congr 1
      apply List.filter_eq_self.mpr
      intro N hN
      exact beq_iff_eq.mpr ((prepareWord_mem_degree hN).trans hm)
    · rw [List.filter_cons, beq_eq_false_iff_ne.mpr hm, ite_eq_right Bool.false_ne_true]
      have hz : (prepareWord z M).filter (fun N => N.1 == d) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro N hN
        exact fun hd => hm ((prepareWord_mem_degree hN).symm.trans (beq_iff_eq.mp hd))
      rw [hz, List.nil_append]

/-- Two pairs below the bare cap, the actual shell-one fast symbol splits
into the original word contracted at shell one and the top one-pair
words prepared and contracted at shell one. The latter preparation retains
the signed quartic remainder when its incoming degree is four. -/
theorem preparedInheritedContour_fastSymbol_twoPair_split
    (a w z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let M : WeightedWord :=
      ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    (preparedInheritedUnaryFastWords a s τ p).symbol d γ k =
      (contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ k +
      (contractFastChildren 1 z
        (fun _ : Fin 1 => (P.filter (fun N => N.1 == d + 1)).flatMap (prepareWord z))).symbol d γ k := by
  intro τ s M P
  have hp : τ.words a 0 (s ∘ Fin.castSucc) 0 p = e.words a 0 ++ P := by
    have hs : s ∘ Fin.castSucc = fun _ : Fin 1 => (bareCoordinate a, 0) := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [hs]
    dsimp only [τ]
    rw [ShellTree.words]
    change contractChildren 0 0 (Fin.cases (e.words a 0)
      (fun i : Fin 0 => e.words a (0 + (p.2 i).1))) = _
    have hC : Fin.cases (e.words a 0) (fun i : Fin 0 => e.words a (0 + (p.2 i).1)) =
        fun _ : Fin 1 => e.words a 0 := by
      funext i
      rw [Fin.eq_zero i]
      rfl
    rw [hC]
    rfl
  have hprep : preparedInheritedUnaryWords a s τ p = M :: P.flatMap (prepareWord z) := by
    change (τ.words a 0 (s ∘ Fin.castSucc) 0 p).flatMap (prepareWord z) = _
    rw [hp, List.flatMap_append, contourWords_high_prepare a z e (by omega)]
    rfl
  have htail (N : WeightedWord) (hn : N ∈ P.flatMap (prepareWord z)) : N.1 ≤ d + 1 := by
    obtain ⟨T, ht, hN⟩ := List.mem_flatMap.mp hn
    unfold P contractFastChildren at ht
    obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp ht
    have H := contractFastWord_unary_degree_lt 0 0 _ hl
    have hD : (((fun _ : Fin 1 => e.words a 0) 0).get (l 0)).1 = e.degree := by
      have hh := List.get_mem ((fun _ : Fin 1 => e.words a 0) 0) (l 0)
      exact congrArg Sigma.fst (List.mem_singleton.mp hh)
    rw [hD] at H
    rw [prepareWord_mem_degree hN]
    omega
  change (contractFastChildren 1 z (fun _ : Fin 1 => preparedInheritedUnaryWords a s τ p)).symbol
    d γ k = _
  rw [hprep, contour_unaryFastChildren_symbol_sum, List.map_cons, List.sum_cons,
    ← contour_unaryFastChildren_symbol_sum,
    contour_unaryFastChildren_symbol_filter 1 z _ d htail γ k, contour_prepare_filter_degree]

end TiltedIsing.Impl.Reference.GMT17Printed
