-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourWords
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveWords
import Mathlib.Tactic

import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairWords

/-! # All intermediate degrees of an inherited contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem contour_unaryFastChildren_symbol_sum_degrees
    (j : ℕ) (z : ℝ) (P : TreeWords) (d : ℕ) (I : Finset ℕ)
    (h : ∀ M ∈ P, d < M.1 → M.1 ∈ I)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren j z (fun _ : Fin 1 => P)).symbol d γ k =
      ∑ m ∈ I, (contractFastChildren j z
        (fun _ : Fin 1 => P.filter (fun M => M.1 == m))).symbol d γ k := by
  classical
  simp only [contour_unaryFastChildren_symbol_sum]
  let F (M : WeightedWord) := (contractFastWords j z (fun _ : Fin 1 => M)).symbol d γ k
  induction P with
  | nil => simp
  | cons M P ih =>
    have hP (W : WeightedWord) (hW : W ∈ P) := h W (List.mem_cons_of_mem _ hW)
    specialize ih hP
    let A (m : ℕ) := ((P.filter (fun W => W.1 == m)).map F).sum
    have hstep (m : ℕ) :
        ((((M :: P).filter (fun W => W.1 == m)).map F).sum) =
          (if M.1 = m then F M else 0) + A m := by
      by_cases hm : M.1 = m
      · simp only [List.filter_cons, hm, beq_self_eq_true, ite_true, List.map_cons, List.sum_cons, A]
      · simp only [List.filter_cons, beq_eq_false_iff_ne.mpr hm, Bool.false_eq_true, ite_false,
          hm, zero_add, A]
    change F M + (P.map F).sum =
      ∑ m ∈ I, ((((M :: P).filter (fun W => W.1 == m)).map F).sum)
    simp_rw [hstep]
    rw [Finset.sum_add_distrib]
    change F M + (P.map F).sum = (∑ m ∈ I, if M.1 = m then F M else 0) + ∑ m ∈ I, A m
    rw [show (P.map F).sum = ∑ m ∈ I, A m from ih]
    apply congrArg (· + ∑ m ∈ I, A m)
    by_cases hM : M.1 ∈ I
    · rw [Finset.sum_eq_single_of_mem M.1 hM (fun m _ hm => if_neg (Ne.symm hm)), if_pos rfl]
    · have hz : F M = 0 := contourFastSymbol_eq_zero_of_smallWord j z (fun _ : Fin 1 => M) d
        (by by_contra! hm; exact hM (h M (by simp) hm)) γ k
      simp only [hz, ite_self, Finset.sum_const_zero]

/-- The shell-one fast symbol of an inherited contour splits into the
bare carry contracted at shell one and the prepared top words at every
strictly intermediate degree. The sum keeps the actual prepared words. -/
theorem preparedInheritedContour_fastSymbol_split_degrees
    (a w z : ℝ) (e : BareEndpoint) (d : ℕ) (he : 1 < e.degree)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let M : WeightedWord :=
      ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    (preparedInheritedUnaryFastWords a s τ p).symbol d γ k =
      (contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ k +
      ∑ m ∈ Finset.Ioo d e.degree, (contractFastChildren 1 z
        (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))).symbol d γ k := by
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
  have htail (N : WeightedWord) (hn : N ∈ P.flatMap (prepareWord z)) : N.1 < e.degree := by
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
    contour_unaryFastChildren_symbol_sum_degrees 1 z _ d _
      (fun N hN hd => Finset.mem_Ioo.mpr ⟨hd, htail N hN⟩) γ k]
  simp only [contour_prepare_filter_degree]

end TiltedIsing.Impl.Reference.GMT17Printed
