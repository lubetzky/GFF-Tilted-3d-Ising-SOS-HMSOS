-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourOnePair
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareHighest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondSinglePlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondTopChildTranslation
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import Mathlib.Tactic

/-! # The original input word in the first inherited fast contour sector -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem contourWords_high_prepare (a z : ℝ) (e : BareEndpoint) (he : 2 ≤ e.degree) :
    (e.words a 0).flatMap (prepareWord z) =
      [⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩] := by
  rcases e with _ | ⟨b, m⟩
  · change 2 ≤ 1 at he
    omega
  · simp [BareEndpoint.words, BareEndpoint.degree, prepareWord]

private theorem contourFastSymbol_eq_zero_of_smallWord
    (j : ℕ) (z : ℝ) (M : Fin 1 → WeightedWord) (d : ℕ) (hd : (M 0).1 ≤ d)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastWords j z M).symbol d γ k = 0 := by
  unfold TreeWords.symbol
  refine List.sum_eq_zero fun u hu => ?_
  obtain ⟨N, hN, rfl⟩ := List.mem_map.mp hu
  have h := contractFastWord_unary_degree_lt j z M hN
  exact dite_eq_right (by omega : N.1 ≠ d)

private theorem contourFastChildren_symbol_cons
    (j : ℕ) (z : ℝ) (M : WeightedWord) (P : TreeWords)
    (d : ℕ) (hd : ∀ N ∈ P, N.1 ≤ d)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (contractFastChildren j z (fun _ : Fin 1 => M :: P)).symbol d γ k =
      (contractFastWords j z (fun _ : Fin 1 => M)).symbol d γ k := by
  classical
  let Q := M :: P
  have h : (contractFastChildren j z (fun _ : Fin 1 => Q)).symbol d γ k =
      ∑ t : Fin 1 → Fin Q.length,
        (contractFastWords j z (fun i => Q.get (t i))).symbol d γ k := by
    simp only [TreeWords.symbol, contractFastChildren, list_sum_map_flatMap, Finset.sum_map_toList]
  rw [h]
  let E : (Fin 1 → Fin Q.length) ≃ Fin Q.length :=
    ⟨fun f => f 0, fun i _ => i, fun f => funext fun i => by rw [Fin.eq_zero i], fun _ => rfl⟩
  rw [← E.symm.sum_comp]
  let F (i : Fin Q.length) :=
    (contractFastWords j z (fun _ : Fin 1 => Q.get i)).symbol d γ k
  change ∑ i : Fin Q.length, F i = _
  let zeroIndex : Fin Q.length := ⟨0, by simp [Q]⟩
  rw [Finset.sum_eq_single zeroIndex]
  · rfl
  · intro i _ hi
    have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hv
    let v : Fin P.length := ⟨u, by have H := i.isLt; simp only [Q, List.length_cons] at H; omega⟩
    have hcast : i = v.succ := Fin.ext hu
    have hget : Q.get i = P.get v := by rw [hcast]; rfl
    apply contourFastSymbol_eq_zero_of_smallWord
    rw [hget]
    exact hd _ (List.get_mem _ _)
  · simp

/-- One pair below the incoming valence of a shell-one inherited contour,
the printed fast symbol uses only the original bare word, with the
field division at its full incoming valence. -/
theorem preparedInheritedContour_fastSymbol_onePair
    (a w z : ℝ) (e : BareEndpoint) (he : 2 ≤ e.degree) (d : ℕ) (hd : d + 1 = e.degree)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let τ : ShellTree 0 := ⟨0, fun _ => e⟩
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let M : WeightedWord :=
      ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
    (preparedInheritedUnaryFastWords a s τ p).symbol d γ k =
      (contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ k := by
  intro τ s M
  let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
  have hs : s ∘ Fin.castSucc = fun _ : Fin 1 => (bareCoordinate a, 0) := by
    funext i
    rw [Fin.eq_zero i]
    rfl
  have hp : τ.words a 0 (s ∘ Fin.castSucc) 0 p = e.words a 0 ++ P := by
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
    rw [hp, List.flatMap_append, contourWords_high_prepare a z e he]
    rfl
  unfold preparedInheritedUnaryFastWords
  have htail (N : WeightedWord) (hn : N ∈ P.flatMap (prepareWord z)) : N.1 ≤ d := by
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
  rw [hprep]
  exact contourFastChildren_symbol_cons 1 z M _ d htail γ k

end TiltedIsing.Impl.Reference.GMT17Printed
