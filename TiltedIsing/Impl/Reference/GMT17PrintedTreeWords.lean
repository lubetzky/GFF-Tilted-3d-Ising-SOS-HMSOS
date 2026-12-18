-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeIndex
public import TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedTrees
public import TiltedIsing.External.Defs.GMT17PrintedTreeWords
public import TiltedIsing.External.Defs.GMT17PrintedBareFieldAt
public import TiltedIsing.External.Defs.GMT17PrintedBareEndpointWords
public import TiltedIsing.External.Defs.GMT17PrintedLocalWord
public import TiltedIsing.External.Defs.GMT17PrintedRemainderAt
public import TiltedIsing.External.Defs.GMT17PrintedPrepareWord
public import TiltedIsing.External.Defs.GMT17PrintedContractFastWords
public import TiltedIsing.External.Defs.GMT17PrintedContractFastChildren
public import TiltedIsing.External.Defs.GMT17PrintedContractChildren
import Mathlib.Tactic

/-! # Signed finite operations at a GN tree vertex

The monomial list collects all degrees and all external choices at a fixed
placement of the endpoints. A field difference is bilinear on a fast line
and is a single row of the exterior test determinant on a slow leg.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped BigOperators

/-- A finite group with zero interaction weights. -/
def TreeWords.ZeroWeights (P : TreeWords) : Prop := ∀ M ∈ P, M.2.weight = 0

theorem BareEndpoint.words_zeroWeights (e : BareEndpoint) (x : Position) :
    (e.words 0 x).ZeroWeights := by
  intro M h
  obtain rfl := List.mem_singleton.mp h
  exact e.activity_zero

theorem localWord_zeroWeights (x : Position) : (localWord 0 x).ZeroWeights := by
  intro M h
  obtain rfl := List.mem_singleton.mp h
  simp

private theorem remainderAt_zeroWeights (d : ℕ) (w : Fin (2 * (d + 1)) → Leg) :
    (remainderAt d 0 w).ZeroWeights := by
  intro M h
  match d with
  | 0 =>
    obtain rfl := List.mem_singleton.mp h
    rfl
  | 1 =>
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    rfl
  | d + 2 =>
    obtain rfl := List.mem_singleton.mp h
    rfl

theorem prepareWord_zeroWeights (z : ℝ) (M : Σ d : ℕ, PlaneGroupedMonomial d)
    (hM : M.2.weight = 0) : (prepareWord z M).ZeroWeights := by
  obtain ⟨d, M⟩ := M
  change M.weight = 0 at hM
  rcases d with _ | _ | d
  · intro N h
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    exact remainderAt_zeroWeights 0 w N (by simpa only [hM, mul_zero, zero_mul] using hw)
  · intro N h
    obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp h
    exact remainderAt_zeroWeights 1 w N (by simpa only [hM, mul_zero, zero_mul] using hw)
  · intro N h
    obtain rfl := List.mem_singleton.mp h
    simp [hM]

theorem TreeWords.ZeroWeights.prepare {P : TreeWords} (h : P.ZeroWeights) (z : ℝ) :
    TreeWords.ZeroWeights (P.flatMap (prepareWord z)) := by
  intro M hM
  obtain ⟨N, hN, hm⟩ := List.mem_flatMap.mp hM
  exact prepareWord_zeroWeights z N (h N hN) M hm

private theorem contractFastWords_zeroWeights (j : ℕ) (z : ℝ) {s : ℕ}
    (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)) (hM : (M 0).2.weight = 0) :
    (contractFastWords j z M).ZeroWeights := by
  classical
  intro N h
  unfold contractFastWords at h
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hd
  dsimp only at he
  split at he
  · cases he
  · obtain rfl := Option.some.inj he
    rw [Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (s + 1))) hM, mul_zero]

private theorem contractFastChildren_zeroWeights (j : ℕ) (z : ℝ) {s : ℕ}
    (P : Fin (s + 1) → TreeWords) (h : (P 0).ZeroWeights) :
    (contractFastChildren j z P).ZeroWeights := by
  intro M hM
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hM
  exact contractFastWords_zeroWeights j z _ (h _ (List.get_mem _ _)) M hk

theorem contractChildren_zeroWeights (j : ℕ) (z : ℝ) {s : ℕ}
    (P : Fin (s + 1) → TreeWords) (h : (P 0).ZeroWeights) :
    (contractChildren j z P).ZeroWeights := by
  intro M hM
  rcases List.mem_append.mp hM with hc | hf
  · by_cases hs : s = 0
    · exact h M (by simpa only [ite_eq_left hs] using hc)
    · simp [hs] at hc
  · exact contractFastChildren_zeroWeights j z P h M hf

end TiltedIsing.Impl.Reference.GMT17Printed
