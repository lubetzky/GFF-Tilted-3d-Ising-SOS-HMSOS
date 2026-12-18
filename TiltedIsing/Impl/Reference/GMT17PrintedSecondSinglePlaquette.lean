-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTreeValue
import TiltedIsing.Impl.Reference.GMT17PrintedRecursiveWords
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSelectedWick
import Mathlib.Tactic

/-! # The inherited one-plaquette sector at the second quartic readout -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem quarticRemainderWords_symbol_zero (v : Fin 4 → Leg) (r : Fin 3)
    (c : Fin 4 → Fin 4) :
    wordSymbol (quarticRemainderWords v r) c (fun _ => 0) = 0 := by
  have hrow (i t : Fin 4) :
      fieldSymbol (c t) 0 (planeFieldAt (v i) -
        planeFieldAt ((v 0).1, (v i).2)) = 0 := by
    rw [map_sub]
    simp [fieldSymbol, planeFieldAt, Finsupp.linearCombination, positionCharacter]
  unfold wordSymbol
  fin_cases r
  · apply Matrix.det_eq_zero_of_row_eq_zero 3
    intro t
    simpa [quarticRemainderWords] using hrow 3 t
  · apply Matrix.det_eq_zero_of_row_eq_zero 2
    intro t
    simpa [quarticRemainderWords] using hrow 2 t
  · apply Matrix.det_eq_zero_of_row_eq_zero 1
    intro t
    simpa [quarticRemainderWords] using hrow 1 t

private theorem TreeWords.quarticSymbol_zero_of_words (P : TreeWords) (c : Fin 4 → Fin 4)
    (h : ∀ M ∈ P, ∀ he : M.1 = 1, wordSymbol (Eq.ndrec (motive := fun d => Fin (2 * (d + 1)) → PlaneField) M.2.field he)
      c (fun _ => 0) = 0) :
    P.symbol 1 c (fun _ => 0) = 0 := by
  classical
  induction P with
  | nil => rfl
  | cons M P ih =>
    unfold TreeWords.symbol at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun N hN => h N (List.mem_cons_of_mem _ hN)), add_zero]
    split
    · rename_i he
      rw [h M List.mem_cons_self he, mul_zero]
    · rfl

private theorem prepareWord_quartic_word_symbol_zero {z : ℝ} {M N : WeightedWord}
    (hN : N ∈ prepareWord z M) (he : N.1 = 1) (c : Fin 4 → Fin 4) :
    wordSymbol (Eq.ndrec (motive := fun d => Fin (2 * (d + 1)) → PlaneField) N.2.field he)
      c (fun _ => 0) = 0 := by
  obtain ⟨d, V⟩ := M
  have hd : d = 1 := (prepareWord_mem_degree hN).symm.trans he
  subst d
  rw [prepareWord] at hN
  obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hN
  rw [remainderAt] at hv
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hv
  exact quarticRemainderWords_symbol_zero v r c

private theorem contractFastWord_unary_degree_lt (j : ℕ) (z : ℝ)
    (M : Fin 1 → WeightedWord) {N : WeightedWord} (h : N ∈ contractFastWords j z M) :
    N.1 < (M 0).1 := by
  classical
  unfold contractFastWords at h
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp h
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hd
  dsimp only at he
  split at he
  · cases he
  · rename_i hf
    obtain rfl := Option.some.inj he
    let D : PlaneWickDatum 1 d.val := ⟨fun i => (M i).1, e, fun _ => (0, 0)⟩
    have hpos : 0 < (planeInternalSlots D).length := Nat.pos_of_ne_zero fun h0 =>
      hf (List.isEmpty_iff_length_eq_zero.mpr h0)
    have hlen := (planeSlots_perm_selected D).length_eq
    simp only [List.length_append, List.length_ofFn] at hlen
    have hval : (planeSlots D.degree).length = 2 * ((M 0).1 + 1) := by
      simp [planeSlots, List.finRange_succ, D]
    rw [hval] at hlen
    change d.val < (M 0).1
    omega

/-- No inherited unary input with at most four legs contributes to the
constant quartic after preparation. Its four-leg carry has a vanishing
remainder at zero momentum, and each nonempty fast complement lowers
its degree. This includes the bare single-plaquette sector at shell one. -/
theorem unaryPrepared_quarticSymbol_zero_of_valence_le (j : ℕ) (z : ℝ) (P : TreeWords)
    (hP : ∀ M ∈ P, M.1 ≤ 1) (c : Fin 4 → Fin 4) :
    (contractChildren j z (s := 0) (fun _ => P.flatMap (prepareWord z))).symbol
      1 c (fun _ => 0) = 0 := by
  apply TreeWords.quarticSymbol_zero_of_words
  intro N hN he
  simp only [contractChildren, ite_true, List.mem_append] at hN
  rcases hN with hslow | hfast
  · obtain ⟨M, _, hM⟩ := List.mem_flatMap.mp hslow
    exact prepareWord_quartic_word_symbol_zero hM he c
  · unfold contractFastChildren at hfast
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hfast
    have hl := contractFastWord_unary_degree_lt j z _ hk
    obtain ⟨M, hm, hp⟩ := List.mem_flatMap.mp (List.get_mem _ (k 0))
    have hd := prepareWord_mem_degree hp
    have hM := hP M hm
    exact False.elim (by omega)

/-- The signed inherited one-plaquette tree gives zero in the second
constant quartic. The separate local endpoint of (6.47) therefore
supplies the constant carry in this one-endpoint sector. -/
theorem secondSinglePlaquette_quarticSymbol_zero (a : ℝ) (s : ShellHistory 1)
    (x : Position) (p : ShellTree.Positions 1 (Sum.inl (GN.bareEndpoint 1 .plaquette)))
    (c : Fin 4 → Fin 4) :
    (ShellTree.words a 1 s (Sum.inl (GN.bareEndpoint 1 .plaquette)) x p).symbol
      1 c (fun _ => 0) = 0 := by
  let τ := GN.bareEndpoint 1 .plaquette
  change (contractChildren 1 (s (Fin.last 1)).2 (s := 0) (fun _ =>
    (ShellTree.words a 0 (s ∘ Fin.castSucc) τ x p).flatMap
      (prepareWord (s (Fin.last 1)).2))).symbol 1 c (fun _ => 0) = 0
  apply unaryPrepared_quarticSymbol_zero_of_valence_le
  intro M hM
  have h := ShellTree.words_mem_valence_le a 0 (s ∘ Fin.castSucc) τ x p M hM
  have hc : τ.valenceCap 0 = 2 := by
    simp [τ, GN.bareEndpoint, ShellTree.valenceCap, BareEndpoint.degree]
  rw [hc] at h
  omega

end TiltedIsing.Impl.Reference.GMT17Printed
