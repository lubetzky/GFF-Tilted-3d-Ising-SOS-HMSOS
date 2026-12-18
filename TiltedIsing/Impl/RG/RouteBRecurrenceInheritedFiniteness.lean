-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSwitchSum

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedChildCaps
import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedOrdinaryCaps
import Mathlib.Tactic

/-! # Finiteness of the actual inherited child activities -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Finite incoming masses and summable singleton tests give finite
sourced child activities on the original cutoff. -/
theorem packet9_inheritedSourcedChild_lt_top_of_incoming
    {D : KernelChart} {m r : ℕ} (Y P : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (owner : Fin (m + 1) → Fin r) (k i : Fin r)
    (hi : i ∈ Set.range owner)
    {κ b τ C : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hA : ∀ a, Summable (fun e => ‖A a e‖))
    (hIn : ∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (j + 1) t < ⊤)
    (u : Option (Fin (j + 1))) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let L := u.elim X (fun t => X.replaceBefore Z t.val)
    let R := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    (∀ e v w, ‖L.source (j + 1) e v w‖ ≤ C) →
    packet9InheritedSourcedChildActivity L R j F κ b τ A owner k i < ⊤ := by
  intro X Z L R hΓ
  let n := (item5AllocationSlots owner i).length
  have hn : n ≠ 0 := by
    obtain ⟨a, ha⟩ := hi
    exact Nat.ne_of_gt (List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩))
  obtain ⟨q, hq : n = q + 1⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let sub : Fin (q + 1) ↪o Fin (m + 1) :=
    (Fin.castOrderIso hq.symm).toOrderEmbedding.trans
      (OrderEmbedding.ofStrictMono _ (packet9_item5AllocationSlots_strictMono owner i))
  let tests := A ∘ sub
  let s := infraredScale D.shell (j + 1)
  have hcast (U : SourceWord → Raw) :
      packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s =
        packet9TestedPositiveCoverMass U tests κ b s := by
    let f : Fin n → CoefficientRgEdge → ℂ := fun a => A (item5AllocationSlotsEquiv owner i a).val
    have castMass {p n : ℕ} (h : p = n) (f : Fin n → CoefficientRgEdge → ℂ) :
        packet9TestedPositiveCoverMass U f κ b s =
          packet9TestedPositiveCoverMass U (fun a : Fin p => f (Fin.cast h a)) κ b s := by
      subst p
      rfl
    exact castMass hq.symm f
  unfold packet9InheritedSourcedChildActivity
  by_cases hik : i = k
  · simp only [ite_eq_left hik]
    rw [hcast]
    let W (v : Option (Fin (j + 1))) :=
      let l := v.elim X (fun t => X.replaceBefore Z t.val)
      let r := X.replaceBefore Z (v.elim 0 (fun t => t.val + 1))
      packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
        (l.addressRemainderChange r (j + 1))) tests κ b s
    have hu : W u ≤ ∑ v, W v := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ u)
    exact hu.trans_lt ((packet9_inheritedMarkedChild_sum_le_incoming Y P tests F j
      (κ' := κ) (τ' := τ) le_rfl le_rfl hb).trans_lt (hIn q sub none))
  · simp only [ite_eq_right hik]
    rw [hcast]
    cases q with
    | zero =>
      have ht := packet9_inheritedSingletonChild_le_local_add_incoming Y P tests F j u k i
        (κ' := κ) (τ' := τ) (N := ∑' e, ‖tests 0 e‖)
        hκ le_rfl le_rfl hb hC (hA (sub 0)) le_rfl hΓ
      exact ht.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top enorm_lt_top
        ENNReal.ofReal_lt_top, hIn 0 sub _⟩)
    | succ q =>
      exact (packet9_inheritedUnmarkedChild_le_incoming Y P tests F j u k i
        (κ' := κ) (τ' := τ) le_rfl le_rfl hb).trans_lt (hIn (q + 1) sub _)

/-- Both marked and unmarked ordinary child activities are finite on
the common predecessor reserve. -/
theorem packet9_inheritedEmptyChild_lt_top_of_commonPredecessors
    {D : KernelChart} {r : ℕ} (k i : Fin r)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (u : Option (Fin (j + 1))) {δ a₀ : ℝ}
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hb : 1 ≤ b) (hM : 0 ≤ M) (ha₀ : 0 ≤ a₀) (hB₀ : 0 ≤ B₀)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hQ : Q.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1)) :
    let X := P.toPrimitive
    let Z := Q.toPrimitive
    let L := u.elim X (fun t => X.replaceBefore Z t.val)
    let R := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    inheritedEmptyChildBudget L R j F κ τ b (M * infraredScale D.shell (j + 1))
      (fun _ => True) k i < ⊤ := by
  intro X Z L R
  by_cases hi : i = k
  · subst i
    let A (v : Option (Fin (j + 1))) :=
      inheritedEmptyChildBudget (v.elim X (fun t => X.replaceBefore Z t.val))
        (X.replaceBefore Z (v.elim 0 (fun t => t.val + 1))) j F κ τ b
        (M * infraredScale D.shell (j + 1)) (fun _ => True) k k
    have hu : A u ≤ ∑ v, A v := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ u)
    exact hu.trans_lt ((packet9_inheritedOrdinaryChild_sum_le_of_commonPredecessors
      k hCommon P Q j F hδ hδε ha₀ hB₀ hP hQ hD).trans_lt ENNReal.ofReal_lt_top)
  · exact (packet9_inheritedOrdinarySibling_le_of_commonPredecessors
      k i hi hCommon P Q j F u hδ hδε hb hM hB₀ hP hQ hD).trans_lt ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG.Weak51
end
