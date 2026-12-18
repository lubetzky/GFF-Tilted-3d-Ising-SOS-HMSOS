-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSwitchSum

import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedChildCaps
import Mathlib.Tactic

/-! # Apply the source-subword cap to the actual inherited allocation -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Apply the incoming caps at the actual ordered slots of a sourced child.
A marked child sums its chronological switches while an unmarked child
may add its singleton density leaf at the incoming field scale. -/
theorem packet9_inheritedAllocatedSource_le_of_subwordCaps
    {D : KernelChart} {m r : ℕ} (Y P : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (owner : Fin (m + 1) → Fin r) (k i : Fin r)
    (hi : i ∈ Set.range owner)
    {κ b τ C N : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (κs τs : ℕ → ℝ) (hκs : ∀ q, κ ≤ κs q) (hτs : ∀ q, τ ≤ τs q)
    (Cap : ℕ → Option ℕ → ENNReal)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N)
    (hIn : ∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) t,
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F (κs q) b (τs q) (j + 1) t ≤ Cap q t) :
    let X := P.toPrimitive
    let Z := Y.toPrimitive
    let L (u : Option (Fin (j + 1))) := u.elim X (fun t => X.replaceBefore Z t.val)
    let R (u : Option (Fin (j + 1))) := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
    let s := infraredScale D.shell (j + 1)
    let p := (item5AllocationSlots owner i).length - 1
    let cursor (u : Option (Fin (j + 1))) :=
      if i < k then some (u.elim 0 (fun t => t.val + 1) + 1)
      else u.elim (some 0) (fun t => some (t.val + 1))
    let M u := packet9InheritedSourcedChildActivity (L u) (R u) j F κ b τ A owner k i
    (∀ u e v w, ‖(L u).source (j + 1) e v w‖ ≤ C) →
    (∀ u, ‖1 + ((L u).history (j + 1)).2‖ ≤ 2) →
    if i = k then (∑ u, M u) ≤ Cap p none
    else ∀ u, M u ≤ Cap p (cursor u) +
      if p = 0 then ENNReal.ofReal (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0 := by
  intro X Z L R s p cursor M hΓ hζ
  let n := (item5AllocationSlots owner i).length
  have hn : n ≠ 0 := by
    obtain ⟨a, ha⟩ := hi
    exact Nat.ne_of_gt (List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨a, ha⟩))
  obtain ⟨q, hq : n = q + 1⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hp : p = q := by change n - 1 = q; omega
  let sub : Fin (q + 1) ↪o Fin (m + 1) :=
    (Fin.castOrderIso hq.symm).toOrderEmbedding.trans
      (OrderEmbedding.ofStrictMono _ (packet9_item5AllocationSlots_strictMono owner i))
  let tests := A ∘ sub
  have htest (U : SourceWord → Raw) :
      packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s =
        packet9TestedPositiveCoverMass U tests κ b s := by
    let f : Fin n → CoefficientRgEdge → ℂ := fun a => A (item5AllocationSlotsEquiv owner i a).val
    have castMass {q n : ℕ} (h : q = n) (f : Fin n → CoefficientRgEdge → ℂ) :
        packet9TestedPositiveCoverMass U f κ b s =
          packet9TestedPositiveCoverMass U (fun a : Fin q => f (Fin.cast h a)) κ b s := by
      subst q
      rfl
    exact castMass hq.symm f
  rw [hp]
  by_cases hik : i = k
  · rw [ite_eq_left hik]
    simp only [M, packet9InheritedSourcedChildActivity, ite_eq_left hik]
    let U (u : Option (Fin (j + 1))) :=
      packet9RemainderCutoffKernel D F τ (fun _ => True) ((L u).addressRemainderChange (R u) (j + 1))
    calc
      _ = ∑ u, packet9TestedPositiveCoverMass (U u) tests κ b s :=
        Finset.sum_congr rfl fun u _ => htest (U u)
      _ ≤ _ := (packet9_inheritedMarkedChild_sum_le_incoming Y P tests F j (hκs q) (hτs q) hb).trans
        (hIn q sub none)
  · rw [ite_eq_right hik]
    intro u
    simp only [M, packet9InheritedSourcedChildActivity, ite_eq_right hik]
    rw [htest]
    cases q with
    | zero =>
      have ht := packet9_inheritedSingletonChild_le_local_add_incoming Y P tests F j u k i
        (κ' := κs 0) (τ' := τs 0) (N := N) hκ (hκs 0) (hτs 0) hb hC
        (hA (sub 0)).1 (hA (sub 0)).2 (hΓ u)
      refine ht.trans ?_
      simp only [ite_true]
      rw [add_comm]
      apply add_le_add (hIn 0 sub _)
      rw [← ofReal_norm, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hζ u)) le_rfl
    | succ q =>
      simp only [Nat.succ_ne_zero, ite_false, add_zero]
      exact (packet9_inheritedUnmarkedChild_le_incoming Y P tests F j u k i
        (hκs (q + 1)) (hτs (q + 1)) hb).trans (hIn (q + 1) sub _)

end TiltedIsing.Impl.RG.Weak51
end
