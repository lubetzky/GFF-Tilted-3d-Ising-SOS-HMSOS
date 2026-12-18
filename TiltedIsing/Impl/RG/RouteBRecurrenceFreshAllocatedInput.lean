-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshSelectedInput

import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedInputs

import TiltedIsing.Impl.Reference.Geometric
import Mathlib.Tactic

/-! # Incoming subword caps for the fresh sourced children -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The selected source allocation pays the ratio difference on the
old unmarked mass. Its siblings use the unmarked cap on their own
chronological side. Each test is taken at its original ordered slot. -/
theorem packet9_freshAllocatedSource_le_of_subwordCaps
    {D : KernelChart} {m r : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (owner : Fin (m + 1) → Fin r) (k i : Fin r)
    (hi : i ∈ Set.range owner)
    {κWide ρ c₁ cΓ M κ b τ a₀ C N : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hD : P.DifferenceBudget Q κWide (2 * b) ρ c₁ cΓ M 0 a₀
      (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (hA : ∀ i, Summable (fun e => ‖A i e‖) ∧ (∑' e, ‖A i e‖) ≤ N)
    (B : ℕ → ENNReal)
    (hB : ∀ q (slots : Fin (q + 1) ↪o Fin (m + 1)) t,
      packet9RouteBTailIncomingMass Q P (A ∘ slots) F κ b τ (j + 1) (some t) ≤ B q) :
    let J := j + 1
    let X := P.toPrimitive.replaceBefore Q.toPrimitive J
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (J + 1)
    let Z := if i < k then Y else X
    let H : Hist J := fun a => Z.history a.val
    let s := infraredScale D.shell J
    let a := a₀ * decay (1 / 32) ^ J
    let q := (item5AllocationSlots owner i).length - 1
    let U := if i = k then packet9FreshSelectedCover X Y J F τ
      else packet9SourcedCutoffInput (D := D) H (Z.source J) F τ (fun _ => True) (Z.addressRemainder J)
    (∀ e v w, ‖Z.source J e v w‖ ≤ C) → ‖1 + KernelChart.z H‖ ≤ 2 →
    packet9TestedPositiveCoverMass U (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s ≤
      if i = k then (if q = 0 then ENNReal.ofReal
        ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * a * N) else 0) + ENNReal.ofReal (18 * a) * B q
      else B q + if q = 0 then ENNReal.ofReal
        (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0 := by
  intro J X Y Z H s a q U hΓ hz
  by_cases hik : i = k
  · let n := (item5AllocationSlots owner i).length
    have hn : n ≠ 0 := by
      obtain ⟨ix, hix⟩ := hi
      exact Nat.ne_of_gt (List.length_pos_of_mem (item5AllocationSlots_mem owner i ⟨ix, hix⟩))
    obtain ⟨d, hd : n = d + 1⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hq : q = d := by change n - 1 = d; omega
    let sub : Fin (d + 1) ↪o Fin (m + 1) :=
      (Fin.castOrderIso hd.symm).toOrderEmbedding.trans
        (OrderEmbedding.ofStrictMono _ (packet9_item5AllocationSlots_strictMono owner i))
    let f : Fin n → CoefficientRgEdge → ℂ := fun a => A (item5AllocationSlotsEquiv owner i a).val
    have htest (U : SourceWord → Raw) :
        packet9TestedPositiveCoverMass U f κ b s = packet9TestedPositiveCoverMass U (A ∘ sub) κ b s := by
      have castMass {q n : ℕ} (h : q = n) (f : Fin n → CoefficientRgEdge → ℂ) :
          packet9TestedPositiveCoverMass U f κ b s =
            packet9TestedPositiveCoverMass U (fun a : Fin q => f (Fin.cast h a)) κ b s := by
        subst q
        rfl
      exact castMass hd.symm f
    change packet9TestedPositiveCoverMass U f κ b s ≤ _
    rw [htest, hq]
    simp only [U, hik, ite_true]
    exact packet9_freshSelectedCover_le_of_differenceBudget P Q J (Nat.succ_ne_zero j) F
      (A ∘ sub) hκ hb hD (fun i => hA (sub i)) (B d) (hB d sub (J + 1))
  · rw [ite_eq_right hik]
    simp only [U, ite_eq_right hik]
    by_cases hs : i < k
    · have h := packet9_untouchedAllocatedSource_le_of_subwordCaps Q P j (J + 1 + 1) F A owner i hi
        hκ hb hC B hA (fun q slots => hB q slots (J + 1 + 1))
      dsimp only at h
      simpa only [Nat.min_self, Z, hs, ite_true, H, Y, J, s, q] using h
        (by simpa only [Nat.min_self, Z, hs, ite_true, Y, J] using hΓ)
        (by simpa only [Nat.min_self, Z, hs, ite_true, H, Y, J] using hz)
    · have h := packet9_untouchedAllocatedSource_le_of_subwordCaps Q P j (J + 1) F A owner i hi
        hκ hb hC B hA (fun q slots => hB q slots (J + 1))
      dsimp only at h
      have hj : min (j + 1) (j + 2) = j + 1 := min_eq_left (Nat.le_succ _)
      simpa only [hj, Z, hs, ite_false, H, X, J, s, q] using h
        (by simpa only [hj, Z, hs, ite_false, X, J] using hΓ)
        (by simpa only [hj, Z, hs, ite_false, H, X, J] using hz)

end TiltedIsing.Impl.RG.Weak51
end
