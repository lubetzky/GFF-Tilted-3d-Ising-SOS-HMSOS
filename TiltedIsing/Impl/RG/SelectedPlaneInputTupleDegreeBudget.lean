-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant
import TiltedIsing.Impl.RG.JetKernelOneStepHistorySum
import Mathlib.Tactic

/-! # Derivative degree reserve for one selected-plane shape -/

@[expose] public section

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The two contracted endpoint lists use at most twice the total field degree. -/
theorem selectedPlaneShape_fastDirectionDegree_le_twoFields
    {n m : ℕ} {out : Fin n → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) :
    (∑ k : Fin d.q,
        (selectedPlaneDirections (d.legs (d.pick (.inl k)).1 (d.pick (.inl k)).2)).length) +
      ∑ k : Fin d.q,
        (selectedPlaneDirections
          (d.legs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2)).length ≤
      2 * ∑ i, d.fields i := by
  have hcard : 2 * d.q + n = ∑ i, d.fields i := by
    have h := Fintype.card_congr d.pick
    have hh : d.q + (d.q + n) = ∑ i, d.fields i := by
      simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] using h
    omega
  have hleft :
      (∑ k : Fin d.q,
        (selectedPlaneDirections (d.legs (d.pick (.inl k)).1 (d.pick (.inl k)).2)).length) ≤
        2 * d.q := by
    calc
      _ ≤ ∑ _k : Fin d.q, 2 :=
        Finset.sum_le_sum fun k _ => selectedPlaneDirections_length_le_two
          (d.legs (d.pick (.inl k)).1 (d.pick (.inl k)).2)
      _ = 2 * d.q := by simp; omega
  have hright :
      (∑ k : Fin d.q,
        (selectedPlaneDirections
          (d.legs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2)).length) ≤
        2 * d.q := by
    calc
      _ ≤ ∑ _k : Fin d.q, 2 :=
        Finset.sum_le_sum fun k _ => selectedPlaneDirections_length_le_two
          (d.legs (d.pick (.inr (.inl k))).1 (d.pick (.inr (.inl k))).2)
      _ = 2 * d.q := by simp; omega
  calc
    _ ≤ 2 * d.q + 2 * d.q := Nat.add_le_add hleft hright
    _ ≤ 2 * (2 * d.q + n) := by omega
    _ = 2 * ∑ i, d.fields i := by rw [← hcard]

/-- The history carrier satisfies the factorial reserve once there are at least two vertices. -/
theorem selectedPlaneShape_history_card_le_degreeReserve_of_pos
    {n m : ℕ} {out : Fin n → SelectedPlaneLeg}
    (d : SelectedPlaneShape (m := m) out) (hr : 0 < d.r) :
    Nat.card (histories d) ≤ (d.r + 1).factorial * 4 ^ (∑ i, d.fields i) := by
  let A := selectedPlaneOccurrenceFamily d
  have hs : 2 ≤ d.r + 1 := by omega
  let b := A.blackVertex
  let w := A.whiteVertex
  let X := Fin d.q ⊕ Fin d.q
  let fib := fun i : Fin (d.r + 1) => {x : X // Sum.elim b w x = i}
  let E : (Σ i : Fin (d.r + 1), fib i) ≃ X := Equiv.sigmaFiberEquiv (Sum.elim b w)
  have hsum : (∑ i : Fin (d.r + 1), Nat.card (fib i)) = 2 * d.q := by
    calc
      _ = ∑ i : Fin (d.r + 1), Fintype.card (fib i) := by simp [fib]
      _ = Fintype.card (Σ i : Fin (d.r + 1), fib i) := by simp [Fintype.card_sigma]
      _ = Fintype.card X := Fintype.card_congr E
      _ = 2 * d.q := by simp [X]; omega
  have hprod : (∏ i : Fin (d.r + 1), 4 ^ Nat.card (fib i)) = 4 ^ (2 * d.q) := by
    rw [Finset.prod_pow_eq_pow_sum, hsum]
  have hshape : 2 * d.q + n = ∑ i, d.fields i := by
    have h := Fintype.card_congr d.pick
    have hh : d.q + (d.q + n) = ∑ i, d.fields i := by
      simpa only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma] using h
    omega
  have hq : 2 * d.q ≤ ∑ i, d.fields i := by omega
  have hpow : 4 ^ (2 * d.q) ≤ 4 ^ (∑ i, d.fields i) :=
    Nat.pow_le_pow_right (by norm_num) hq
  have hreserve := jetKernelOneStep_wick_histories_four_reserve b w hs
  rw [hprod] at hreserve
  have hfactor : Nat.factorial (d.r + 1 - 2) ≤ (d.r + 1).factorial :=
    Nat.factorial_le (by omega)
  have hcard : Nat.card (histories d) ≤
      2 ^ (d.r + 1) * Nat.card (histories d) := by
    calc
      _ = 1 * Nat.card (histories d) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow (d.r + 1) 2 (by norm_num))
  have hbase := hcard.trans hreserve
  exact hbase.trans (Nat.mul_le_mul hfactor hpow)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
