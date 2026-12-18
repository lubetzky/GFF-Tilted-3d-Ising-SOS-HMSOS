-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepNormalization
import Mathlib.Tactic

/-! # Native-shell degree factors for a fixed emitted sector -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Every contracted leg uses the Gram-to-degree ratio. Every emitted
leg uses one reciprocal square root of the shell scale when the
dimensionless child weights are removed. The line-mass factor appears
once per edge of the spanning tree. -/
theorem emittedField_engineeringFactor
    {r q n : ℕ} (hrq : r ≤ q) {ρ s Cint Cgram : ℝ}
    (hρ : 0 < ρ) (hs : 0 < s) (hgram : 0 < Cgram) :
    ((Cgram * s) ^ (q-r) * (Cint * s) ^ r / (s^2)^r) *
      ((s^2) ^ (r+1) / (ρ * Real.sqrt s) ^ (q+q+n)) =
      (s^2 / (ρ * Real.sqrt s)^n) *
        (Cint / Cgram)^r * (Real.sqrt Cgram / ρ)^(q+q) := by
  have hline : Cint * s = (Cgram * s) * (Cint / Cgram) := by
    field_simp
  have hratio : (Real.sqrt Cgram / ρ)^2 * (ρ * Real.sqrt s)^2 = Cgram * s := by
    rw [div_pow, mul_pow, Real.sq_sqrt hgram.le, Real.sq_sqrt hs.le]
    field_simp
  have hgram' :
      (Cgram * s)^q = (Real.sqrt Cgram / ρ)^(q+q) * (ρ * Real.sqrt s)^(q+q) := by
    rw [show q+q = 2*q by omega, pow_mul, pow_mul, ← mul_pow, hratio]
  rw [hline, mul_pow (Cgram * s) (Cint / Cgram), ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hrq, hgram', pow_succ (s^2) r, pow_add (ρ * Real.sqrt s)]
  field_simp
  rw [pow_add, pow_add (ρ * Real.sqrt s) q q]
  ring

/-- At a fixed emitted degree the native vacuum reserve also pays
for choosing the retained legs. Insert a factor one half per retained
occurrence in the existing count and recover exactly `2^n` at the
end. The result only counts the complement slots of the chosen legs. -/
theorem emittedField_countedBranching_le_of_nativeReserve
    {m : ℕ} (f : Fin m → ℕ) (hm : 2 ≤ m) (n : ℕ)
    {τ lam : ℝ} (hτ : 0 ≤ τ) (hτ₈ : τ ≤ 1/8) (hlam : 0 ≤ lam) :
    let box := Fintype.piFinset (fun i => Finset.range (f i + 1))
    let retained := box.filter (fun e => ∑ i, e i = n)
    let count (e : Fin m → ℕ) :=
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        ∏ i, ((f i).choose (e i) : ℝ) * τ ^ (f i-e i)
    (4 * lam ^ (m-1) / (m.factorial : ℝ)) * (∑ e ∈ retained, count e) ≤
      (2 : ℝ)^n * (4 / ((m : ℝ) * (m-1 : ℕ)) * lam^(m-1) * (1/2 : ℝ)^m) := by
  intro box retained count
  let weight (e : Fin m → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
      ∏ i, ((f i).choose (e i) : ℝ) * (1/2 : ℝ)^(e i) * τ ^ (f i-e i)
  have hReserve := jetKernelOneStep_counted_branching_reserve f hm (1/2 : ℝ) τ lam
    (by norm_num) hτ hlam (by linarith)
  have hEq (e : Fin m → ℕ) (he : e ∈ retained) : ((1/2 : ℝ)^n) * count e = weight e := by
    have hsum := (Finset.mem_filter.mp he).2
    unfold count weight
    simp_rw [mul_right_comm (((f _).choose (e _) : ℝ)) _ (τ^_)]
    rw [Finset.prod_mul_distrib (f := fun i => ((f i).choose (e i) : ℝ) * τ^(f i-e i))
      (g := fun i => (1/2 : ℝ)^e i), Finset.prod_pow_eq_pow_sum, hsum]
    ring
  have hS : ((1/2 : ℝ)^n) * (∑ e ∈ retained, count e) ≤ ∑ e ∈ box, weight e := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun e _ _ => by positivity)
  let c := 4 * lam^(m-1) / (m.factorial : ℝ)
  have hc : 0 ≤ c := by unfold c; positivity
  change c * _ ≤ _
  have h := (mul_le_mul_of_nonneg_left hS hc).trans hReserve
  refine le_of_mul_le_mul_left ?_ (pow_pos (by norm_num : (0 : ℝ) < 1/2) n)
  rw [← mul_assoc ((1/2 : ℝ)^n) ((2 : ℝ)^n), ← mul_pow, show (1/2 : ℝ) * 2 = 1 by norm_num,
    one_pow, one_mul, mul_left_comm ((1/2 : ℝ)^n)]
  exact h

end TiltedIsing.Impl.RG.Packet3

