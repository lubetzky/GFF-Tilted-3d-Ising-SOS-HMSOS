-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitArity
public import TiltedIsing.Impl.RG.RouteBRecurrenceInheritedSources

import Mathlib.Tactic

/-! # The allocated child product at a scalar covariance birth -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- All sourced children use the unmarked incoming cap. A single
chronological gain comes from the covariance difference, and pays
the observation-scale weight left over after charging the pins. -/
theorem packet9_birthVacuumCovarianceProduct_le_of_subwordCaps
    {m r : ℕ} (D : InfraredShellData) (J l : ℕ) (owner : Fin (m+1) → Fin (r+1))
    {θ δ K Cmark activity : ℝ} (hθ : 2 * θ ≤ 1 / 4) (hK : 1 ≤ K) (hδ : 0 ≤ δ)
    (S E : Fin (r+1) → ENNReal) :
    let active := Finset.univ.image owner
    let p := (Finset.univ.filter (fun i : {i : Fin (r+1) // i ≠ owner 0} => i.val ∈ Set.range owner)).card
    let w q t := packet9RouteBSubwordWeight D θ J q t * decay (1 / 4) ^ l
    (∀ i ∈ active, S i ≤ ENNReal.ofReal (w ((item5AllocationSlots owner i).length - 1) (some 0) * K)) →
    (∀ i ∉ active, E i ≤ ENNReal.ofReal δ) →
    activity ≤ max 1 Cmark * (2 : ℝ) ^ (-(1 / 32 : ℝ) * J) →
    ENNReal.ofReal (infraredScale D (J+l) ^ (-(2 * θ * (p : ℝ)))) *
      (ENNReal.ofReal activity * ∏ i, if i ∈ Set.range owner then S i else E i) ≤
      ENNReal.ofReal (w m none * K ^ (m+1) * max 1 Cmark) *
        ENNReal.ofReal (δ ^ (Finset.univ \ active).card) := by
  intro active p w hS hE hActivity
  have ha i : i ∈ active ↔ i ∈ Set.range owner := by simp [active, Set.mem_range]
  have hActive : active = Finset.univ.filter (fun i => i ∈ Set.range owner) := by
    ext i
    simp [ha]
  let row i := if i ∈ Set.range owner then S i else E i
  have hsplit : (∏ i, row i) = (∏ i ∈ active, S i) * ∏ i ∈ Finset.univ \ active, E i := by
    rw [← Finset.prod_sdiff (f := row) (Finset.subset_univ active), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => ite_eq_left ((ha i).mp hi)
    · exact Finset.prod_congr rfl fun i hi => ite_eq_right (mt (ha i).mpr (Finset.mem_sdiff.mp hi).2)
  have hord : (∏ i ∈ Finset.univ \ active, E i) ≤ ENNReal.ofReal (δ ^ (Finset.univ \ active).card) := by
    refine (Finset.prod_le_prod fun i hi => hE i (Finset.mem_sdiff.mp hi).2).trans_eq ?_
    rw [Finset.prod_const, ENNReal.ofReal_pow hδ]
  have hcard : active.card ≤ m+1 := Finset.card_image_le.trans_eq (by simp)
  have hpins := packet9_testedMergerProduct_le_of_sourcedChildCaps D J l owner none
    (fun _ hi => by cases hi) hθ S (fun _ => K) (fun _ => zero_le_one.trans hK)
    (by simpa only [hActive, w, reduceCtorEq, ite_false] using hS)
  let pin := ENNReal.ofReal (infraredScale D (J+l) ^ (-(2 * θ * (p : ℝ))))
  have hw : 0 ≤ w m (some 0) := by
    have hs : 0 < infraredScale D J := div_pos D.dStar.property (by positivity)
    simp only [w, packet9RouteBSubwordWeight, Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
    exact mul_nonneg (Real.rpow_nonneg hs.le _) (pow_nonneg (decay_pos _).le _)
  have htest : pin * (∏ i ∈ active, S i) ≤ ENNReal.ofReal (w m (some 0) * K ^ (m+1)) := by
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hpins
    have he := hpins
    change pin * (∏ i ∈ Finset.univ.filter (fun i => i ∈ Set.range owner), S i) ≤
      ENNReal.ofReal (w m (some 0) * ∏ i ∈ Finset.univ.filter (fun i => i ∈ Set.range owner), K) at he
    rw [← hActive, Finset.prod_const] at he
    exact he.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK hcard) hw))
  let gain := (2 : ℝ) ^ (-(1 / 32 : ℝ) * J)
  have hgain : 0 ≤ max 1 Cmark * gain := by unfold gain; positivity
  have hweight : gain * w m (some 0) = w m none := by
    simp only [gain, w, packet9RouteBSubwordWeight, Option.isNone_none, Option.isNone_some,
      Bool.false_eq_true, ite_false, ite_true, mul_one]
    ring
  change pin * (ENNReal.ofReal activity * ∏ i, row i) ≤ _
  rw [hsplit]
  calc
    _ = ENNReal.ofReal activity * (pin * ∏ i ∈ active, S i) * ∏ i ∈ Finset.univ \ active, E i := by ac_rfl
    _ ≤ (ENNReal.ofReal (max 1 Cmark * gain) * ENNReal.ofReal (w m (some 0) * K ^ (m+1))) *
        ENNReal.ofReal (δ ^ (Finset.univ \ active).card) :=
      mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hActivity) htest) hord
    _ = _ := by
      rw [← ENNReal.ofReal_mul hgain]
      congr 2
      calc
        _ = gain * w m (some 0) * K ^ (m+1) * max 1 Cmark := by ring
        _ = _ := by rw [hweight]

end TiltedIsing.Impl.RG.Weak51
end
