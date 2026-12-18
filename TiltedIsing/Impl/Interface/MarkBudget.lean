-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.Perturbation

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Positive contact mark budget

The estimate in the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`], charges each positive mark to a
contact plaquette.  The sum is represented in `ℝ≥0∞`, the canonical nonnegative-series carrier;
the finite upper bound below makes it equivalent to the displayed real sum.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Filter
open Topology

noncomputable local instance instDecidableEqPlaquetteMarkBudget {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (w : Option F.Sector) : DecidableEq (F.Plaquette w) :=
  Classical.decEq _

/-- The positive mark activity `w_X = exp(|a_t(X)|) - 1`
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
noncomputable def interfacePositiveMarkWeight {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (x : F.Label w) : ℝ :=
  Real.exp |contactActivity F t w x| - 1

private noncomputable def interfaceMarkAnchorTerm {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (p : F.Plaquette w) (x : F.Label w) : ENNReal :=
  if p ∈ F.carrier w x then
    ENNReal.ofReal |F.coefficient w x| *
      ENNReal.ofReal (Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) else 0

private theorem tsum_interfaceMarkAnchorTerm {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (w : Option F.Sector) (p : F.Plaquette w) :
    (∑' x, interfaceMarkAnchorTerm F t w p x) = anchoredContactLoad F t w p := by
  unfold anchoredContactLoad
  apply tsum_congr
  intro x
  simp [interfaceMarkAnchorTerm]

private theorem exp_sub_one_le_two_mul_of_mem_unit_interval (x : ℝ)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x := by
  have hnorm := Real.norm_exp_sub_one_sub_id_le (by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact hx1)
  have habs : |Real.exp x - 1 - x| ≤ x ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx] using hnorm
  have hupper : Real.exp x - 1 - x ≤ x ^ 2 := (abs_le.mp habs).2
  have hsq : x ^ 2 ≤ x := by
    nlinarith [mul_le_mul_of_nonneg_left hx1 hx]
  nlinarith [hupper, hsq]

private theorem interfacePositiveMarkWeight_le_two_activity {C₀ : ℕ}
    (F : InterfaceContactFamily C₀) (t : ℝ) (w : Option F.Sector)
    (x : F.Label w) (hsmall : |contactActivity F t w x| ≤ 1) :
    interfacePositiveMarkWeight F t w x ≤ 2 * |contactActivity F t w x| := by
  unfold interfacePositiveMarkWeight
  exact exp_sub_one_le_two_mul_of_mem_unit_interval _ (abs_nonneg _) hsmall

private theorem interfaceMarkTerm_le_anchor {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (t : ℝ) (ht : 0 ≤ t) (w : Option F.Sector) (p : F.Plaquette w)
    (x : F.Label w) (hsmall : |contactActivity F t w x| ≤ 1) :
    (if p ∈ F.carrier w x then
      ENNReal.ofReal (interfacePositiveMarkWeight F t w x *
        Real.exp (t * (F.mass w x : ℝ) / 8)) else 0) ≤
      ENNReal.ofReal 2 * interfaceMarkAnchorTerm F t w p x := by
  by_cases hp : p ∈ F.carrier w x
  · simp only [if_pos hp]
    have hm : 0 ≤ (F.mass w x : ℝ) := Nat.cast_nonneg _
    have hweight := interfacePositiveMarkWeight_le_two_activity F t w x hsmall
    have hfactor : 0 ≤ Real.exp (t * (F.mass w x : ℝ) / 8) := (Real.exp_pos _).le
    have hdecay : Real.exp (-(t * (F.mass w x : ℝ) / 8)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hm' : 0 ≤ (F.mass w x : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg ht hm']
    have hactivity :
        |contactActivity F t w x| * Real.exp (t * (F.mass w x : ℝ) / 8) =
          |F.coefficient w x| *
            Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) *
              Real.exp (-(t * (F.mass w x : ℝ) / 8)) := by
      have hexp : Real.exp (-t * (F.mass w x : ℝ)) *
          Real.exp (t * (F.mass w x : ℝ) / 8) =
          Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) *
            Real.exp (-(t * (F.mass w x : ℝ) / 8)) := by
        conv_lhs => rw [← Real.exp_add]
        conv_rhs => rw [← Real.exp_add]
        apply congrArg Real.exp
        ring
      calc
        _ = |F.coefficient w x| *
            (Real.exp (-t * (F.mass w x : ℝ)) *
              Real.exp (t * (F.mass w x : ℝ) / 8)) := by
              simp [contactActivity, abs_mul, abs_of_pos (Real.exp_pos _)]
              ring
        _ = |F.coefficient w x| *
            (Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)) *
              Real.exp (-(t * (F.mass w x : ℝ) / 8))) := by rw [hexp]
        _ = _ := by ring
    have hreal :
        interfacePositiveMarkWeight F t w x *
            Real.exp (t * (F.mass w x : ℝ) / 8) ≤
          2 * (|F.coefficient w x| *
            Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) := by
      calc
        _ ≤ (2 * |contactActivity F t w x|) *
              Real.exp (t * (F.mass w x : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right hweight hfactor
        _ = 2 * (|contactActivity F t w x| *
              Real.exp (t * (F.mass w x : ℝ) / 8)) := by ring
        _ = 2 * ((|F.coefficient w x| *
              Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) *
                Real.exp (-(t * (F.mass w x : ℝ) / 8))) := by rw [hactivity]
        _ = (2 * (|F.coefficient w x| *
              Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)))) *
                Real.exp (-(t * (F.mass w x : ℝ) / 8)) := by ring
        _ ≤ 2 * (|F.coefficient w x| *
              Real.exp (-(3 * t * (F.mass w x : ℝ) / 4))) := by
              calc
                _ = (2 * (|F.coefficient w x| *
                    Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)))) *
                      Real.exp (-(t * (F.mass w x : ℝ) / 8)) := by ring
                _ ≤ (2 * (|F.coefficient w x| *
                    Real.exp (-(3 * t * (F.mass w x : ℝ) / 4)))) * 1 :=
                    mul_le_mul_of_nonneg_left hdecay (by positivity)
                _ = _ := by ring
    have hbase : 1 ≤ Real.exp |contactActivity F t w x| := by
      have hx := abs_nonneg (contactActivity F t w x)
      have hh := Real.add_one_le_exp |contactActivity F t w x|
      linarith
    have hreal_nonneg : 0 ≤ interfacePositiveMarkWeight F t w x *
        Real.exp (t * (F.mass w x : ℝ) / 8) := by
      unfold interfacePositiveMarkWeight
      exact mul_nonneg (sub_nonneg.mpr hbase) hfactor
    rw [interfaceMarkAnchorTerm, if_pos hp]
    rw [← ENNReal.ofReal_mul (abs_nonneg (F.coefficient w x))]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ))]
    exact ENNReal.ofReal_le_ofReal hreal
  · simp [hp, interfaceMarkAnchorTerm]

/-- Anchored exponential bound for the positive contact marks
(the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]).  Here `w_X` is `exp(|a_t(X)|)-1`; the summation is
over all labels whose carrier contains the plaquette.  The constants are existential, with the
source quantifier order: the mass exponent is chosen before the large-temperature threshold. -/
theorem interfacePerturbedPositiveMarkBudgetBound {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ c₀ C c β₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (t : ℝ), β₀ ≤ t → ∀ (w : Option U.family.Sector)
        (p : U.family.Plaquette w),
        (∑' x, if p ∈ U.family.carrier w x then
          ENNReal.ofReal (interfacePositiveMarkWeight U.family t w x *
            Real.exp (c₀ * t * (U.family.mass w x : ℝ))) else 0) ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) := by
  classical
  let f : ℝ → ℝ := fun t => U.normC * Real.exp (-U.normc * t)
  have hlim : Filter.Tendsto f Filter.atTop (𝓝 0) := by
    have hscale : Filter.Tendsto (fun t : ℝ => U.normc * t) Filter.atTop Filter.atTop :=
      tendsto_id.const_mul_atTop U.normc_pos
    have hexpTendsto : Filter.Tendsto
        (fun t : ℝ => Real.exp (-(U.normc * t))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale
    have hconst : Filter.Tendsto (fun _ : ℝ => U.normC) Filter.atTop (𝓝 U.normC) :=
      tendsto_const_nhds
    have hprod := hconst.mul hexpTendsto
    simpa [f, neg_mul] using hprod
  have hsmallEvent : ∀ᶠ t : ℝ in Filter.atTop, f t ≤ 1 := by
    filter_upwards [hlim.eventually (Iio_mem_nhds one_pos)] with t ht
    exact ht.le
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hsmallEvent
  let β₀ := max U.threshold B
  let c₀ : ℝ := 1 / 8
  let C : ℝ := 2 * U.normC
  let c : ℝ := U.normc
  refine ⟨c₀, C, c, β₀, by norm_num [c₀], by positivity [U.normC_pos], U.normc_pos, ?_⟩
  intro t ht w p
  have htThreshold : U.threshold ≤ t := le_trans (le_max_left _ _) ht
  have htB : B ≤ t := le_trans (le_max_right _ _) ht
  have htpos : 0 ≤ t := le_trans U.threshold_pos.le htThreshold
  have hpointSmall (x : U.family.Label w) :
      |contactActivity U.family t w x| ≤ 1 := by
    obtain ⟨q, hq⟩ := U.family.carrier_nonempty w x
    have han : interfaceMarkAnchorTerm U.family t w q x ≤
        anchoredContactLoad U.family t w q := ENNReal.le_tsum x
    have hload := U.contactNormBound t htThreshold w q
    have hload' : anchoredContactLoad U.family t w q ≤ ENNReal.ofReal (f t) := by
      simpa [f, neg_mul] using hload
    have hsumBound : interfaceMarkAnchorTerm U.family t w q x ≤ ENNReal.ofReal (f t) :=
      han.trans hload'
    have hanchor : |U.family.coefficient w x| *
        Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4)) ≤ f t := by
      have heq : interfaceMarkAnchorTerm U.family t w q x =
          ENNReal.ofReal (|U.family.coefficient w x| *
            Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) := by
        simp [interfaceMarkAnchorTerm, hq, ENNReal.ofReal_mul (abs_nonneg _)]
      rw [heq] at hsumBound
      have hfpos : 0 ≤ f t := by positivity [f, U.normC_pos]
      exact (ENNReal.ofReal_le_ofReal_iff hfpos).mp hsumBound
    have hdecay : Real.exp (-(t * (U.family.mass w x : ℝ) / 4)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hm : 0 ≤ (U.family.mass w x : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg htpos hm]
    have hexp : Real.exp (-(t * (U.family.mass w x : ℝ))) =
        Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4)) *
          Real.exp (-(t * (U.family.mass w x : ℝ) / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp' : Real.exp (-t * (U.family.mass w x : ℝ)) =
        Real.exp (-(t * (U.family.mass w x : ℝ))) := by
      congr 1
      ring
    have hacteq : |contactActivity U.family t w x| =
        (|U.family.coefficient w x| *
          Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) *
            Real.exp (-(t * (U.family.mass w x : ℝ) / 4)) := by
      calc
        _ = |U.family.coefficient w x| *
            Real.exp (-t * (U.family.mass w x : ℝ)) := by
              simp [contactActivity, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ = |U.family.coefficient w x| *
            Real.exp (-(t * (U.family.mass w x : ℝ))) := by rw [hexp']
        _ = |U.family.coefficient w x| *
            (Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4)) *
              Real.exp (-(t * (U.family.mass w x : ℝ) / 4))) := by rw [hexp]
        _ = _ := by ring
    rw [hacteq]
    calc
      _ = (|U.family.coefficient w x| *
          Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) *
            Real.exp (-(t * (U.family.mass w x : ℝ) / 4)) := by ring
      _ ≤ (|U.family.coefficient w x| *
          Real.exp (-(3 * t * (U.family.mass w x : ℝ) / 4))) * 1 :=
          mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = _ := by ring
      _ ≤ f t := hanchor
      _ ≤ 1 := hB t htB
  have hterm (x : U.family.Label w) :
      (if p ∈ U.family.carrier w x then
        ENNReal.ofReal (interfacePositiveMarkWeight U.family t w x *
          Real.exp (c₀ * t * (U.family.mass w x : ℝ))) else 0) ≤
        ENNReal.ofReal 2 * interfaceMarkAnchorTerm U.family t w p x := by
    have hpoint := interfaceMarkTerm_le_anchor U.family t htpos w p x (hpointSmall x)
    have hexpArg : Real.exp (c₀ * t * (U.family.mass w x : ℝ)) =
        Real.exp (t * (U.family.mass w x : ℝ) / 8) := by
      congr 1
      norm_num [c₀]
      ring
    rw [hexpArg]
    exact hpoint
  calc
    _ ≤ ∑' x, ENNReal.ofReal 2 * interfaceMarkAnchorTerm U.family t w p x :=
      ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal 2 * anchoredContactLoad U.family t w p := by
      rw [ENNReal.tsum_mul_left, tsum_interfaceMarkAnchorTerm]
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (U.normC * Real.exp (-U.normc * t)) := by
      gcongr
      exact U.contactNormBound t htThreshold w p
    _ = ENNReal.ofReal (2 * U.normC * Real.exp (-U.normc * t)) := by
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring
    _ = ENNReal.ofReal (C * Real.exp (-c * t)) := by
      simp [C, c, mul_assoc]

end TiltedIsing.Impl.Interface

end
