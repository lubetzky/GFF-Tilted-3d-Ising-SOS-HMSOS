-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionFiniteMarks
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # The all-label conditional mark law and local finiteness -/

public section

namespace TiltedIsing.Impl.Interface

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {C₀ : ℕ} (F : InterfaceContactFamily C₀) (β : ℝ)
  (w : Option F.Sector) (I : Finset (F.Plaquette w))

theorem interfacePerturbedMarkProbability_mem_unitInterval (x : F.Label w) :
    interfacePerturbedMarkProbability F β w I x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold interfacePerturbedMarkProbability interfacePerturbedMarkIndicator contactIndicator
  have he := Real.exp_pos (-|contactActivity F β w x|)
  have he₁ : Real.exp (-|contactActivity F β w x|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  split_ifs <;> constructor <;> simp <;> linarith

theorem interfacePerturbedMarkProbability_le_weight (x : F.Label w) :
    interfacePerturbedMarkProbability F β w I x ≤ interfacePositiveMarkWeight F β w x := by
  classical
  let a := |contactActivity F β w x|
  have ha : 0 ≤ a := abs_nonneg _
  have h₁ : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
  have h₂ : a ≤ Real.exp a - 1 := by linarith [Real.add_one_le_exp a]
  change (1 - Real.exp (-a)) * interfacePerturbedMarkIndicator F β w I x ≤ Real.exp a - 1
  unfold interfacePerturbedMarkIndicator contactIndicator
  split_ifs <;> simp <;> linarith

private noncomputable def interfacePerturbedMarkCoordinateLaw (x : F.Label w) :
    Measure Bool :=
  bernoulliMeasure true false
    ⟨_, interfacePerturbedMarkProbability_mem_unitInterval F β w I x⟩

private instance (x : F.Label w) :
    IsProbabilityMeasure (interfacePerturbedMarkCoordinateLaw F β w I x) := by
  unfold interfacePerturbedMarkCoordinateLaw
  infer_instance

/-- The independent conditional Bernoulli marks over all contact labels (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]). -/
noncomputable def interfacePerturbedAllLabelMarks : Measure (F.Label w → Bool) :=
  Measure.infinitePi (interfacePerturbedMarkCoordinateLaw F β w I)

instance : IsProbabilityMeasure (interfacePerturbedAllLabelMarks F β w I) := by
  unfold interfacePerturbedAllLabelMarks
  infer_instance

theorem interfacePerturbedAllLabelMarks_coordinate (x : F.Label w) :
    interfacePerturbedAllLabelMarks F β w I {m | m x = true} =
      ENNReal.ofReal (interfacePerturbedMarkProbability F β w I x) := by
  change interfacePerturbedAllLabelMarks F β w I ((fun m => m x) ⁻¹' {true}) = _
  rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton true),
    interfacePerturbedAllLabelMarks, Measure.infinitePi_map_eval]
  unfold interfacePerturbedMarkCoordinateLaw
  rw [bernoulliMeasure_apply_of_mem_of_notMem _
    (measurableSet_singleton true) (by simp) (by simp)]
  apply congrArg (fun q : NNReal => (q : ENNReal))
  apply NNReal.eq
  exact (Real.coe_toNNReal _
    (interfacePerturbedMarkProbability_mem_unitInterval F β w I x).1).symm

theorem interfacePerturbedAllLabelMarks_independent :
    iIndepFun (fun x (m : F.Label w → Bool) => m x)
      (interfacePerturbedAllLabelMarks F β w I) := by
  exact iIndepFun_infinitePi (X := fun _ b => b) (fun _ => measurable_id)

/-- For large β, only finitely many marked labels touch any prescribed finite set of plaquettes,
almost surely (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]). The set can include changes in both copies. -/
theorem interfacePerturbedAllLabelMarks_ae_finite {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (w : Option U.family.Sector)
      (I D : Finset (U.family.Plaquette w)),
      ∀ᵐ m ∂interfacePerturbedAllLabelMarks U.family β w I,
        {x | m x = true ∧ ∃ p ∈ D, p ∈ U.family.carrier w x}.Finite := by
  classical
  obtain ⟨c₀, C, c, T, hc₀, _, _, hbudget⟩ := interfacePerturbedPositiveMarkBudgetBound U
  refine ⟨max T 0, ?_⟩
  intro β hβ w I D
  let : Countable (U.family.Label w) := U.family.countableLabel w
  let μ := interfacePerturbedAllLabelMarks U.family β w I
  let event := fun x : U.family.Label w =>
    {m : U.family.Label w → Bool | m x = true ∧ ∃ p ∈ D, p ∈ U.family.carrier w x}
  let load := fun (p : U.family.Plaquette w) (x : U.family.Label w) =>
    if p ∈ U.family.carrier w x then
      ENNReal.ofReal (interfacePositiveMarkWeight U.family β w x *
        Real.exp (c₀ * β * (U.family.mass w x : ℝ))) else 0
  change ∀ᵐ m ∂μ, {x | m ∈ event x}.Finite
  apply ae_finite_setOfPred_mem
  have hload (p : U.family.Plaquette w) :
      (∑' x, load p x) ≤ ENNReal.ofReal (C * Real.exp (-c * β)) :=
    hbudget β ((le_max_left _ _).trans hβ) w p
  have hprob (x : U.family.Label w) : μ (event x) ≤ ∑ p ∈ D, load p x := by
    by_cases htouch : ∃ p ∈ D, p ∈ U.family.carrier w x
    · obtain ⟨p, hp, hx⟩ := htouch
      have hevent : event x = {m | m x = true} := by
        ext m
        exact and_iff_left ⟨p, hp, hx⟩
      rw [hevent]
      change interfacePerturbedAllLabelMarks U.family β w I {m | m x = true} ≤ _
      rw [interfacePerturbedAllLabelMarks_coordinate]
      refine le_trans ?_ (Finset.single_le_sum (fun q _ => (bot_le : 0 ≤ load q x)) hp)
      simp only [load, ite_eq_left hx]
      apply ENNReal.ofReal_le_ofReal
      refine (interfacePerturbedMarkProbability_le_weight U.family β w I x).trans ?_
      have hpos : 0 ≤ interfacePositiveMarkWeight U.family β w x :=
        sub_nonneg.mpr (Real.one_le_exp_iff.mpr (abs_nonneg _))
      have hβpos := (le_max_right T 0).trans hβ
      simpa using mul_le_mul_of_nonneg_left
        (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ c₀ * β * (U.family.mass w x : ℝ))) hpos
    · have hevent : event x = ∅ := by ext m; simp [event, htouch]
      simp [hevent]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hprob)
  have hfin (S : Finset (U.family.Plaquette w)) :
      (∑' x, ∑ p ∈ S, load p x) ≠ ∞ := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hp ih =>
      simp only [Finset.sum_insert hp, ENNReal.tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hload p), ih⟩
  exact hfin D

/-- Keeping the same Bernoulli choices under finite label restriction eventually recovers the
whole marked set at a fixed set of changed faces, almost surely (the proof of Lemma 6.20 [`lem:interface-perturbed-positive-marks`]). -/
theorem interfacePerturbedAllLabelMarks_eventually_eq_on_changes {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (w : Option U.family.Sector)
      (I D : Finset (U.family.Plaquette w)),
      ∀ᵐ m ∂interfacePerturbedAllLabelMarks U.family β w I,
        ∀ᶠ J : Finset (U.family.Label w) in Filter.atTop,
          {x | x ∈ J ∧ m x = true ∧ ∃ p ∈ D, p ∈ U.family.carrier w x} =
          {x | m x = true ∧ ∃ p ∈ D, p ∈ U.family.carrier w x} := by
  classical
  obtain ⟨β₀, hβ₀⟩ := interfacePerturbedAllLabelMarks_ae_finite U
  refine ⟨β₀, fun β hβ w I D => ?_⟩
  filter_upwards [hβ₀ β hβ w I D] with m hm
  apply Filter.eventually_atTop.mpr
  refine ⟨hm.toFinset, fun J hJ => ?_⟩
  ext x
  refine ⟨fun hx => hx.2, fun hx => ⟨hJ ?_, hx⟩⟩
  exact hm.mem_toFinset.mpr hx

end TiltedIsing.Impl.Interface
