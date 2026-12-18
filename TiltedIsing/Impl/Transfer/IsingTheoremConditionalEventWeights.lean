-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalRootedCutoff
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Relative weight errors and Gibbs event probabilities -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing
open scoped ENNReal

/-- The discrete probability law from a nonnegative, summable Boltzmann weight
with positive sum. The observation may identify multiple configurations. -/
def isingLawOfWeights {α Ω : Type*} [MeasurableSpace Ω]
    (w : α → ℝ) (obs : α → Ω) : Measure Ω :=
  (∑' a, ENNReal.ofReal (w a))⁻¹ •
    Measure.sum (fun a => ENNReal.ofReal (w a) • Measure.dirac (obs a))

theorem isingLawOfWeights_apply {α Ω : Type*} [MeasurableSpace Ω]
    (w : α → ℝ) (obs : α → Ω) (E : Set Ω) (hE : MeasurableSet E) :
    isingLawOfWeights w obs E =
      (∑' a, ENNReal.ofReal (w a))⁻¹ *
        ∑' a, E.indicator (fun _ => ENNReal.ofReal (w a)) (obs a) := by
  classical
  simp only [isingLawOfWeights, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE,
    Measure.dirac_apply' _ hE]
  congr 1
  apply tsum_congr
  intro a
  by_cases ha : obs a ∈ E <;> simp [ha]

theorem isingLawOfWeights_real_apply {α Ω : Type*} [MeasurableSpace Ω]
    (w : α → ℝ) (obs : α → Ω) (E : Set Ω) (hE : MeasurableSet E)
    (hw : ∀ a, 0 ≤ w a) (hs : Summable w) :
    (isingLawOfWeights w obs).real E =
      (∑' a, (obs ⁻¹' E).indicator w a) / (∑' a, w a) := by
  classical
  have hsub : ∀ a, 0 ≤ (obs ⁻¹' E).indicator w a :=
    fun a => Set.indicator_nonneg (fun _ _ => hw _) _
  have hss : Summable ((obs ⁻¹' E).indicator w) :=
    Summable.of_nonneg_of_le hsub (fun a => Set.indicator_le_self' (fun _ _ => hw _) a) hs
  have heq (a : α) :
      E.indicator (fun _ => ENNReal.ofReal (w a)) (obs a) =
        ENNReal.ofReal ((obs ⁻¹' E).indicator w a) := by
    by_cases ha : obs a ∈ E <;> simp [ha]
  unfold Measure.real
  rw [isingLawOfWeights_apply w obs E hE]
  simp_rw [heq, ← ENNReal.ofReal_tsum_of_nonneg hsub hss,
    ← ENNReal.ofReal_tsum_of_nonneg hw hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (tsum_nonneg hw), ENNReal.toReal_ofReal (tsum_nonneg hsub)]
  ring

theorem isingLawOfWeights_probability {α Ω : Type*} [MeasurableSpace Ω]
    (w : α → ℝ) (obs : α → Ω) (hw : ∀ a, 0 ≤ w a) (hs : Summable w)
    (hp : 0 < ∑' a, w a) :
    IsProbabilityMeasure (isingLawOfWeights w obs) := by
  constructor
  rw [isingLawOfWeights_apply _ _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ]
  exact ENNReal.inv_mul_cancel (by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw hs]
    exact (ENNReal.ofReal_pos.mpr hp).ne') hs.tsum_ofReal_ne_top

/-- The weight-law representation of the Gibbs law on the whole carrier. -/
theorem isingLawOfWeights_exp_energy {α Ω : Type*} [MeasurableSpace Ω]
    (E : α → ℝ) (obs : α → Ω) (β : ℝ) :
    gibbsLaw (Set.univ : Set α) E obs β =
      isingLawOfWeights (fun a => Real.exp (-β * E a)) obs := by
  classical
  unfold gibbsLaw isingLawOfWeights
  let e := Equiv.Set.univ α
  have ht := e.tsum_eq (fun a : α => ENNReal.ofReal (Real.exp (-β * E a)))
  rw [show (∑' a : (Set.univ : Set α), ENNReal.ofReal (Real.exp (-β * E a))) =
    (∑' a : α, ENNReal.ofReal (Real.exp (-β * E a))) from ht]
  congr 1
  ext A hA
  simp only [Measure.sum_apply _ hA]
  exact e.tsum_eq (fun a : α => (ENNReal.ofReal (Real.exp (-β * E a)) • Measure.dirac (obs a)) A)

/-- Subtracting the infinite-height partition and adding it back bounds
the probability error of any rooted event. This version uses twice the
relative ℓ¹ error and suffices for local convergence. -/
theorem isingEventTV_of_relativeWeightError {α Ω : Type*} [MeasurableSpace Ω]
    (f g : α → ℝ) (obs : α → Ω)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a)
    (hs : Summable f) (ht : Summable g)
    (hS : 0 < ∑' a, f a) (hT : 0 < ∑' a, g a) :
    InterfaceEventTotalVariationBound (isingLawOfWeights f obs) (isingLawOfWeights g obs)
      (2 * ((∑' a, |f a - g a|) / ∑' a, g a)) := by
  classical
  intro E hE
  rw [show (isingLawOfWeights f obs E).toReal = (isingLawOfWeights f obs).real E from rfl,
    show (isingLawOfWeights g obs E).toReal = (isingLawOfWeights g obs).real E from rfl,
    isingLawOfWeights_real_apply f obs E hE hf hs,
    isingLawOfWeights_real_apply g obs E hE hg ht]
  let A := obs ⁻¹' E
  let S := ∑' a, f a
  let T := ∑' a, g a
  let D := ∑' a, |f a - g a|
  let F := ∑' a, A.indicator f a
  let G := ∑' a, A.indicator g a
  have hd : Summable (fun a => |f a - g a|) := by
    simpa only [Real.norm_eq_abs] using (hs.sub ht).norm
  have hfA : Summable (A.indicator f) := hs.indicator _
  have hgA : Summable (A.indicator g) := ht.indicator _
  have hF0 : 0 ≤ F := tsum_nonneg fun a => Set.indicator_nonneg (fun _ _ => hf _) a
  have hF : F ≤ S := hfA.tsum_le_tsum (fun a => Set.indicator_le_self' (fun _ _ => hf _) a) hs
  have hST : |T - S| ≤ D := by
    rw [← ht.tsum_sub hs]
    calc
      _ ≤ ∑' a, |g a - f a| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (ht.sub hs).norm
      _ = D := tsum_congr (fun a => abs_sub_comm _ _)
  have hFG : |F - G| ≤ D := by
    rw [← hfA.tsum_sub hgA]
    have h := (hfA.sub hgA).norm
    have hle (a : α) : ‖A.indicator f a - A.indicator g a‖ ≤ |f a - g a| := by
      by_cases ha : a ∈ A <;> simp [ha, Real.norm_eq_abs, abs_nonneg]
    calc
      _ ≤ ∑' a, ‖A.indicator f a - A.indicator g a‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm h
      _ ≤ D := h.tsum_le_tsum hle hd
  change |F / S - G / T| ≤ 2 * (D / T)
  have hS' : 0 < S := hS
  have hT' : 0 < T := hT
  have heq : F / S - G / T = (F - G) / T + (F / S) * ((T - S) / T) := by
    field_simp [hS'.ne', hT'.ne']
    ring
  have hquot : F / S ≤ 1 := (div_le_iff₀ hS).mpr (by simpa using hF)
  rw [heq]
  calc
    _ ≤ |(F - G) / T| + |(F / S) * ((T - S) / T)| := abs_add_le _ _
    _ = |F - G| / T + (F / S) * (|T - S| / T) := by
      have h₁ : |(F - G) / T| = |F - G| / T := by rw [abs_div, abs_of_pos hT']
      have h₂ : |(T - S) / T| = |T - S| / T := by rw [abs_div, abs_of_pos hT']
      rw [h₁, abs_mul, h₂, abs_of_nonneg (div_nonneg hF0 hS'.le)]
    _ ≤ D / T + 1 * (D / T) := by
      exact add_le_add (div_le_div_of_nonneg_right hFG hT.le)
        (mul_le_mul hquot (div_le_div_of_nonneg_right hST hT.le)
          (div_nonneg (abs_nonneg _) hT.le) zero_le_one)
    _ = 2 * (D / T) := by ring

end TiltedIsing.Impl.Transfer
end
