-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryKolmogorov
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitJointConditioning
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # One winding-independent law from the coded window comparisons

The cutoff approximations are common to all admissible windings. The
whole window event errors give probability limits in total variation,
and the errors of the restriction identities vanish before extension.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open scoped Classical ENNReal lp
noncomputable section

private def WindowMass (X : Type*) : Set ℓ¹(X, ℝ) :=
  {f | (∀ x, 0 ≤ f x) ∧ ∑' x, f x = 1}

private theorem windowMass_closed (X : Type*) : IsClosed (WindowMass X) := by
  have h : IsClosed {f : ℓ¹(X, ℝ) | ∀ x, 0 ≤ f x} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun x : X =>
        isClosed_le (continuous_const (y := (0 : ℝ)))
          (lp.lipschitzWith_one_eval (E := fun _ : X => ℝ) 1 x).continuous
  exact h.inter (isClosed_eq (lp.tsumCLM ℝ X ℝ).continuous continuous_const)

private theorem windowProbabilityLimit_of_cauchy {X : Type*} [Countable X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : ℕ → Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    (h : ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ m ≥ N, jointLimitTV (μ n) (μ m) < ε) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0) := by
  have hm (ρ : Measure X) [IsProbabilityMeasure ρ] :
      HasSum (fun x => ρ.real {x}) 1 := by
    have hs := ENNReal.hasSum_toReal ρ.toPMF.tsum_coe_ne_top
    rw [← ENNReal.tsum_toReal_eq (fun _ => ρ.toPMF.apply_ne_top _), ρ.toPMF.tsum_coe] at hs
    simpa [Measure.real, Measure.toPMF_apply] using hs
  let mass (ρ : Measure X) [IsProbabilityMeasure ρ] : WindowMass X :=
    ⟨⟨fun x => ρ.real {x}, by
      apply memℓp_gen
      simpa only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs,
        abs_of_nonneg (measureReal_nonneg : 0 ≤ ρ.real {_})] using (hm ρ).summable⟩,
      fun _ => measureReal_nonneg, (hm ρ).tsum_eq⟩
  have hdist (ρ σ : Measure X) [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ] :
      dist (mass ρ) (mass σ) = jointLimitTV ρ σ := by
    rw [Subtype.dist_eq, dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num)]
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div_one, lp.coeFn_sub, Pi.sub_apply,
      Real.norm_eq_abs]
    rfl
  let : CompleteSpace (WindowMass X) := (windowMass_closed X).completeSpace_coe
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.mpr (by simpa only [hdist] using h :
      ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (mass (μ n)) (mass (μ m)) < ε))
  let p : PMF X := ⟨fun x => ENNReal.ofReal (f.val x), ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg f.property.1 f.val.2.summable_of_one,
      f.property.2, ENNReal.ofReal_one])⟩
  refine ⟨p.toMeasure, inferInstance, ?_⟩
  have he : mass p.toMeasure = f := by
    apply Subtype.ext
    apply lp.ext
    funext x
    change (p.toMeasure {x}).toReal = f.val x
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x)]
    exact ENNReal.toReal_ofReal (f.property.1 x)
  rw [← he] at hf
  simpa only [hdist] using (tendsto_iff_dist_tendsto_zero.mp hf)

private theorem eventDifference_le_tv {X : Type*} [Countable X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (E : Set X) :
    |μ.real E - ν.real E| ≤ jointLimitTV μ ν := by
  have h := jointLimit_integral_sub_le_tv μ ν (E.indicator 1) zero_le_one (fun x => by
    by_cases hx : x ∈ E <;> simp [hx])
  simpa only [integral_indicator_one (MeasurableSet.of_discrete (s := E)), one_mul] using h

/-- Total variation convergence implies convergence of every real event
probability on the discrete window alphabet. -/
theorem sosHistoryRealEvent_tendsto_of_tv {X : Type*} [Countable X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) [∀ n, IsProbabilityMeasure (μ n)]
    [IsProbabilityMeasure ν] (h : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (E : Set X) : Tendsto (fun n => (μ n).real E) atTop (𝓝 (ν.real E)) :=
  tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg)
      (fun n => by simpa only [Real.dist_eq] using eventDifference_le_tv (μ n) ν E) h)

/-- A common sequence of cutoff approximants with vanishing uniform
event error determines one probability law for all winding sequences.
The volume threshold in the error bound may depend on the winding. -/
theorem sosHistoryWindowLimit_of_eventBounds {S X : Type*} [Nonempty S] [Countable X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X]
    (P : S → ℕ → Measure X) [∀ s n, IsProbabilityMeasure (P s n)]
    (K : ℕ → Measure X) (δ : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0))
    (herror : ∀ s r ε, 0 < ε → ∀ᶠ n in atTop,
      ∀ E : Set X, |(P s n).real E - (K r).real E| ≤ δ r + ε) :
    ∃ ν : Measure X, IsProbabilityMeasure ν ∧
      ∀ s, Tendsto (fun n => jointLimitTV (P s n) ν) atTop (𝓝 0) := by
  let s₀ : S := Classical.choice inferInstance
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ r, δ r < ε :=
    (hδ.eventually (Iio_mem_nhds hε)).exists
  have hc : ∀ ε > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ m ≥ N, jointLimitTV (P s₀ n) (P s₀ m) < ε := by
    intro ε hε
    obtain ⟨r, hr⟩ := hsmall (ε / 16) (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (herror s₀ r (ε / 16) (by positivity))
    refine ⟨N, fun n hn m hm => ?_⟩
    have hb := hmsosJointLimitTV_le_two_of_event_bound (P s₀ n) (P s₀ m)
      (2 * (δ r + ε / 16)) (fun E => calc
        _ ≤ |(P s₀ n).real E - (K r).real E| + |(K r).real E - (P s₀ m).real E| :=
          abs_sub_le _ _ _
        _ ≤ _ := by linarith [hN n hn E, (abs_sub_comm _ _).le.trans (hN m hm E)])
    linarith
  obtain ⟨ν, hν, hlim⟩ := windowProbabilityLimit_of_cauchy (P s₀) hc
  let := hν
  refine ⟨ν, hν, fun s => ?_⟩
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall (fun _ => hb.trans_le (tsum_nonneg fun _ => abs_nonneg _)), ?_⟩
  intro ε hε
  obtain ⟨r, hr⟩ := hsmall (ε / 16) (by positivity)
  have hcmp (E : Set X) : |ν.real E - (K r).real E| ≤ δ r + ε / 16 := by
    apply le_of_tendsto
      (((sosHistoryRealEvent_tendsto_of_tv (P s₀) ν hlim E).sub tendsto_const_nhds).abs)
    exact (herror s₀ r (ε / 16) (by positivity)).mono fun _ hn => hn E
  filter_upwards [herror s r (ε / 16) (by positivity)] with n hn
  have hb := hmsosJointLimitTV_le_two_of_event_bound (P s n) ν
    (2 * (δ r + ε / 16)) (fun E => calc
      _ ≤ |(P s n).real E - (K r).real E| + |(K r).real E - ν.real E| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [hn E, (abs_sub_comm _ _).le.trans (hcmp E)])
  linarith

section Projective
variable {S I : Type*} [Nonempty S] [Countable I] {V : I → Type*}
    [∀ i, Countable (V i)] [∀ i, Nonempty (V i)]
    [∀ i, TopologicalSpace (V i)] [∀ i, DiscreteTopology (V i)]
    [∀ i, MeasurableSpace (V i)] [∀ i, DiscreteMeasurableSpace (V i)]

/-- When the finite-volume codes are already defined on one countable
record space, their total-variation limits are projective by their
exact finite-volume restrictions. -/
theorem sosHistoryCodeLimit_of_marginalLimits
    (P : S → ℕ → Measure (∀ i, V i)) [∀ s n, IsProbabilityMeasure (P s n)]
    (hlim : ∀ A : Finset I, ∃ ν : Measure (∀ i : A, V i), IsProbabilityMeasure ν ∧
      ∀ s, Tendsto (fun n => jointLimitTV ((P s n).map A.restrict) ν) atTop (𝓝 0)) :
    ∃! Q : Measure (∀ i, V i), IsProbabilityMeasure Q ∧
      ∀ s (A : Finset I), Tendsto (fun n => jointLimitTV ((P s n).map A.restrict)
        (Q.map A.restrict)) atTop (𝓝 0) := by
  let m (s : S) (A : Finset I) (n : ℕ) := (P s n).map A.restrict
  let : ∀ s A n, IsProbabilityMeasure (m s A n) := fun s A n =>
    (Measure.isProbabilityMeasure_map_iff (Finset.measurable_restrict A).aemeasurable).mpr inferInstance
  choose p hprob hp using hlim
  let : ∀ A, IsProbabilityMeasure (p A) := hprob
  let s₀ : S := Classical.choice inferInstance
  have hc : IsProjectiveMeasureFamily p := by
    intro A B h
    apply Measure.ext_of_measureReal_singleton
    intro x
    have hf : Measurable (Finset.restrict₂ (π := V) h) := measurable_of_countable _
    have he (n : ℕ) : (m s₀ A n).real (Finset.restrict₂ h ⁻¹' {x}) = (m s₀ B n).real {x} := by
      rw [← map_measureReal_apply hf (measurableSet_singleton _)]
      have hm : (m s₀ A n).map (Finset.restrict₂ h) = m s₀ B n := by
        unfold m
        rw [Measure.map_map hf (Finset.measurable_restrict A)]
        rfl
      rw [hm]
    rw [map_measureReal_apply hf (measurableSet_singleton x)]
    exact tendsto_nhds_unique
      (sosHistoryRealEvent_tendsto_of_tv (m s₀ B) (p B) (hp B s₀) {x})
      ((sosHistoryRealEvent_tendsto_of_tv (m s₀ A) (p A) (hp A s₀)
        (Finset.restrict₂ h ⁻¹' {x})).congr he)
  obtain ⟨Q, hQ, hu⟩ := sosHistoryCode_kolmogorovExtension p hc
  refine ⟨Q, ⟨hQ.isProbabilityMeasure, fun s A => ?_⟩, ?_⟩
  · rw [hQ A]
    exact hp A s
  · intro R hR
    let := hR.1
    apply hu
    intro A
    exact jointLimit_unique_of_tv (m s₀ A) (R.map A.restrict) (p A)
      (hR.2 s₀ A) (hp A s₀)

end Projective

end
end TiltedIsing.Impl.Transfer
end
