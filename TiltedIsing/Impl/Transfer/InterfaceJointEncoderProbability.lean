-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoder
public import TiltedIsing.Impl.Interface.InterfaceImageMeasureProbability

/-! # The actual joint law is a probability measure for large `β`

Eq. (4.5) [`eq:interface-image-weight`]; Proposition 6.19 [`prop:physical-interface-law`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. For `β ≥ β₀` and `3 ≤ n` the
image law of tilings (`interfaceImageMeasure_isProbabilityMeasure`) and every complete
conditional history law over a reference surface (positive budget,
`interfacePerturbedPrimitiveLaw_of_positive_budget`) are probability measures; hence the diagonal
history law `interfaceJointMeasure` on the joint carrier is a probability measure, the junk branch of
`interfaceJointLaw` is not taken, and `interfaceJointLaw` is the diagonal history law.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The complete conditional history law over the reference of `M` is a probability measure as soon
as its normalizer is finite and nonzero. -/
theorem interfaceCompleteHistoryMeasure_isProbabilityMeasure {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (h0 : interfaceCompleteHistoryNormalizer U β hn M ≠ 0)
    (h1 : interfaceCompleteHistoryNormalizer U β hn M ≠ ∞) :
    IsProbabilityMeasure (interfaceCompleteHistoryMeasure U β hn M) := by
  refine ⟨?_⟩
  unfold interfaceCompleteHistoryMeasure
  rw [Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ X : InterfaceHistoryOf M,
      (interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X •
        Measure.dirac X) Set.univ =
        interfacePerturbedCompleteHistoryWeight U β hn M.1 M.2 (fun _ => True) X := by
    intro X
    simp
  simp_rw [h]
  simp only [smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 h1

/-- **The diagonal history law on the joint carrier is a probability measure for large `β`.**
With `β₀` the threshold of the positive budget, for every `β ≥ β₀`, every physical torus and
`3 ≤ n`, the push-forward of the image law of tilings and the complete history laws under the
encoder has total mass one. -/
theorem interfaceJointMeasure_isProbabilityMeasure {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)),
      IsProbabilityMeasure (interfaceJointMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn) := by
  obtain ⟨β₁, hβ₁⟩ := interfaceImageMeasure_isProbabilityMeasure U
  obtain ⟨β₂, hβ₂⟩ := interfacePerturbedPrimitiveLaw_of_positive_budget U
  refine ⟨max β₁ β₂, fun β hβ n Θ₁ Θ₂ hn => ?_⟩
  have hν := hβ₁ β ((le_max_left _ _).trans hβ) (Θ₁ := Θ₁) (Θ₂ := Θ₂) hn
  have hK : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      IsProbabilityMeasure (interfaceCompleteHistoryMeasure U β hn M) := fun M =>
    let h := hβ₂ β ((le_max_right _ _).trans hβ) (φ := interfaceReferenceSurface M)
      (hφ := sosPhysicalImageReference_monotone M) hn M.1 M.2
    interfaceCompleteHistoryMeasure_isProbabilityMeasure U β hn M h.1 h.2.1
  have : Finite (RootingVolumeTorusTiling n Θ₁ Θ₂) := (gammaCompatible_finite n Θ₁ Θ₂).to_subtype
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  refine ⟨?_⟩
  unfold interfaceJointMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have h : ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      (interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn {M} •
        (interfaceCompleteHistoryMeasure U β hn M).map (interfaceJointEncode U β M)) Set.univ =
        interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn {M} := by
    intro M
    have := hK M
    rw [Measure.smul_apply, Measure.map_apply (measurable_interfaceJointEncode U β M)
      MeasurableSet.univ]
    simp
  simp_rw [h]
  rw [tsum_fintype]
  have hs := sum_measure_singleton (μ := interfaceImageMeasure (Θ₁ := Θ₁) (Θ₂ := Θ₂) U β hn)
    (s := (Finset.univ : Finset (RootingVolumeTorusTiling n Θ₁ Θ₂)))
  rw [Finset.coe_univ] at hs
  rw [hs]
  exact hν.measure_univ

/-- **The joint law family is the diagonal history law for large `β` and `n ≥ 3`**: for every
admissible perturbation there is a threshold `β₀` such that for `β ≥ β₀` and every winding sequence
with `3 ≤ n` the junk branch of `interfaceJointLaw` is not taken. -/
theorem interfaceJointLaw_coe_of_large_beta {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)),
      (interfaceJointLaw U β θ₁ θ₂ Θ n : Measure InterfaceJointLimitConfiguration) =
        interfaceJointMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn := by
  obtain ⟨β₀, hβ₀⟩ := interfaceJointMeasure_isProbabilityMeasure U
  exact ⟨β₀, fun β hβ θ₁ θ₂ Θ n hn =>
    interfaceJointLaw_coe U β θ₁ θ₂ Θ n hn (hβ₀ β hβ hn)⟩

/-! ## Statement

Source: Proposition 6.19 [`prop:physical-interface-law`] (finite partition function when rooted;
the diagonal history law), `eq:interface-image-weight` eq. (4.5) [`eq:interface-image-weight`], the complete conditional history
law §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (the law of the complete geometric groups, positive budget).
Lean statement of `interfaceJointMeasure_isProbabilityMeasure`: for every admissible perturbation `U`
there is `β₀` such that for all `β ≥ β₀`, all physical tori `(n, Θ₁, Θ₂)` and `3 ≤ n`, the diagonal
history law `interfaceJointMeasure U β hn` on the joint carrier is a probability measure. Quantifier
order: `U`, then `β₀`, then `β`, then the torus (so `β₀` is independent of the torus, as in the
`interfaceImageMeasure_isProbabilityMeasure`). Constants: `β₀ = max β₁ β₂` of the two inputs.
Premises: none beyond the two theorems it consumes
(`interfaceImageMeasure_isProbabilityMeasure`; `interfacePerturbedPrimitiveLaw_of_positive_budget`).
This is a helper for the actual law family, not a source result; `interfaceJointLaw_coe_of_large_beta`
states that the junk branch of `interfaceJointLaw` is not taken for `β ≥ β₀`, `3 ≤ n`. -/

end

end TiltedIsing.Impl.Transfer

end
