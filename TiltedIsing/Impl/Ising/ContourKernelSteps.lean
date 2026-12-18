-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimit

import Mathlib.Tactic
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Probability estimates used by the contour kernel

This file isolates the elementary probability steps in the contour-kernel argument in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. The contour-kernel law on the infinite matching
cylinder is not a Lean carrier, so the results below are explicitly conditional bridge
lemmas. In particular, they do not claim the four graph nodes as source results.
-/

@[expose] public section
noncomputable section

universe u v

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl

private theorem contourKernel_mass_hasSum {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : HasSum (fun x => μ.real {x}) 1 := by
  have h := ENNReal.hasSum_toReal μ.toPMF.tsum_coe_ne_top
  rw [← ENNReal.tsum_toReal_eq (fun x => μ.toPMF.apply_ne_top x), μ.toPMF.tsum_coe] at h
  simpa [Measure.real, Measure.toPMF_apply] using h

private theorem contourKernel_tv_summable {Ω : Type*} [Countable Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Summable (fun x => |μ.real {x} - ν.real {x}|) :=
  ((contourKernel_mass_hasSum μ).summable.sub
    (contourKernel_mass_hasSum ν).summable).abs

/-- The path-weight input used in the restriction estimate.  `switching` is the
total-variation cost of the exceptional alternating paths; `weighted_sum` is the source's
transfer-operator estimate with the factor `exp (α * size)`.  The definitions are for a
finite path set, as in a fixed finite cutoff gas (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
structure ContourKernelPathWeightBound (C₀ c₀ δ : ℝ)
    {Ω P : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (paths : Finset P) (weight size : P → ℝ) (exceptional : P → Prop)
    [DecidablePred exceptional]
    (windowCard : ℕ) (β α r κβ : ℝ) where
  weight_nonneg : ∀ p ∈ paths, 0 ≤ weight p
  size_nonneg : ∀ p ∈ paths, 0 ≤ size p
  size_lower : ∀ p ∈ paths, exceptional p → δ * r ≤ size p
  contractive : 0 ≤ κβ ∧ κβ < 1 / 2
  switching : jointLimitTV μ ν ≤
    ∑ p ∈ paths, (if exceptional p then weight p else 0)
  weighted_sum : ∑ p ∈ paths, weight p * Real.exp (α * size p) ≤
    C₀ * (windowCard : ℝ) * Real.exp (-c₀ * β) / (1 - κβ)

/-- **Conditional helper for `prop:ising-contour-kernel#restricted-gas-tv`.**

Statement (conditional helper, not the graph node):

```lean
theorem isingContourKernel_restrictedGasTV_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀)
    (hk : 0 < k)
    {Ω P : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (paths : Finset P) (weight size : P → ℝ) (exceptional : P → Prop)
    [DecidablePred exceptional]
    (windowCard : ℕ) (β α r κβ : ℝ)
    (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ μ ν paths weight size exceptional
      windowCard β α r κβ) :
    jointLimitTV μ ν ≤ 2 * C₀ * (windowCard : ℝ) *
      Real.exp (-(k * δ) * β * r)
```

- Absolute constants `C₀`, `c₀`, `k`, and `δ` precede the window, laws, cutoff paths and
  inverse temperature.
- `windowCard`, `β`, and `r` encode the finite set `A`, inverse temperature and radius.
- `hPath` records the switching bound, weighted path sum and size lower bound from the
  assigned `path-weight-bound` dependency plus the exit-size geometry.
- The conclusion is the window total-variation cost; `C₀` is uniform in the larger gas.

The factor `α ≥ k β` is the source choice `a = β/8`, with `k = 1/8`. -/
theorem isingContourKernel_restrictedGasTV_of_pathWeightBound
    (C₀ c₀ k δ : ℝ) (hC₀ : 0 ≤ C₀) (hc₀ : 0 ≤ c₀)
    (hk : 0 < k)
    {Ω P : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (paths : Finset P) (weight size : P → ℝ) (exceptional : P → Prop)
    [DecidablePred exceptional]
    (windowCard : ℕ) (β α r κβ : ℝ)
    (hβ : 0 ≤ β) (hα : k * β ≤ α)
    (hPath : ContourKernelPathWeightBound C₀ c₀ δ μ ν paths weight size exceptional
      windowCard β α r κβ) :
    jointLimitTV μ ν ≤ 2 * C₀ * (windowCard : ℝ) *
      Real.exp (-(k * δ) * β * r) := by
  have htail : ∑ p ∈ paths, (if exceptional p then weight p else 0) ≤
      Real.exp (-(k * δ) * β * r) *
        (∑ p ∈ paths, weight p * Real.exp (α * size p)) := by
    calc
      _ = ∑ p ∈ paths, (if exceptional p then weight p else 0) := by rfl
      _ ≤ ∑ p ∈ paths,
          Real.exp (-(k * δ) * β * r) * (weight p * Real.exp (α * size p)) := by
        apply Finset.sum_le_sum
        intro p hp
        by_cases he : exceptional p
        · simp only [if_pos he]
          have hsize := hPath.size_lower p hp he
          have hexp : Real.exp ((k * β) * (δ * r)) ≤
              Real.exp (α * size p) := by
            apply Real.exp_le_exp.mpr
            have hαsize := mul_le_mul_of_nonneg_right hα
              (hPath.size_nonneg p hp)
            have hsize' := mul_le_mul_of_nonneg_left hsize
              (mul_nonneg (le_of_lt hk) hβ)
            nlinarith
          have hprod : 1 ≤ Real.exp (-(k * δ) * β * r) *
              Real.exp (α * size p) := by
            have hcancel' : Real.exp (-(k * δ) * β * r) *
                Real.exp ((k * β) * (δ * r)) = 1 := by
              have hexponent : (-(k * δ) * β * r) + (k * β) * (δ * r) = 0 := by ring
              rw [← Real.exp_add, hexponent, Real.exp_zero]
            calc
              1 = Real.exp (-(k * δ) * β * r) *
                  Real.exp ((k * β) * (δ * r)) := hcancel'.symm
              _ ≤ Real.exp (-(k * δ) * β * r) * Real.exp (α * size p) :=
                mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos _))
          have hw := hPath.weight_nonneg p hp
          calc
            weight p = 1 * weight p := by ring
            _ ≤ (Real.exp (-(k * δ) * β * r) * Real.exp (α * size p)) * weight p :=
              mul_le_mul_of_nonneg_right hprod hw
            _ = Real.exp (-(k * δ) * β * r) *
                (weight p * Real.exp (α * size p)) := by ring
        · simp only [if_neg he]
          have hw := hPath.weight_nonneg p hp
          positivity
      _ = Real.exp (-(k * δ) * β * r) *
          (∑ p ∈ paths, weight p * Real.exp (α * size p)) := by rw [Finset.mul_sum]
  calc
    jointLimitTV μ ν ≤ ∑ p ∈ paths, (if exceptional p then weight p else 0) :=
      hPath.switching
    _ ≤ Real.exp (-(k * δ) * β * r) *
        (∑ p ∈ paths, weight p * Real.exp (α * size p)) := htail
    _ ≤ Real.exp (-(k * δ) * β * r) *
        (C₀ * (windowCard : ℝ) * Real.exp (-c₀ * β) / (1 - κβ)) :=
      mul_le_mul_of_nonneg_left hPath.weighted_sum (le_of_lt (Real.exp_pos _))
    _ ≤ 2 * C₀ * (windowCard : ℝ) * Real.exp (-(k * δ) * β * r) := by
      have hwindow : 0 ≤ C₀ * (windowCard : ℝ) := by positivity
      have hden : 0 < 1 - κβ := by linarith [hPath.contractive.2]
      have hdiv : 1 ≤ 2 * (1 - κβ) := by linarith [hPath.contractive.2]
      have hbase : 0 ≤ C₀ * (windowCard : ℝ) * Real.exp (-c₀ * β) := by positivity
      have hfrac : C₀ * (windowCard : ℝ) * Real.exp (-c₀ * β) / (1 - κβ) ≤
          2 * (C₀ * (windowCard : ℝ) * Real.exp (-c₀ * β)) := by
        apply (div_le_iff₀ hden).2
        nlinarith [mul_le_mul_of_nonneg_left hdiv hbase]
      have hexp : Real.exp (-c₀ * β) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc
        _ = Real.exp (-(k * δ) * β * r) *
            (C₀ * (windowCard : ℝ) * Real.exp (-c₀ * β) / (1 - κβ)) := by ring
        _ ≤ Real.exp (-(k * δ) * β * r) *
            (2 * (C₀ * (windowCard : ℝ) * Real.exp (-c₀ * β))) :=
          mul_le_mul_of_nonneg_left hfrac (le_of_lt (Real.exp_pos _))
        _ = 2 * (C₀ * (windowCard : ℝ) * Real.exp (-(k * δ) * β * r)) *
            Real.exp (-c₀ * β) := by ring
        _ ≤ 2 * (C₀ * (windowCard : ℝ) * Real.exp (-(k * δ) * β * r)) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring

/-- The two-cutoff comparison step from a common restricted gas. This is the triangle
inequality used in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem isingContourKernel_twoCutoffTV_of_commonRestriction
    {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν ρ : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (ε : ℝ)
    (hμ : jointLimitTV μ ρ ≤ ε) (hν : jointLimitTV ν ρ ≤ ε) :
    jointLimitTV μ ν ≤ 2 * ε := by
  have htri : jointLimitTV μ ν ≤ jointLimitTV μ ρ + jointLimitTV ρ ν := by
    unfold jointLimitTV
    calc
      (∑' a, |μ.real {a} - ν.real {a}|) ≤
          ∑' a, (|μ.real {a} - ρ.real {a}| + |ρ.real {a} - ν.real {a}|) :=
        (contourKernel_tv_summable μ ν).tsum_le_tsum
          (fun a => abs_sub_le _ _ _) 
          ((contourKernel_tv_summable μ ρ).add (contourKernel_tv_summable ρ ν))
      _ = (∑' a, |μ.real {a} - ρ.real {a}|) +
          ∑' a, |ρ.real {a} - ν.real {a}| :=
        (contourKernel_tv_summable μ ρ).tsum_add (contourKernel_tv_summable ρ ν)
  have hcomm : jointLimitTV ρ ν = jointLimitTV ν ρ := by
    unfold jointLimitTV
    congr 1
    funext a
    rw [abs_sub_comm]
  rw [hcomm] at htri
  linarith

/-- Conditional local-limit transfer for countable spin windows. The `JointLimitHypotheses`
carrier records local exhaustion and its approximation kernels; the result is the unique
coupling and its window limits. This is the measure-completion part of
the proof of Proposition 6.25 [`prop:ising-contour-kernel`], after the concrete contour laws are supplied.

Statement (conditional helper, not the graph node):

```lean
theorem isingContourKernel_localLimitExistence_of_jointLimitHypotheses
    {ι κ : Type u} {V W : Type v}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) :
    (∃! Q : Measure ((κ → W) × (ι → V)),
      IsProbabilityMeasure Q ∧ jointLimitLocally D.P Q) ∧
    (∀ Q : Measure ((κ → W) × (ι → V)), IsProbabilityMeasure Q → jointLimitLocally D.P Q →
      ∀ (A : Finset κ) (C : Finset ι),
        Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C)
          (jointLimitWindowLaw Q A C)) atTop (𝓝 0))
```

- The typeclass binders are the countable discrete windows used by the source.
- The fixed-`β` existence regime and cutoff exhaustion are encoded in the given `D`;
  specifically, `D.annealed` is the local approximation hypothesis that is proved from the
  contour estimate in the source.
- The unique local law and convergence in total variation are both conclusions.
- The contour-specific simultaneous filling reconstruction in the proof of Proposition 6.25 [`prop:ising-contour-kernel`] is still
  outside this abstract bridge declaration. -/
theorem isingContourKernel_localLimitExistence_of_jointLimitHypotheses
    {ι κ : Type u} {V W : Type v}
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W) :
    (∃! Q : Measure ((κ → W) × (ι → V)),
      IsProbabilityMeasure Q ∧ jointLimitLocally D.P Q) ∧
    (∀ Q : Measure ((κ → W) × (ι → V)), IsProbabilityMeasure Q → jointLimitLocally D.P Q →
      ∀ (A : Finset κ) (C : Finset ι),
        Tendsto (fun n => jointLimitTV (jointLimitWindowLaw (D.P n) A C)
          (jointLimitWindowLaw Q A C)) atTop (𝓝 0)) := by
  have h := jointLimit.{u, v, u, u} D
  refine ⟨?_, ?_⟩
  · rcases h with ⟨_, hrest⟩
    rcases hrest with ⟨huniq, _⟩
    exact huniq
  · rcases h with ⟨_, hrest⟩
    rcases hrest with ⟨_, hdata⟩
    intro Q hprob hlocal A C
    exact ((hdata Q hprob hlocal).1 A C).1

/-- Locality through a common radius-`r` restriction, stated in the total-variation form
used in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. The source-specific geometric fact that
both cutoffs agree with the same restricted gas is an input.

Statement (conditional helper, not the graph node):

```lean
theorem isingContourKernel_localityVersions_of_commonRestriction
    (C c : ℝ)
    {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν ρ : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (cardA : ℕ) (β r : ℝ)
    (hμ : jointLimitTV μ ρ ≤ C * cardA * Real.exp (-c * β * r))
    (hν : jointLimitTV ν ρ ≤ C * cardA * Real.exp (-c * β * r)) :
    jointLimitTV μ ν ≤ 2 * C * cardA * Real.exp (-c * β * r)
```

- Absolute `C,c` are quantified before both cutoff laws and the common restricted law.
- `cardA`, `β`, and `r` encode the finite window, temperature, and radius.
- `hμ,hν` are the two applications of the restricted-gas estimate to the same local law.
- The conclusion is their triangle-inequality comparison; periodic embedding, agreement of
  reference spins, and covariance of the limiting kernels still need their concrete carrier. -/
theorem isingContourKernel_localityVersions_of_commonRestriction
    (C c : ℝ)
    {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν ρ : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] (cardA : ℕ) (β r : ℝ)
    (hμ : jointLimitTV μ ρ ≤ C * cardA * Real.exp (-c * β * r))
    (hν : jointLimitTV ν ρ ≤ C * cardA * Real.exp (-c * β * r)) :
    jointLimitTV μ ν ≤ 2 * C * cardA * Real.exp (-c * β * r) := by
  have h := isingContourKernel_twoCutoffTV_of_commonRestriction μ ν ρ
    (C * cardA * Real.exp (-c * β * r)) hμ hν
  calc
    jointLimitTV μ ν ≤ 2 * (C * cardA * Real.exp (-c * β * r)) := h
    _ = 2 * C * cardA * Real.exp (-c * β * r) := by ring

/-- Covariance is controlled by a switching error in full-`ℓ¹` total variation, provided
the comparison law cancels the product of marginals. This is the elementary expectation
step in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem isingContourKernel_covariance_of_switching
    {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : Ω → ℝ) (ε : ℝ)
    (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hfb : ∀ x, |f x| ≤ Bf) (hgb : ∀ x, |g x| ≤ Bg)
    (hcancel : jointLimitCovariance μ f g =
      (∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν)
    (hTV : jointLimitTV μ ν ≤ ε) :
    |jointLimitCovariance μ f g| ≤ Bf * Bg * ε := by
  have hfg : ∀ x, |f x * g x| ≤ Bf * Bg := by
    intro x
    rw [abs_mul]
    exact mul_le_mul (hfb x) (hgb x) (abs_nonneg _) hBf
  have hInt := jointLimit_integral_sub_le_tv μ ν (fun x => f x * g x)
    (mul_nonneg hBf hBg) hfg
  rw [hcancel]
  exact hInt.trans (mul_le_mul_of_nonneg_left hTV (by positivity))

/-- Transfer conditional mixing of the local contour kernel to the joint local limit.
The `JointLimitHypotheses` carrier and its conditional-covariance condition are exactly the
annealed interface/spin setup of `lem:joint-limit`; see the proof of Proposition 6.25 [`prop:ising-contour-kernel`].
The contour-specific estimate needed to establish `hcond` remains the switching argument.

Statement (conditional helper, not the graph node):

```lean
theorem isingContourKernel_mixing_of_localKernelMixing
    {G ι κ : Type u} {V W : Type v}
    [Group G] [Countable G] [Infinite G] [MulAction G ι] [MulAction G κ]
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W)
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hQ : jointLimitLocally D.P Q)
    (hstat : ∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n)
    (hbase : JointLimitBaseMixing (G := G) D.baseLimit)
    (hcond : JointLimitConditionalMixing (G := G) D) :
    JointLimitMixing (G := G) Q
```

- `hbase` is mixing of the rooted reference limit; `hcond` is the conditional covariance
  decay for the spin kernel, and `hstat` is the source's common rerooting invariance.
- The conclusion is mixing of the joint local limit. The contour-specific factorization,
  switching estimate, and bounded-separation comparison from the proof of Proposition 6.25 [`prop:ising-contour-kernel`] are not proved by
  this transfer helper. -/
theorem isingContourKernel_mixing_of_localKernelMixing
    {G ι κ : Type u} {V W : Type v}
    [Group G] [Countable G] [Infinite G] [MulAction G ι] [MulAction G κ]
    [Countable ι] [Countable κ] [Countable V] [Countable W]
    [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    (D : JointLimitHypotheses ι κ V W)
    (Q : Measure ((κ → W) × (ι → V))) [IsProbabilityMeasure Q]
    (hQ : jointLimitLocally D.P Q)
    (hstat : ∀ (n : ℕ) (g : G), (D.P n).map (jointLimitTranslation g) = D.P n)
    (hbase : JointLimitBaseMixing (G := G) D.baseLimit)
    (hcond : JointLimitConditionalMixing (G := G) D) :
    JointLimitMixing (G := G) Q :=
  jointLimit_mixingTransfer D Q hQ hstat hbase hcond

end TiltedIsing.Impl.Ising
end
