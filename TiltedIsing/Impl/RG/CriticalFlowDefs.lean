-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic
public import TiltedIsing.Impl.RG.PhysicalParameterChartLocalInverse

/-!
# Critical-flow definitions and source identities

The definitions and displays in this module follow §5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`], and §5.4.3 [`sec:physical-matching`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators
open scoped ContDiff NNReal

/-! ### Lemma 5.22 [`lem:reference-history-derivatives`], §5.4.1 [`sec:infrared-scales`] -/

/-- The source beta display, including its value after substitution of the causal reference
normalization history. The nonzero denominator is the formula's well-definedness condition. -/
theorem normalizedReferenceBeta_sourceFormula
    (J : ReferenceNormalizationJet)
    (z : ℕ → ℝ)
    (b4 : ∀ j : ℕ, (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ)
    (j : ℕ)
    (R : ReferenceNormalizationRecursion J)
    (hden : 1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => z i.1) ≠ 0)
    (hdenR : 1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1) ≠ 0) :
    referenceBetaAtHistories J z b4 j hden =
        (J.lambda j + b4 j (fun i => J.lambda i.1) (fun i => z i.1)) /
          (1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => z i.1)) ^ 2 -
          J.lambda j ∧
      normalizedReferenceBeta J R b4 j hdenR =
        (J.lambda j + b4 j (fun i => J.lambda i.1) (fun i => R.z i.1)) /
          (1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1)) ^ 2 -
          J.lambda j := by
  exact ⟨rfl, rfl⟩

/-! ### `eq:critical-flow-recursion`, §5.4.2 [`sec:critical-flow`] -/

/-- The normalized constant jet (the source constant jet divided by `s_j`) and the linear
quadratic jet, with their distinct Fermi labels retained as finite index types
(§5.4.2 [`sec:critical-flow`]). -/
abbrev CriticalNuJet (Iν : Type*) := Iν → ℂ
abbrev CriticalVJet (Iv : Type*) := Iv → ℂ

/-- Full histories of the labelled quadratic jets. -/
abbrev CriticalQuadraticHistory (Iν Iv : Type*) :=
  ℕ → (CriticalNuJet Iν × CriticalVJet Iv)
abbrev CriticalQuarticHistory := ℕ → ℝ

/-- The scale-dependent flow rules after eliminating the reference normalization.
The generated relevant and marginal terms are full Fermi-labelled complex jets, as are
`ν_j` and `v_j` in the source recursion. `z` remains the real causal normalization history, and
`quarticBeta` is the real normalized quartic beta function. -/
structure CriticalFlowRules (Iν Iv : Type*) [Fintype Iν] [Fintype Iv] where
  z : CriticalQuarticHistory → ℕ → ℝ
  generatedNu : ℕ → CriticalQuadraticHistory Iν Iv → CriticalQuarticHistory → CriticalNuJet Iν
  generatedV : ℕ → CriticalQuadraticHistory Iν Iv → CriticalQuarticHistory → CriticalVJet Iv
  quarticBeta : ℕ → CriticalQuadraticHistory Iν Iv → CriticalQuarticHistory → ℝ

/-- The exact unextracted updates of the relevant and marginal quadratic jets. These retain
the propagation factors `2/(1+z_{j+1})` and `1/(1+z_{j+1})` from §5.4.2 [`sec:critical-flow`] and act
componentwise on the Fermi-labelled complex jets. -/
noncomputable def exactNuUpdate {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (R : CriticalFlowRules Iν Iv) (j : ℕ)
    (q : CriticalQuadraticHistory Iν Iv) (lambda : CriticalQuarticHistory) : CriticalNuJet Iν :=
  (((2 / (1 + R.z lambda (j + 1)) : ℝ) : ℂ) • (q j).1) + R.generatedNu j q lambda

noncomputable def exactVUpdate {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (R : CriticalFlowRules Iν Iv) (j : ℕ)
    (q : CriticalQuadraticHistory Iν Iv) (lambda : CriticalQuarticHistory) : CriticalVJet Iv :=
  (((1 / (1 + R.z lambda (j + 1)) : ℝ) : ℂ) • (q j).2) + R.generatedV j q lambda

/-- A trajectory of the exact history-dependent flow. Its update equations retain the scalar
normalization factors; the source recursion is proved after extracting their drift. -/
structure CriticalFlowTrajectory {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (R : CriticalFlowRules Iν Iv) where
  q : CriticalQuadraticHistory Iν Iv
  lambda : CriticalQuarticHistory
  exactStep : ∀ j,
    (q (j + 1)).1 = exactNuUpdate R j q lambda ∧
      (q (j + 1)).2 = exactVUpdate R j q lambda ∧
      lambda (j + 1) = lambda j + R.quarticBeta j q lambda

/-- The relevant correction is the exact-flow difference from engineering scaling, evaluated
on the complete histories. Thus it contains both generated jets and the normalization drift. -/
noncomputable def criticalFnu {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (R : CriticalFlowRules Iν Iv) (j : ℕ)
    (q : CriticalQuadraticHistory Iν Iv) (lambda : CriticalQuarticHistory) : CriticalNuJet Iν :=
  exactNuUpdate R j q lambda - (2 : ℂ) • (q j).1

/-- The marginal quadratic correction includes its normalization drift and generated jet. -/
noncomputable def criticalFv {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (R : CriticalFlowRules Iν Iv) (j : ℕ)
    (q : CriticalQuadraticHistory Iν Iv) (lambda : CriticalQuarticHistory) : CriticalVJet Iv :=
  exactVUpdate R j q lambda - (1 : ℂ) • (q j).2

/-- The quartic correction is exactly the normalized quartic beta function `B_j^λ`. -/
noncomputable def criticalFlambda {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (R : CriticalFlowRules Iν Iv) (j : ℕ)
    (q : CriticalQuadraticHistory Iν Iv) (lambda : CriticalQuarticHistory) : ℝ :=
  R.quarticBeta j q lambda

/-- The source's critical-flow recursion on full quadratic and quartic histories. The exact
updates in `CriticalFlowTrajectory.exactStep` are rewritten by defining each correction as the
exact-flow difference (§5.4.2 [`sec:critical-flow`]). -/
theorem criticalFlowRecursion_sourceFormula {Iν Iv : Type*} [Fintype Iν] [Fintype Iv]
    (R : CriticalFlowRules Iν Iv)
    (T : CriticalFlowTrajectory R) (j : ℕ) :
    (T.q (j + 1)).1 = (2 : ℂ) • (T.q j).1 + criticalFnu R j T.q T.lambda ∧
      (T.q (j + 1)).2 = (1 : ℂ) • (T.q j).2 + criticalFv R j T.q T.lambda ∧
      T.lambda (j + 1) = T.lambda j + criticalFlambda R j T.q T.lambda := by
  rcases T.exactStep j with ⟨hν, hv, hquartic⟩
  refine ⟨?_, ?_, ?_⟩
  · calc
      (T.q (j + 1)).1 = exactNuUpdate R j T.q T.lambda := hν
      _ = (2 : ℂ) • (T.q j).1 + criticalFnu R j T.q T.lambda := by
        rw [criticalFnu]
        ext i
        simp
  · calc
      (T.q (j + 1)).2 = exactVUpdate R j T.q T.lambda := hv
      _ = (1 : ℂ) • (T.q j).2 + criticalFv R j T.q T.lambda := by
        rw [criticalFv]
        ext i
        simp
  · simpa [criticalFlambda] using hquartic

/-! ### `sec:critical-flow#history-exponents`, §5.4.2 [`sec:critical-flow`] -/

/-- The fixed history exponents `r=1/8`, `θ=1/2`, and `ϑ=3/4`, with the strict ordering
`2r < θ < ϑ` used in the real-variable derivative estimate (§5.4.2 [`sec:critical-flow`]). -/
theorem criticalFlowHistoryExponents_sourceChoice :
    criticalHistoryExponent = (1 / 8 : ℝ) ∧
      criticalHistoryHalfLossExponent = (1 / 2 : ℝ) ∧
      shortMemoryExponent = (3 / 4 : ℝ) ∧
      2 * criticalHistoryExponent < criticalHistoryHalfLossExponent ∧
        criticalHistoryHalfLossExponent < shortMemoryExponent := by
  norm_num [criticalHistoryExponent, criticalHistoryHalfLossExponent, shortMemoryExponent]

/-! ### `eq:physical-parameter-chart`, §5.4.3 [`sec:physical-matching`] -/

/-- The parameters of the physical chart are `(y₀,y₁) ∈ ℂ × ℂ²`; the two entries of `y₁`
are the real-coordinate derivatives in the directions `1` and `I` (the identification
`ℂ ≃ ℝ²` in §5.4.3 [`sec:physical-matching`]). -/
abbrev PhysicalChartParameter := ℂ × (ℂ × ℂ)

/-- The physical momentum `p(y)=π(s₀y₀)` on the inverse chart domain
(eq. (5.20) [`eq:physical-parameter-chart`]). -/
noncomputable def physicalChartPosition (π : ℂ → ℂ) (s₀ : {x : ℝ // 0 < x})
    (y : PhysicalChartParameter) : ℂ :=
  π ((s₀.1 : ℂ) * y.1)

/-- The two real-coordinate derivatives of the bare dispersion, represented as a pair in
`ℂ²` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def bareGradientCoordinates (D : BareDispersion) (p : ℂ) : ℂ × ℂ :=
  (fderiv ℝ D.μ p (1 : ℂ), fderiv ℝ D.μ p Complex.I)

/-- The moving linear coefficient `ℓ(y)=∇μ(p(y))-y₁` on the inverse chart domain
(eq. (5.20) [`eq:physical-parameter-chart`]). -/
noncomputable def physicalChartLinearCoefficient (D : BareDispersion) (π : ℂ → ℂ)
    (s₀ : {x : ℝ // 0 < x}) (y : PhysicalChartParameter) : ℂ × ℂ :=
  bareGradientCoordinates D (physicalChartPosition π s₀ y) - y.2

/-- The local inverse data used to build the source's physical parameter chart. -/
structure PhysicalParameterLocalInverseData (D : BareDispersion) (p₀ : ℂ) where
  U : Set ℂ
  V : Set ℂ
  π : ℂ → ℂ
  U_open : IsOpen U
  V_open : IsOpen V
  p₀_mem : p₀ ∈ U
  zero_mem : (0 : ℂ) ∈ V
  smoothAtZero : ContDiffAt ℝ ∞ π 0
  π_zero : π 0 = p₀
  leftInverse : ∀ z ∈ U, π (D.μ z) = z
  rightInverse : ∀ w ∈ V, D.μ (π w) = w
  uniquePreimage : ∀ w ∈ V, ∀ z ∈ U, D.μ z = w → z = π w

/-- The local inverse theorem makes the source chart's inverse data available. -/
theorem physicalParameterLocalInverseData_nonempty
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    Nonempty (PhysicalParameterLocalInverseData D p₀) := by
  rcases physicalParameterChart_localInverse D p₀ hp₀ with
    ⟨U, V, hU, hV, hpU, h0V, π, hπsmooth, hπzero, hleft, hright, hinj⟩
  exact ⟨⟨U, V, π, hU, hV, hpU, h0V, hπsmooth, hπzero, hleft, hright, hinj⟩⟩

/-! #### The canonical inverse chart 

The source's inverse `π` is "the unique point near `p⁰` at which `μ` takes the value `w`"
(§5.4.3 [`sec:physical-matching`]). It is canonical: we take the ball `U = B(p₀, r)` with the
canonical radius `r` below, the image `V = μ(U)`, and `π = (μ|_U)⁻¹` (`Function.invFunOn`). On `U`
the map `μ` approximates its differential `Dμ(p₀)` with constant `1/(2‖Dμ(p₀)⁻¹‖)`
(`ApproximatesLinearOn`), whence injectivity, openness of `V`, smoothness of `π` at `0`, and the
quantitative inclusion `B(0, r/(2‖Dμ(p₀)⁻¹‖)) ⊆ V`. -/

/-- The norm `‖Dμ(p₀)⁻¹‖` of the inverse real differential at `p₀`, with the inverse taken by
`ContinuousLinearMap.inverse` (§5.4.3 [`sec:physical-matching`]). -/
noncomputable def physicalParameterInverseNorm (D : BareDispersion) (p₀ : ℂ) : ℝ :=
  ‖(fderiv ℝ D.μ p₀).inverse‖

/-- The radii `ρ ∈ (0,1]` on whose ball the real differential of `μ` stays within
`1/(2‖Dμ(p₀)⁻¹‖)` of `Dμ(p₀)`. -/
def physicalParameterInverseRadiusSet (D : BareDispersion) (p₀ : ℂ) : Set ℝ :=
  {ρ | 0 < ρ ∧ ρ ≤ 1 ∧ ∀ z ∈ Metric.ball p₀ ρ,
    ‖fderiv ℝ D.μ z - fderiv ℝ D.μ p₀‖ ≤ 1 / (2 * physicalParameterInverseNorm D p₀)}

/-- The canonical radius of the inverse chart, the supremum of
`physicalParameterInverseRadiusSet`. -/
noncomputable def physicalParameterInverseRadius (D : BareDispersion) (p₀ : ℂ) : ℝ :=
  sSup (physicalParameterInverseRadiusSet D p₀)

/-- At a simple zero the differential is the invertible map of `IsSimpleDispersionZero`, and the
inverse norm is the norm of its inverse. -/
theorem IsSimpleDispersionZero.fderiv_equiv {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    ∃ A : ℂ ≃L[ℝ] ℂ, fderiv ℝ D.μ p₀ = (A : ℂ →L[ℝ] ℂ) ∧
      HasFDerivAt D.μ (A : ℂ →L[ℝ] ℂ) p₀ ∧
      physicalParameterInverseNorm D p₀ = ‖(A.symm : ℂ →L[ℝ] ℂ)‖ := by
  rcases hp₀.differential with ⟨A, hA⟩
  refine ⟨A, hA.fderiv, hA, ?_⟩
  rw [physicalParameterInverseNorm, hA.fderiv, ContinuousLinearMap.inverse_equiv]

/-- The inverse norm is positive at a simple zero. -/
theorem physicalParameterInverseNorm_pos {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) : 0 < physicalParameterInverseNorm D p₀ := by
  obtain ⟨A, -, -, hN⟩ := hp₀.fderiv_equiv
  rw [hN, norm_pos_iff]
  intro h
  have h1 : A.symm (1 : ℂ) = 0 := by
    simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) h
  have : (1 : ℂ) = 0 := by simpa using congrArg A h1
  exact one_ne_zero this

/-- Continuity of `Dμ` gives an admissible radius at a simple zero. -/
theorem physicalParameterInverseRadiusSet_nonempty {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    (physicalParameterInverseRadiusSet D p₀).Nonempty := by
  have hN := physicalParameterInverseNorm_pos hp₀
  have hcont : Continuous (fderiv ℝ D.μ) := D.smooth.continuous_fderiv (by simp)
  have hε : 0 < 1 / (2 * physicalParameterInverseNorm D p₀) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt _ hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, ?_⟩
  intro z hz
  have hz' : dist z p₀ < δ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _)
  have := hball hz'
  rw [dist_eq_norm] at this
  exact this.le

/-- The admissible radii are bounded by `1`. -/
theorem physicalParameterInverseRadiusSet_bddAbove (D : BareDispersion) (p₀ : ℂ) :
    BddAbove (physicalParameterInverseRadiusSet D p₀) :=
  ⟨1, fun _ hρ => hρ.2.1⟩

/-- Every admissible radius is at most the canonical radius; this is the form in which lower
bounds for the canonical radius are proved. -/
theorem le_physicalParameterInverseRadius {D : BareDispersion} {p₀ : ℂ} {ρ : ℝ}
    (hρ : ρ ∈ physicalParameterInverseRadiusSet D p₀) :
    ρ ≤ physicalParameterInverseRadius D p₀ :=
  le_csSup (physicalParameterInverseRadiusSet_bddAbove D p₀) hρ

/-- The canonical radius is itself admissible: the supremum is attained. -/
theorem physicalParameterInverseRadius_mem {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    physicalParameterInverseRadius D p₀ ∈ physicalParameterInverseRadiusSet D p₀ := by
  have hne := physicalParameterInverseRadiusSet_nonempty hp₀
  obtain ⟨ρ, hρ⟩ := hne
  refine ⟨lt_of_lt_of_le hρ.1 (le_physicalParameterInverseRadius hρ),
    csSup_le ⟨ρ, hρ⟩ (fun _ h => h.2.1), ?_⟩
  intro z hz
  obtain ⟨ρ', hρ', hlt⟩ := exists_lt_of_lt_csSup ⟨ρ, hρ⟩ (Metric.mem_ball.mp hz)
  exact hρ'.2.2 z (Metric.mem_ball.mpr hlt)

/-- The canonical radius is positive at a simple zero. -/
theorem physicalParameterInverseRadius_pos {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) : 0 < physicalParameterInverseRadius D p₀ :=
  (physicalParameterInverseRadius_mem hp₀).1

/-- On the canonical ball, `μ` approximates `Dμ(p₀)` with constant `1/(2‖Dμ(p₀)⁻¹‖)` (mean value
inequality on the convex ball). -/
theorem physicalParameterInverse_approximatesLinearOn {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) {A : ℂ ≃L[ℝ] ℂ}
    (hA : fderiv ℝ D.μ p₀ = (A : ℂ →L[ℝ] ℂ))
    (hN : physicalParameterInverseNorm D p₀ = ‖(A.symm : ℂ →L[ℝ] ℂ)‖) :
    ApproximatesLinearOn D.μ (A : ℂ →L[ℝ] ℂ)
      (Metric.ball p₀ (physicalParameterInverseRadius D p₀))
      (2 * ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊)⁻¹ := by
  intro x hx y hy
  have hbound := (physicalParameterInverseRadius_mem hp₀).2.2
  have hdiff : ∀ z ∈ Metric.ball p₀ (physicalParameterInverseRadius D p₀),
      DifferentiableAt ℝ D.μ z := fun z _ => (D.smooth.differentiable (by simp)) z
  have h := (convex_ball p₀ (physicalParameterInverseRadius D p₀)).norm_image_sub_le_of_norm_fderiv_le'
    (φ := (A : ℂ →L[ℝ] ℂ)) (C := 1 / (2 * physicalParameterInverseNorm D p₀)) hdiff
    (fun z hz => by simpa [hA] using hbound z hz) hy hx
  have hc : (((2 * ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊)⁻¹ : ℝ≥0) : ℝ) =
      1 / (2 * physicalParameterInverseNorm D p₀) := by
    rw [hN]; push_cast; ring
  rw [hc]
  exact h

/-- The approximation constant is below `‖Dμ(p₀)⁻¹‖⁻¹`. -/
theorem physicalParameterInverse_constant_lt (A : ℂ ≃L[ℝ] ℂ) :
    Subsingleton ℂ ∨ (2 * ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊)⁻¹ < ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
  right
  have hpos : 0 < ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊ := by
    rw [pos_iff_ne_zero, ne_eq, nnnorm_eq_zero]
    intro h
    have h1 : A.symm (1 : ℂ) = 0 := by
      simpa using congrArg (fun T : ℂ →L[ℝ] ℂ => T 1) h
    have : (1 : ℂ) = 0 := by simpa using congrArg A h1
    exact one_ne_zero this
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hpos' : (0 : ℝ) < ‖(A.symm : ℂ →L[ℝ] ℂ)‖ := by exact_mod_cast hpos
  rw [mul_inv]
  have : (2 : ℝ)⁻¹ < 1 := by norm_num
  nlinarith [inv_pos.mpr hpos']

/-- `μ` is injective on the canonical ball. -/
theorem physicalParameterCanonicalInverse_injOn {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    Set.InjOn D.μ (Metric.ball p₀ (physicalParameterInverseRadius D p₀)) := by
  obtain ⟨A, hA, -, hN⟩ := hp₀.fderiv_equiv
  exact (physicalParameterInverse_approximatesLinearOn hp₀ hA hN).injOn
    (physicalParameterInverse_constant_lt A)

/-- The image of the canonical ball is open. -/
theorem physicalParameterCanonicalInverse_isOpen {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    IsOpen (D.μ '' Metric.ball p₀ (physicalParameterInverseRadius D p₀)) := by
  obtain ⟨A, hA, -, hN⟩ := hp₀.fderiv_equiv
  exact ((physicalParameterInverse_approximatesLinearOn hp₀ hA hN).toOpenPartialHomeomorph
    D.μ _ (physicalParameterInverse_constant_lt A) Metric.isOpen_ball).open_target

/-- The canonical inverse sends `0` to `p₀`. -/
theorem physicalParameterCanonicalInverse_zero {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    Function.invFunOn D.μ (Metric.ball p₀ (physicalParameterInverseRadius D p₀)) 0 = p₀ := by
  have h := (physicalParameterCanonicalInverse_injOn hp₀).leftInvOn_invFunOn
    (Metric.mem_ball_self (physicalParameterInverseRadius_pos hp₀))
  rwa [hp₀.value_eq_zero] at h

/-- The canonical inverse is smooth at `0` (inverse function theorem for the open partial
homeomorphism defined by `μ` on the canonical ball). -/
theorem physicalParameterCanonicalInverse_contDiffAt {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    ContDiffAt ℝ ∞ (Function.invFunOn D.μ (Metric.ball p₀ (physicalParameterInverseRadius D p₀)))
      0 := by
  obtain ⟨A, hA, hderiv, hN⟩ := hp₀.fderiv_equiv
  let e := (physicalParameterInverse_approximatesLinearOn hp₀ hA hN).toOpenPartialHomeomorph
    D.μ _ (physicalParameterInverse_constant_lt A) Metric.isOpen_ball
  have h0 : (0 : ℂ) ∈ e.target :=
    ⟨p₀, Metric.mem_ball_self (physicalParameterInverseRadius_pos hp₀), hp₀.value_eq_zero⟩
  have hsymm : e.symm 0 = p₀ := physicalParameterCanonicalInverse_zero hp₀
  have hd : HasFDerivAt e (A : ℂ →L[ℝ] ℂ) (e.symm 0) := by
    rw [hsymm]; exact hderiv
  have hc : ContDiffAt ℝ ∞ e (e.symm 0) := D.smooth.contDiffAt
  exact e.contDiffAt_symm h0 hd hc

/-- **Quantitative domain.** `B(0, r/(2‖Dμ(p₀)⁻¹‖)) ⊆ μ(B(p₀, r))` for the canonical radius `r`. -/
theorem physicalParameterCanonicalInverse_ball_subset {D : BareDispersion} {p₀ : ℂ}
    (hp₀ : IsSimpleDispersionZero D p₀) :
    Metric.ball (0 : ℂ) (physicalParameterInverseRadius D p₀ /
        (2 * physicalParameterInverseNorm D p₀)) ⊆
      D.μ '' Metric.ball p₀ (physicalParameterInverseRadius D p₀) := by
  obtain ⟨A, hA, -, hN⟩ := hp₀.fderiv_equiv
  have hf := physicalParameterInverse_approximatesLinearOn hp₀ hA hN
  have hNpos := physicalParameterInverseNorm_pos hp₀
  intro w hw
  set r := physicalParameterInverseRadius D p₀
  set N := physicalParameterInverseNorm D p₀
  have hw' : ‖w‖ * (2 * N) < r := by
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)] at hw
    exact hw
  set ε := ‖w‖ * (2 * N)
  have hε0 : 0 ≤ ε := by positivity
  have hεsub : Metric.closedBall p₀ ε ⊆ Metric.ball p₀ r :=
    Metric.closedBall_subset_ball hw'
  have hsurj := hf.surjOn_closedBall_of_nonlinearRightInverse A.toNonlinearRightInverse hε0 hεsub
  have hmem : w ∈ Metric.closedBall (D.μ p₀)
      (((A.toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - ((2 * ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊)⁻¹ : ℝ≥0)) * ε) := by
    have hnn : (A.toNonlinearRightInverse.nnnorm : ℝ) = N := by
      rw [hN]; rfl
    rw [hnn, hp₀.value_eq_zero, Metric.mem_closedBall, dist_zero_right]
    have hcoe : (((2 * ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊)⁻¹ : ℝ≥0) : ℝ) = (2 * N)⁻¹ := by
      rw [hN]; push_cast; ring
    rw [hcoe]
    have : (N⁻¹ - (2 * N)⁻¹) * ε = ‖w‖ := by
      simp only [ε]; field_simp; ring
    rw [this]
  obtain ⟨z, hz, hzw⟩ := hsurj hmem
  exact ⟨z, hεsub hz, hzw⟩

/-- The source's inverse chart (§5.4.3 [`sec:physical-matching`]), defined canonically: `U = B(p₀, r)` with the
canonical radius `r = physicalParameterInverseRadius D p₀`, `V = μ(U)`, and `π = (μ|_U)⁻¹`. -/
noncomputable def physicalParameterLocalInverseData
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    PhysicalParameterLocalInverseData D p₀ where
  U := Metric.ball p₀ (physicalParameterInverseRadius D p₀)
  V := D.μ '' Metric.ball p₀ (physicalParameterInverseRadius D p₀)
  π := Function.invFunOn D.μ (Metric.ball p₀ (physicalParameterInverseRadius D p₀))
  U_open := Metric.isOpen_ball
  V_open := physicalParameterCanonicalInverse_isOpen hp₀
  p₀_mem := Metric.mem_ball_self (physicalParameterInverseRadius_pos hp₀)
  zero_mem := ⟨p₀, Metric.mem_ball_self (physicalParameterInverseRadius_pos hp₀),
    hp₀.value_eq_zero⟩
  smoothAtZero := physicalParameterCanonicalInverse_contDiffAt hp₀
  π_zero := physicalParameterCanonicalInverse_zero hp₀
  leftInverse := fun _ hz => (physicalParameterCanonicalInverse_injOn hp₀).leftInvOn_invFunOn hz
  rightInverse := fun _ hw => Function.invFunOn_eq hw
  uniquePreimage := fun w hw z hz hzw => by
    rw [← hzw]
    exact ((physicalParameterCanonicalInverse_injOn hp₀).leftInvOn_invFunOn hz).symm

@[simp] theorem physicalParameterLocalInverseData_U
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    (physicalParameterLocalInverseData D p₀ hp₀).U =
      Metric.ball p₀ (physicalParameterInverseRadius D p₀) := rfl

@[simp] theorem physicalParameterLocalInverseData_V
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    (physicalParameterLocalInverseData D p₀ hp₀).V =
      D.μ '' Metric.ball p₀ (physicalParameterInverseRadius D p₀) := rfl

theorem physicalParameterLocalInverseData_π
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    (physicalParameterLocalInverseData D p₀ hp₀).π =
      Function.invFunOn D.μ (Metric.ball p₀ (physicalParameterInverseRadius D p₀)) := rfl

/-- **Quantitative domain of the source chart.** The canonical inverse is defined
on `B(0, r/(2‖Dμ(p₀)⁻¹‖))`. -/
theorem physicalParameterLocalInverseData_ball_subset_V
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀) :
    Metric.ball (0 : ℂ) (physicalParameterInverseRadius D p₀ /
        (2 * physicalParameterInverseNorm D p₀)) ⊆
      (physicalParameterLocalInverseData D p₀ hp₀).V :=
  physicalParameterCanonicalInverse_ball_subset hp₀

/-- The domain in `y` on which the local inverse is evaluated (eq. (5.20) [`eq:physical-parameter-chart`]). -/
def physicalParameterChartDomain (D : BareDispersion) (p₀ : ℂ)
    (hp₀ : IsSimpleDispersionZero D p₀) (s₀ : {x : ℝ // 0 < x}) :
    Set PhysicalChartParameter :=
  {y | (s₀.1 : ℂ) * y.1 ∈ (physicalParameterLocalInverseData D p₀ hp₀).V}

/-- On the inverse chart domain, the source coordinates are exactly `p(y)=π(s₀y₀)` and
`ℓ(y)=∇μ(p(y))-y₁` (eq. (5.20) [`eq:physical-parameter-chart`]). -/
theorem physicalParameterChart_sourceFormula
    (D : BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀)
    (s₀ : {x : ℝ // 0 < x}) (y : PhysicalChartParameter)
    (_hy : y ∈ physicalParameterChartDomain D p₀ hp₀ s₀) :
    physicalChartPosition (physicalParameterLocalInverseData D p₀ hp₀).π s₀ y =
        (physicalParameterLocalInverseData D p₀ hp₀).π ((s₀.1 : ℂ) * y.1) ∧
      physicalChartLinearCoefficient D (physicalParameterLocalInverseData D p₀ hp₀).π s₀ y =
        bareGradientCoordinates D
          ((physicalParameterLocalInverseData D p₀ hp₀).π ((s₀.1 : ℂ) * y.1)) - y.2 := by
  exact ⟨rfl, rfl⟩

/-!
## Statements

### Lemma 5.22 [`lem:reference-history-derivatives`]

Lean declarations (verbatim):

```lean
theorem normalizedReferenceBeta_sourceFormula
 (J: ReferenceNormalizationJet)
 (z: ℕ → ℝ)
 (b4 : ∀ j: ℕ, (Fin (j + 1) → ℝ) → (Fin (j + 1) → ℝ) → ℝ)
 (j: ℕ)
 (R: ReferenceNormalizationRecursion J)
 (hden: 1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => z i.1) ≠ 0)
 (hdenR: 1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1) ≠ 0):
 referenceBetaAtHistories J z b4 j hden =
 (J.lambda j + b4 j (fun i => J.lambda i.1) (fun i => z i.1)) /
 (1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => z i.1)) ^ 2 -
 J.lambda j ∧
 normalizedReferenceBeta J R b4 j hdenR =
 (J.lambda j + b4 j (fun i => J.lambda i.1) (fun i => R.z i.1)) /
 (1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1)) ^ 2 -
 J.lambda j
```

* Reference quartic history `λ`: `J.lambda`; scale: `j`.
* Scalar normalization history `z`: `z` in the first conjunct and the causal history `R.z` in the second.
* Generated quartic contribution `b_j^4`: `b4 j` applied to the truncated histories.
* Formula: the right-hand side of each equality. `hden` and `hdenR` are the respective denominator nonvanishing conditions, scoped to their formulas.

### `eq:critical-flow-recursion`

Lean statement (verbatim):

```lean
theorem criticalFlowRecursion_sourceFormula {Iν Iv: Type*} [Fintype Iν] [Fintype Iv]
 (R: CriticalFlowRules Iν Iv)
 (T: CriticalFlowTrajectory R) (j: ℕ):
 (T.q (j + 1)).1 = (2 : ℂ) • (T.q j).1 + criticalFnu R j T.q T.lambda ∧
 (T.q (j + 1)).2 = (1 : ℂ) • (T.q j).2 + criticalFv R j T.q T.lambda ∧
 T.lambda (j + 1) = T.lambda j + criticalFlambda R j T.q T.lambda
```

* Normalized quadratic data `q_j=(ν_j,v_j)` and quartic history `λ`: `T.q` and `T.lambda`, each passed in full to every beta function; the two quadratic components retain their finite Fermi labels and complex values.
* Scale `j≥0`: `j: ℕ`.
* Relevant update: the first conjunct; `criticalFnu` is the exact-flow difference from `2ν_j`.
* Marginal update: the second conjunct; `criticalFv` is the exact-flow difference from `v_j`.
* Quartic update and `F_j^λ=B_j^λ`: the third conjunct and the definition `criticalFlambda`.
* Normalization drift: `exactNuUpdate` and `exactVUpdate` use respectively `2/(1+z_{j+1})` and `1/(1+z_{j+1})`; their differences from `2` and `1` are inside `criticalFnu` and `criticalFv`.

### `sec:critical-flow#history-exponents`

Lean statement (verbatim):

```lean
theorem criticalFlowHistoryExponents_sourceChoice:
 criticalHistoryExponent = (1 / 8 : ℝ) ∧
 criticalHistoryHalfLossExponent = (1 / 2 : ℝ) ∧
 shortMemoryExponent = (3 / 4 : ℝ) ∧
 2 * criticalHistoryExponent < criticalHistoryHalfLossExponent ∧
 criticalHistoryHalfLossExponent < shortMemoryExponent
```

* `r=1/8`: first conjunct.
* `θ=1/2`: second conjunct.
* `ϑ=3/4`: third conjunct.
* Strict ordering `2r<θ<ϑ`: final two conjuncts.

### `eq:physical-parameter-chart`

Lean statement (verbatim):

```lean
theorem physicalParameterChart_sourceFormula
 (D: BareDispersion) (p₀ : ℂ) (hp₀ : IsSimpleDispersionZero D p₀)
 (s₀ : {x: ℝ // 0 < x}) (y: PhysicalChartParameter)
 (_hy: y ∈ physicalParameterChartDomain D p₀ hp₀ s₀):
 physicalChartPosition (physicalParameterLocalInverseData D p₀ hp₀).π s₀ y =
 (physicalParameterLocalInverseData D p₀ hp₀).π ((s₀.1 : ℂ) * y.1) ∧
 physicalChartLinearCoefficient D (physicalParameterLocalInverseData D p₀ hp₀).π s₀ y =
 bareGradientCoordinates D
 ((physicalParameterLocalInverseData D p₀ hp₀).π ((s₀.1 : ℂ) * y.1)) - y.2
```

* Bare dispersion `μ`, its plus zero, and invertible real differential: `D`, `p₀`, and `hp₀`.
* The local inverse `π`: `physicalParameterLocalInverseData D p₀ hp₀`, defined canonically: `U = B(p₀, r)` with
 `r = physicalParameterInverseRadius D p₀` (the supremum of the radii `ρ ≤ 1` on which `‖Dμ − Dμ(p₀)‖ ≤ 1/(2‖Dμ(p₀)⁻¹‖)`),
 `V = μ(U)`, `π = Function.invFunOn μ U`. This is the source's "unique point near `p⁰` at which `μ` takes the value `w`"
 (§5.4.3 [`sec:physical-matching`]). Its domain contains `B(0, r/(2‖Dμ(p₀)⁻¹‖))` (`physicalParameterLocalInverseData_ball_subset_V`).
* `y=(y₀,y₁)∈ℂ×ℂ²` in the inverse range: `y` and `_hy: y ∈ physicalParameterChartDomain D p₀ hp₀ s₀`.
* `p(y)=π(s₀y₀)`: the first equality in the conclusion.
* `ℓ(y)=∇μ(p(y))-y₁`: the second equality, with `∇μ` represented by derivatives in the `1` and `I` directions.

-/

end TiltedIsing.Impl.RG

