-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ergodic.CorrectionField

/-!
# Mean-zero increments of a stationary displacement

The common rerooting, covariant decoding, and integrable displacement at the origin are the
source hypotheses in the proof of Lemma 6.15 [`lem:physical-reconstruction`]. The reference-height increments
are not assumed integrable here: the identity between the physical and reference gradients
follows from the integrable displacement increment, including the totalized integral case.
-/

@[expose] public section

open MeasureTheory

namespace TiltedIsing.Impl.Transfer

/-- The two unit steps in the physical base coordinates. -/
def physicalBaseStep (i : Fin 2) : ℤ × ℤ :=
  if i = 0 then (1, 0) else (0, 1)

/-- The forward increment of a displacement field in a physical base direction. -/
def displacementGradient {Ω : Type*} (R : Ω → (ℤ × ℤ → ℝ))
    (i : Fin 2) : Ω → ℝ :=
  fun ω => R ω (physicalBaseStep i) - R ω (0, 0)

/-- The forward increment of a random height in a physical base direction. -/
def heightGradient {Ω : Type*} (h : ℤ × ℤ → Ω → ℝ)
    (i : Fin 2) : Ω → ℝ :=
  fun ω => h (physicalBaseStep i) ω - h (0, 0) ω

/-! ### Statement — `lem:physical-reconstruction#stationary-displacement`

Lean statement, verbatim:

```lean
theorem physical_reconstruction_stationary_displacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (hR₀ : Integrable (fun ω => R ω (0, 0)) μ)
    (h : ℤ × ℤ → Ω → ℝ) (φ : ℤ × ℤ → Ω → ℝ)
    (hdecode : ∀ z ω, h z ω = φ z ω + R ω z) :
    (∀ v, Measure.map (fun ω z => R ω (z + v)) μ = Measure.map R μ) ∧
      (∀ i : Fin 2,
        (∫ ω, displacementGradient R i ω ∂μ = 0) ∧
        (∫ ω, heightGradient h i ω ∂μ = ∫ ω, heightGradient φ i ω ∂μ))
```

- Physical law stationary under common rerooting: `A`, whose shifts preserve `μ`.
- Covariantly decoded displacement: `hcov`.
- Integrable origin displacement: `hR₀`.
- Reconstructed height equals reference height plus displacement: `hdecode`.
- Stationarity of `R`: the first conjunct, invariance of its field law under every base shift.
- For `i = 1,2`: `i : Fin 2` ranges over the two coordinate steps.
- Mean-zero displacement gradient: the first part of the second conjunct.
- Equality of mean reconstructed and reference gradients: the second part of the second conjunct.
-/

/-- A covariantly decoded stationary displacement has zero mean increments, so adding it does
not change the mean gradient of a reconstructed height (the proof of Lemma 6.15 [`lem:physical-reconstruction`]). -/
theorem physical_reconstruction_stationary_displacement
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : ErgodicCorrectionFieldAction Ω μ)
    (R : Ω → (ℤ × ℤ → ℝ)) (hR : Measurable R)
    (hcov : ∀ v ω z, R (A.shift v ω) z = R ω (z + v))
    (hR₀ : Integrable (fun ω => R ω (0, 0)) μ)
    (h : ℤ × ℤ → Ω → ℝ) (φ : ℤ × ℤ → Ω → ℝ)
    (hdecode : ∀ z ω, h z ω = φ z ω + R ω z) :
    (∀ v, Measure.map (fun ω z => R ω (z + v)) μ = Measure.map R μ) ∧
      (∀ i : Fin 2,
        (∫ ω, displacementGradient R i ω ∂μ = 0) ∧
        (∫ ω, heightGradient h i ω ∂μ = ∫ ω, heightGradient φ i ω ∂μ)) := by
  constructor
  · intro v
    have hstate :
        Measure.map (fun ω => R (A.shift v ω)) μ = Measure.map R μ := by
      calc
        Measure.map (fun ω => R (A.shift v ω)) μ =
            Measure.map R (Measure.map (A.shift v) μ) := by
              change Measure.map (R ∘ A.shift v) μ = _
              rw [← Measure.map_map hR (A.shift v).measurable]
        _ = Measure.map R μ := by rw [(A.measurePreserving v).map_eq]
    have hfields : (fun ω => R (A.shift v ω)) = fun ω z => R ω (z + v) := by
      funext ω z
      exact hcov v ω z
    simpa only [hfields] using hstate
  · intro i
    let s := physicalBaseStep i
    let dR : Ω → ℝ := displacementGradient R i
    let dH : Ω → ℝ := heightGradient h i
    let dφ : Ω → ℝ := heightGradient φ i
    have hcovStep (ω : Ω) : R ω s = R (A.shift s ω) (0, 0) := by
      have hc := hcov s ω (0, 0)
      have hz : (0, 0) + s = s := by ext <;> simp [s, physicalBaseStep]
      simpa only [hz] using hc.symm
    have hshiftInt : Integrable (fun ω => R (A.shift s ω) (0, 0)) μ := by
      apply memLp_one_iff_integrable.mp
      convert (memLp_one_iff_integrable.mpr hR₀).comp_measurePreserving
        (A.measurePreserving s) using 1 <;> ext ω <;> rfl
    have hRstepInt : Integrable (fun ω => R ω s) μ := by
      simpa only [hcovStep] using hshiftInt
    have hdRInt : Integrable dR μ := by
      dsimp [dR, displacementGradient]
      exact hRstepInt.sub hR₀
    have hmeanR : (∫ ω, dR ω ∂μ) = 0 := by
      change (∫ ω, R ω s - R ω (0, 0) ∂μ) = 0
      rw [integral_sub hRstepInt hR₀]
      have hmeanStep : (∫ ω, R ω s ∂μ) = ∫ ω, R ω (0, 0) ∂μ := by
        calc
          (∫ ω, R ω s ∂μ) = ∫ ω, R (A.shift s ω) (0, 0) ∂μ := by
            apply integral_congr_ae
            filter_upwards with ω
            exact hcovStep ω
          _ = ∫ ω, R ω (0, 0) ∂μ := by
            exact (A.measurePreserving s).integral_comp' (fun ω => R ω (0, 0))
      rw [hmeanStep]
      ring
    have hdecodeGrad (ω : Ω) : dH ω = dφ ω + dR ω := by
      dsimp [dH, dφ, dR, heightGradient, displacementGradient]
      rw [hdecode s ω, hdecode (0, 0) ω]
      ring
    have hphiInt_of_hInt (hH : Integrable dH μ) : Integrable dφ μ := by
      have hsub : Integrable (fun ω => dH ω - dR ω) μ := hH.sub hdRInt
      have heq : (fun ω => dH ω - dR ω) = dφ := by
        funext ω
        rw [hdecodeGrad ω]
        ring
      simpa only [heq] using hsub
    by_cases hφInt : Integrable dφ μ
    · refine ⟨hmeanR, ?_⟩
      calc
        (∫ ω, dH ω ∂μ) = ∫ ω, dφ ω + dR ω ∂μ := by
          apply integral_congr_ae
          filter_upwards with ω
          exact hdecodeGrad ω
        _ = (∫ ω, dφ ω ∂μ) + ∫ ω, dR ω ∂μ := integral_add hφInt hdRInt
        _ = ∫ ω, dφ ω ∂μ := by rw [hmeanR]; ring
    · have hHNotInt : ¬ Integrable dH μ := by
        intro hH
        exact hφInt (hphiInt_of_hInt hH)
      refine ⟨hmeanR, ?_⟩
      rw [integral_undef hHNotInt, integral_undef hφInt]

end TiltedIsing.Impl.Transfer

end
