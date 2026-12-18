-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity
public import TiltedIsing.Impl.RG.InfraredCovarianceGram

import Mathlib.Tactic

/-!
# Uniform torus Gram bound for the moving fast covariance

The source's initial-scale Gram bound is obtained from the equal-modulus Fourier factorization.
The only family input used here is the common multiplier bound on the momentum fundamental square
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped InnerProductSpace

/-- The normalized moving-fast Fourier coefficient admits a Gram factorization with both vector
norms controlled by one constant over the entire parameter ball. -/
theorem DressedDispersionSourceFastFamily.fastCovariance_uniformGram
    (F : DressedDispersionSourceFastFamily) :
    ∃ G : ℝ, 0 ≤ G ∧
      ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
        ∃ A B : (ℤ × ℤ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
          (∀ x z, dressedSourceFastSpatialMatrixElement F y (x - z) =
            ⟪A x, B z⟫_ℂ) ∧
          (∀ x, ‖A x‖ ≤ G) ∧ (∀ z, ‖B z‖ ≤ G) := by
  obtain ⟨C, hC, hbound⟩ := F.movingFastCovariance_uniformBound
  let Q := physicalMomentumFundamentalSquare
  let α : ℝ := (((2 * Real.pi) ^ 2 : ℝ)⁻¹)
  let G : ℝ := Real.sqrt (C * (volume Q).toReal)
  have hQmeas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hQfinite : volume Q < ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hQvol : 0 ≤ (volume Q).toReal := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := by dsimp [G]; exact Real.sqrt_nonneg _
  have hαpos : 0 < α := by
    dsimp [α]
    positivity
  have hαle : α ≤ 1 := by
    dsimp [α]
    have hpi : 1 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hsq : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    rw [inv_le_one₀ (by positivity)]
    nlinarith
  let Y := DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar
  let m : Y → ℝ × ℝ → ℂ := fun y q =>
    Q.indicator (fun k => movingFastCovarianceSymbol (sourceFastSetup F y) k) q
  have hmMeas : ∀ y, Measurable (m y) := by
    intro y
    have hcont : Continuous fun q : ℝ × ℝ =>
        movingFastCovarianceSymbol (sourceFastSetup F y) q := by
      exact F.movingFastCovariance_jointContinuous.comp
        (continuous_const.prodMk continuous_id)
    exact hcont.measurable.indicator hQmeas
  have hconstIntegrable : Integrable (Q.indicator fun _ : ℝ × ℝ => C)
      (volume : Measure (ℝ × ℝ)) := by
    have hOn : IntegrableOn (fun _ : ℝ × ℝ => C) Q volume :=
      integrableOn_const hQfinite.ne
    exact hOn.integrable_indicator hQmeas
  have hmIntegrable : ∀ y, Integrable (m y) (volume : Measure (ℝ × ℝ)) := by
    intro y
    apply hconstIntegrable.mono' (hmMeas y).aestronglyMeasurable
    filter_upwards with q
    by_cases hq : q ∈ Q
    · simpa [m, Q, Set.indicator_of_mem hq, Real.norm_eq_abs,
        abs_of_nonneg hC] using hbound y q hq
    · simp [m, Q, Set.indicator_of_notMem hq]
  have hmass : ∀ y, (∫ q, ‖m y q‖ ∂(volume : Measure (ℝ × ℝ))) ≤
      C * (volume Q).toReal := by
    intro y
    have hmono := integral_mono_ae (hmIntegrable y).norm hconstIntegrable.norm
      (Filter.Eventually.of_forall fun q => by
        by_cases hq : q ∈ Q
        · simpa [m, Q, Set.indicator_of_mem hq, Real.norm_eq_abs,
            abs_of_nonneg hC] using hbound y q hq
        · simp [m, Q, Set.indicator_of_notMem hq])
    have hnormConst : (fun q : ℝ × ℝ =>
        ‖Q.indicator (fun _ : ℝ × ℝ => C) q‖) =
          Q.indicator (fun _ : ℝ × ℝ => C) := by
      funext q
      by_cases hq : q ∈ Q
      · simp [Set.indicator_of_mem hq, hC]
      · simp [Set.indicator_of_notMem hq]
    rw [hnormConst] at hmono
    have hconst : (∫ q, Q.indicator (fun _ : ℝ × ℝ => C) q
        ∂(volume : Measure (ℝ × ℝ))) = (volume Q).toReal * C := by
      rw [integral_indicator_const _ hQmeas]
      change (volume Q).toReal * C = (volume Q).toReal * C
      rfl
    rw [hconst] at hmono
    nlinarith [hmono]
  refine ⟨G, hG, ?_⟩
  intro y
  obtain ⟨A₀, B₀, hinner, hA₀, hB₀⟩ := infraredGram_representation (hmIntegrable y)
  let lift : ℤ × ℤ → ℝ × ℝ := fun x => ((x.1 : ℝ), (x.2 : ℝ))
  let A : (ℤ × ℤ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun x => A₀ (lift x)
  let B : (ℤ × ℤ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)) := fun x => (α : ℂ) • B₀ (lift x)
  have hcoef (x z : ℤ × ℤ) :
      dressedSourceFastSpatialMatrixElement F y (x - z) =
        (α : ℂ) * (∫ q, m y q * Complex.exp
          (Complex.I * ((momentumPairing q (lift x - lift z) : ℝ) : ℂ))
          ∂(volume : Measure (ℝ × ℝ))) := by
    unfold dressedSourceFastSpatialMatrixElement dressedSourceFastCoefficientIntegrand
    have hkernel : (fun q : ℝ × ℝ =>
        Q.indicator (fun k => physicalMomentumCharacter (x - z) k *
          movingFastCovarianceSymbol (sourceFastSetup F y) k) q) =
      fun q => m y q * Complex.exp
        (Complex.I * ((momentumPairing q (lift x - lift z) : ℝ) : ℂ)) := by
      funext q
      by_cases hq : q ∈ Q
      · simp [m, Q, lift, physicalMomentumCharacter, momentumPairing,
          Set.indicator_of_mem hq, Int.cast_sub] <;> ring
      · simp [m, Q, Set.indicator_of_notMem hq]
    rw [hkernel]
    congr 1
    congr 1
    congr 1
    simp [α]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro x z
    rw [hcoef, hinner]
    simp [A, B, lift, inner_smul_right, smul_eq_mul, α]
  · intro x
    have hsq : ‖A x‖ ^ 2 ≤ C * (volume Q).toReal := by
      change ‖A₀ (lift x)‖ ^ 2 ≤ C * (volume Q).toReal
      rw [hA₀ (lift x)]
      exact hmass y
    exact (Real.le_sqrt (norm_nonneg _) (by nlinarith [hsq])).mpr (by
      simpa [G] using hsq)
  · intro z
    have hsqBase : ‖B₀ (lift z)‖ ^ 2 ≤ C * (volume Q).toReal := by
      rw [hB₀ (lift z)]
      exact hmass y
    have hαsq : α ^ 2 ≤ 1 := by nlinarith [hαpos, hαle]
    have hsq : ‖B z‖ ^ 2 ≤ C * (volume Q).toReal := by
      change ‖(α : ℂ) • B₀ (lift z)‖ ^ 2 ≤ C * (volume Q).toReal
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hαpos.le]
      nlinarith [sq_nonneg (‖B₀ (lift z)‖), hsqBase, hαsq]
    exact (Real.le_sqrt (norm_nonneg _) (by nlinarith [hsq])).mpr (by
      simpa [G] using hsq)

/-!
## Conditional Gram helper, not the node

Verbatim Lean statement:

```lean
theorem DressedDispersionSourceFastFamily.fastCovariance_uniformGram
    (F : DressedDispersionSourceFastFamily) :
    ∃ G : ℝ, 0 ≤ G ∧
      ∀ y : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar,
        ∃ A B : (ℤ × ℤ) → Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
          (∀ x z, dressedSourceFastSpatialMatrixElement F y (x - z) =
            ⟪A x, B z⟫_ℂ) ∧
          (∀ x, ‖A x‖ ≤ G) ∧ (∀ z, ‖B z‖ ≤ G)
```

* The bare source family and small chart scales are the carrier `F` (§5.4.3 [`sec:physical-matching`]).
* The family quantifier is `∀ y` on `DressedSourceParameter`.
* The common norm bound `G` precedes `y`, as required by the uniform initial-scale Gram clause
  (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]).
* The kernel is `dressedSourceFastSpatialMatrixElement`, the source-normalized inverse Fourier
  coefficient of `(1-X_y)/μ` on the momentum fundamental square (eq. (5.22) [`eq:moving-fast-covariance`]).
```
-/

end TiltedIsing.Impl.RG

