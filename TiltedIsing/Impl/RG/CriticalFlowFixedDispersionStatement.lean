-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowConditionalAssembly
public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
import Mathlib.Tactic

/-! # Statement of critical flow at fixed dispersion, Theorem 5.25 [`thm:critical-flow-fixed-dispersion`] -/

public section
open Filter
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG

/-- Decrease the upper cutoff scale without changing the dispersion, reference
differential, Fermi points, adaptation or radial profile. -/
@[expose] noncomputable def criticalResizeCutoff (D : AdaptedInfraredCutoffData)
    (s : {x : ℝ // 0 < x}) (hs : s.val ≤ D.shell.dStar.val) :
    AdaptedInfraredCutoffData :=
  { D with
    shell := { D.shell with
      dStar := s
      chart_radius := lt_of_le_of_lt (by linarith) D.shell.chart_radius
      dStar_small := fun w => lt_of_le_of_lt (by linarith) (D.shell.dStar_small w)
      zero_separation := lt_of_le_of_lt (by linarith) D.shell.zero_separation }
    adapted_chart_margin := by
      change 2 * s.val * ‖D.A.symm.toContinuousLinearMap‖ < _
      exact (mul_le_mul_of_nonneg_right (show 2 * s.val ≤ 2 * D.shell.dStar.val by linarith)
        (norm_nonneg _)).trans_lt D.adapted_chart_margin
    adapted_separation_margin := by
      change 2 * s.val * ‖D.A.symm.toContinuousLinearMap‖ < _
      exact (mul_le_mul_of_nonneg_right (show 2 * s.val ≤ 2 * D.shell.dStar.val by linarith)
        (norm_nonneg _)).trans_lt D.adapted_separation_margin }

/-- The fixed-dispersion theorem on the causal source recursion. The
upper cutoff supplies the first integration. The endpoint budget uses
the scale in the dimensionless history. The recursion and normalization use
the sampled outer-chart outputs. -/
@[expose] noncomputable def CriticalFlowFixedDispersionStatement
    (base : AdaptedInfraredCutoffData) (κ : {x : ℝ // 0 < x}) : Prop :=
  ∃ smax > 0, ∀ (s : {x : ℝ // 0 < x}) (hs : s.val ≤ base.shell.dStar.val),
    s.val ≤ smax →
    let outer := criticalResizeCutoff base s hs
    let D := criticalHalfCutoff outer
    let full := criticalMatchingShell D (adaptedInfraredCutoff outer 0) false
    ∃ εmax > 0, ∃ c > 0, ∃ C > 0, ∃ ρtree > 0,
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ εmax →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p),
        let V : JetKernel D.shell.p := hp ▸ W.toJetKernel
        V.PhysicalReal →
        ∀ δ t : ℝ, 0 ≤ δ → δ ≤ ε.val ^ 2 → |t| ≤ c * ε.val →
          conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
          let B := sourceSampledCausalCriticalBeta outer V
          let a := δ + infraredScale D.shell 0 * |t| + t ^ 2
          ∃ x : SourceCriticalCoordinates,
            ‖x‖ ≤ c * ε.val ∧
            SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
            SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
            (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ c * ε.val →
              SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
              SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
            (∃ ℓ : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
              Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 ℓ) ∧
              (∀ j, ‖criticalHistoryQuadratic x j‖ +
                |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
                |criticalHistoryQuartic t x.2.2 j - ℓ| ≤ C * a * criticalTailRatio ^ j) ∧
              |ℓ - t| ≤ C * a) ∧
            (let H := sourceCriticalHistoryOfCoordinates t x
             let R := criticalCausalNormalization (criticalCanonicalNormalizationJet outer H.lambda)
             let g := criticalCausalShells D full R.z R.Z false
             let A := criticalOuterHistory
               (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
             (∀ j, 0 < R.Z j) ∧
             (∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ C * (|t| + a) ^ 2) ∧
             ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement outer g A V κ.val ρtree j)

end TiltedIsing.Impl.RG

/-!
## Statement

```lean
@[expose] noncomputable def CriticalFlowFixedDispersionStatement
    (base : AdaptedInfraredCutoffData) (κ : {x : ℝ // 0 < x}) : Prop :=
  ∃ smax > 0, ∀ (s : {x : ℝ // 0 < x}) (hs : s.val ≤ base.shell.dStar.val),
    s.val ≤ smax →
    let outer := criticalResizeCutoff base s hs
    let D := criticalHalfCutoff outer
    let full := criticalMatchingShell D (adaptedInfraredCutoff outer 0) false
    ∃ εmax > 0, ∃ c > 0, ∃ C > 0, ∃ ρtree > 0,
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ εmax →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p),
        let V : JetKernel D.shell.p := hp ▸ W.toJetKernel
        V.PhysicalReal →
        ∀ δ t : ℝ, 0 ≤ δ → δ ≤ ε.val ^ 2 → |t| ≤ c * ε.val →
          conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
          let B := sourceSampledCausalCriticalBeta outer V
          let a := δ + infraredScale D.shell 0 * |t| + t ^ 2
          ∃ x : SourceCriticalCoordinates,
            ‖x‖ ≤ c * ε.val ∧
            SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x) ∧
            SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t x) ∧
            (∀ y : SourceCriticalCoordinates, ‖y‖ ≤ c * ε.val →
              SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t y) →
              SourceCriticalForwardStep B (sourceCriticalHistoryOfCoordinates t y) → y = x) ∧
            (∃ ℓ : ℝ, Tendsto (criticalHistoryQuadratic x) atTop (𝓝 0) ∧
              Tendsto (criticalHistoryQuartic t x.2.2) atTop (𝓝 ℓ) ∧
              (∀ j, ‖criticalHistoryQuadratic x j‖ +
                |criticalHistoryQuartic t x.2.2 (j + 1) - criticalHistoryQuartic t x.2.2 j| +
                |criticalHistoryQuartic t x.2.2 j - ℓ| ≤ C * a * criticalTailRatio ^ j) ∧
              |ℓ - t| ≤ C * a) ∧
            (let H := sourceCriticalHistoryOfCoordinates t x
             let R := criticalCausalNormalization (criticalCanonicalNormalizationJet outer H.lambda)
             let g := criticalCausalShells D full R.z R.Z false
             let A := criticalOuterHistory
               (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
             (∀ j, 0 < R.Z j) ∧
             (∀ j, |R.Z (j + 1) / R.Z j - 1| ≤ C * (|t| + a) ^ 2) ∧
             ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement outer g A V κ.val ρtree j)
```

* Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]: the paired adapted dispersion is `base`. The resized
  upper cutoff retains all its dispersion data, and `full` and `reference`
  use the full and linearized dispersions on that same cutoff.
* Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]: the positive upper threshold precedes the chosen scale,
  the positive smallness constants precede the input, `t` is real,
  and the endpoint bound is the source endpoint norm on `W`. Physical
  reality is imposed on its jet-kernel representation.
* Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]: `x` gives the weighted quadratic and increment
  coordinates, with initial quartic fixed to `t`. The norm bound is
  the closed history ball and the uniqueness quantifier uses the same
  ball and the same real forward recursion.
* Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]: `a`, the two limits, the three-term scale bound, and the
  limit's distance to `t` are the displayed estimate.
* Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]: positivity and the ratio estimate are for the actual
  causal reference factors. The kinetic coefficient used in those factors
  is `criticalReferenceActionScalar` of the unrescaled action class. The
  representation is on the source action and its generated beta at each scale.
-/
