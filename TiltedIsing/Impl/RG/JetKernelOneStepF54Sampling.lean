-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCircularPlateauSampling
public import TiltedIsing.Impl.RG.JetKernelFullSubtraction
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingBound
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import Mathlib.Tactic

/-! # Sampling on the circular plateau enclosing the adapted slow region

§5.4.1 [`sec:infrared-scales`]. The enlargement changes the sampling radius,
while the weights and local readouts retain the shell engineering scale.
-/

public section
open MeasureTheory
namespace TiltedIsing.Impl.RG

/-- The compactly supported circular multiplier has a continuous inverse transform. -/
theorem jetF54Sampling_continuous (d : ℝ) (hd : 0 < d) :
    Continuous (shellInverseFourierInterpolation (jetCircularSamplingCutoff d)) := by
  have hc : Continuous (jetCircularSamplingCutoff d) :=
    (Complex.continuous_ofReal.comp infraredExternalCutoffProfile_contDiff.continuous).comp
      (show Continuous (fun q : ℝ × ℝ => d⁻¹ • q) from by fun_prop)
  have hsub : Function.support (jetCircularSamplingCutoff d) ⊆ Metric.closedBall 0 (2 * d) := by
    intro q hq
    have h := infraredExternalCutoffProfile_support (show d⁻¹ • q ∈
        Function.support (fun q => (infraredExternalCutoffProfile q : ℂ)) from hq)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hd)] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa only [mul_comm d] using (inv_mul_le_iff₀ hd).mp h
  exact jetInverseFourier_continuous
    (hc.integrable_of_hasCompactSupport ((isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure (closure_minimal hsub Metric.isClosed_closedBall)))

/-- The circular sampling plateau enclosing the full adapted slow region. -/
@[expose, instance_reducible] noncomputable def jetF54SamplingKernel (D : AdaptedInfraredCutoffData) : JetSamplingKernel :=
  JetSamplingKernel.ofCircularPlateau
    (fun d => shellInverseFourierInterpolation (jetCircularSamplingCutoff d))
    (fun _ => max 1 ‖jetAdaptedMomentumInverse D‖) (fun _ => le_max_left _ _)
    jetF54Sampling_continuous jetCircularSampling_row_bound (by
      intro R α φ d hd hR hchart z
      let m : JetMultiIndex := ⟨0, by simp⟩
      have hz : φ.jet m = φ := by
        change φ.iteratedDirectional (List.replicate 0 1 ++ List.replicate 0 Complex.I) = φ
        rfl
      simpa only [hz] using φ.jet_sampling_circularRadius hd hR hchart m z)

/-- The standing adapted-cutoff margins ensure validity at every scale. -/
theorem jetF54SamplingKernel_valid (D : AdaptedInfraredCutoffData) (h : ℕ) :
    (jetF54SamplingKernel D).Valid D.shell h :=
  (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D h).2

/-- Every slow momentum is in the sampling plateau. -/
theorem jetF54SamplingKernel_includes (D : AdaptedInfraredCutoffData) (h : ℕ) :
    jetAdaptedLowRegion D h ⊆ Metric.closedBall 0 ((jetF54SamplingKernel D).plateau D.shell h) :=
  jetAdaptedLowRegion_subset_enlargedBall D h

/-- The sampled trim represents exact Taylor subtraction on the enclosing ball. -/
theorem jetF54_trim_subtraction (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) {K : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).LowEquivalent W.radius
      (K.add ((JetKernel.localize W.fermiPoint (infraredScale D.shell k)
        (K.localReadout (infraredScale D.shell k))).smul (-1))) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hc := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).2
  exact hK.trim_subtraction_lowEquivalent W hκ hρ hs D.shell k
    (jetF54SamplingKernel_valid D k) hR (by linarith [Real.pi_pos])

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `jetF54Sampling_continuous`

```lean
theorem jetF54Sampling_continuous (d : ℝ) (hd : 0 < d) :
    Continuous (shellInverseFourierInterpolation (jetCircularSamplingCutoff d))
```

The positive circular cutoff scale is `d`. The conclusion gives continuity of the inverse Fourier kernel used in the sampler.

### `jetF54SamplingKernel_valid`

```lean
theorem jetF54SamplingKernel_valid (D : AdaptedInfraredCutoffData) (h : ℕ) :
    (jetF54SamplingKernel D).Valid D.shell h :=
  (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D h).2

/-- Every slow momentum is in the sampling plateau. -/
theorem jetF54SamplingKernel_includes (D : AdaptedInfraredCutoffData) (h : ℕ) :
    jetAdaptedLowRegion D h ⊆ Metric.closedBall 0 ((jetF54SamplingKernel D).plateau D.shell h) :=
  jetAdaptedLowRegion_subset_enlargedBall D h

/-- The sampled trim represents exact Taylor subtraction on the enclosing ball. -/
theorem jetF54_trim_subtraction (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) {K : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).LowEquivalent W.radius
      (K.add ((JetKernel.localize W.fermiPoint (infraredScale D.shell k)
        (K.localReadout (infraredScale D.shell k))).smul (-1)))
```

The adapted cutoff and scale are `D` and `h`. The standing chart margins give validity of the chosen sampler.

### `jetF54SamplingKernel_includes`

```lean
theorem jetF54SamplingKernel_includes (D : AdaptedInfraredCutoffData) (h : ℕ) :
    jetAdaptedLowRegion D h ⊆ Metric.closedBall 0 ((jetF54SamplingKernel D).plateau D.shell h) :=
  jetAdaptedLowRegion_subset_enlargedBall D h

/-- The sampled trim represents exact Taylor subtraction on the enclosing ball. -/
theorem jetF54_trim_subtraction (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) {K : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).LowEquivalent W.radius
      (K.add ((JetKernel.localize W.fermiPoint (infraredScale D.shell k)
        (K.localReadout (infraredScale D.shell k))).smul (-1)))
```

The actual adapted physical region is `jetAdaptedLowRegion D h`. The right side is its enclosing sampling plateau.

### `jetF54_trim_subtraction`

```lean
theorem jetF54_trim_subtraction (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) {K : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).LowEquivalent W.radius
      (K.add ((JetKernel.localize W.fermiPoint (infraredScale D.shell k)
        (K.localReadout (infraredScale D.shell k))).smul (-1)))
```

The finite input kernel is `K`. The ball of `W` lies in the plateau by `hR`. The right side subtracts the actual local Taylor coefficients in the original units.
-/
