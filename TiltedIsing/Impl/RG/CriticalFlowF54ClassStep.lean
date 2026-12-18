-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCausalOuterChart
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.JetKernelLowClassReadout
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelLocalNorm
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # One sampled subtraction on the causal action class

Normalization commutes with the low-form comparison.
The exact remainder of the raw integrated kernel is represented by
the trim of any finite representative on the enclosing ball.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Each low form is homogeneous in the number of field pairs, so
normalizing the fields preserves equality of the full low forms. -/
theorem JetKernel.LowEquivalent.normalize
    {p : Fin 2 → ℝ × ℝ} {R : ℝ} {K L : JetKernel p}
    (h : K.LowEquivalent R L) (ζ : ℂ) :
    (K.normalize ζ).LowEquivalent R (L.normalize ζ) := by
  intro n φ hφ
  have hn (V : JetKernel p) :
      (V.normalize ζ).lowForm n φ = ζ⁻¹ ^ ((n + 2) / 2) * V.lowForm n φ := by
    simp only [JetKernel.lowForm, JetKernel.normalize, mul_assoc, tsum_mul_left,
      ← Finset.mul_sum]
    ring
  rw [hn, hn, h n φ hφ]

/-- A sampled normalized output represents the same exact Taylor
remainder as the raw normalized output on the ball. The raw
and sampled inputs here are the already integrated kernels. -/
theorem criticalF54_sampled_trim_represents_raw_remainder
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) {U V : JetKernel W.fermiPoint}
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    (h : U.LowEquivalent W.radius V) (hU : U.FiniteAt κ ρ s)
    (hV : V.FiniteAt κ ρ s) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    (V.trim D.shell k).LowEquivalent W.radius
      (sourceRGRemainder (infraredScale D.shell k) U) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let t := infraredScale D.shell k
  have hsmall : W.radius < Real.pi / 2 := by
    have hp := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).2
    linarith
  have hloc := h.localReadout_eq_of_finiteAt W hsmall hU hV hκ.le hρ hs t
  let A := (JetKernel.localize W.fermiPoint t (U.localReadout t)).smul (-1)
  have hA : A.FiniteAt κ ρ s :=
    ((JetKernel.localize_isOnsite W.fermiPoint t (U.localReadout t)).finiteAt_of_degree_bound 4
      (JetKernel.localize_value_eq_zero_of_four_lt W.fermiPoint t (U.localReadout t)) κ ρ s).smul _
  have hadd : (U.add A).LowEquivalent W.radius (V.add A) :=
    h.add_of_finiteAt (fun _ _ _ => rfl) hU hV hA hA hκ.le hρ hs
  have hsub := jetF54_trim_subtraction D k W hV hκ hρ hs hR
  intro n φ hφ
  exact (hsub n φ hφ).trans (by
    simpa only [A, t, sourceRGRemainder, hloc] using (hadd n φ hφ).symm)

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `JetKernel.LowEquivalent.normalize`

```lean
theorem JetKernel.LowEquivalent.normalize
 {p: Fin 2 → ℝ × ℝ} {R: ℝ} {K L: JetKernel p}
 (h: K.LowEquivalent R L) (ζ : ℂ):
 (K.normalize ζ).LowEquivalent R (L.normalize ζ)
```

The two forms agree by `h`. The same ratio `ζ` rescales both forms degree by degree.

### `criticalF54_sampled_trim_represents_raw_remainder`

```lean
theorem criticalF54_sampled_trim_represents_raw_remainder
 (D: AdaptedInfraredCutoffData) (k: ℕ)
 (W: RenormalizedQuasiparticleInteraction) {U V: JetKernel W.fermiPoint}
 {κ ρ s: ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (hR: W.radius ≤ jetEnlargedSamplingRadius D k)
 (h: U.LowEquivalent W.radius V) (hU: U.FiniteAt κ ρ s)
 (hV: V.FiniteAt κ ρ s):
 letI: JetSamplingKernel := jetF54SamplingKernel D
 (V.trim D.shell k).LowEquivalent W.radius
 (sourceRGRemainder (infraredScale D.shell k) U)
```

The raw and sampled integrated kernels are `U` and `V`. Their equality on the finite low-form carrier is `h`. The result compares the trim of the sampled output to the exact remainder of the raw output.
-/
