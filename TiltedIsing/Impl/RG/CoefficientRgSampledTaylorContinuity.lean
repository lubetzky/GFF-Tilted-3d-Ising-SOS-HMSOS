-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.InfraredCovarianceShellScaling
import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Continuity sampling on a moving chart -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- The inverse Fourier kernel of the plateau is continuous jointly
in its positive radius and real interpolation point. Scaling reduces
both parameters to a fixed unit profile (§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgF54Sampling_continuous :
    Continuous (fun v : {d : ℝ // 0 < d} × (ℝ × ℝ) =>
      shellInverseFourierInterpolation (jetCircularSamplingCutoff v.1.val) v.2) := by
  have h := jetF54Sampling_continuous 1 one_pos
  have hd : Continuous (fun v : {d : ℝ // 0 < d} × (ℝ × ℝ) => v.1.val) :=
    continuous_subtype_val.comp continuous_fst
  refine (((Complex.continuous_ofReal.comp hd).pow 2).mul
    (h.comp (hd.smul continuous_snd))).congr ?_
  rintro ⟨d, x⟩
  change (d.val : ℂ) ^ 2 *
      shellInverseFourierInterpolation (jetCircularSamplingCutoff 1) (d.val • x) =
    shellInverseFourierInterpolation (jetCircularSamplingCutoff d.val) x
  rw [shellInverseFourierInterpolation_rescale (jetCircularSamplingCutoff d.val) d.val d.property]
  have he : (fun q : ℝ × ℝ => (d.val : ℂ) * jetCircularSamplingCutoff d.val (d.val • q)) =
      fun q => (d.val : ℂ) * jetCircularSamplingCutoff 1 q := by
    funext q
    simp [jetCircularSamplingCutoff, smul_smul, d.property.ne']
  rw [he, shellInverseFourierInterpolation_const_mul, pow_two, mul_assoc]

private theorem coefficientRgF54Taylor_continuous
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (a : X → {d : ℝ // 0 < d}) (ha : Continuous a) (r : ℕ) (z y : ℤ × ℤ) :
    Continuous (fun x => ∫ t in (0 : ℝ)..1, ((1 - t) ^ (r - 1) : ℝ) •
      shellInverseFourierInterpolation (jetCircularSamplingCutoff (a x).val)
        (t • rgIntegerDisplacement z - rgIntegerDisplacement y)) := by
  let f (x : X) (t : ℝ) := ((1 - t) ^ (r - 1) : ℝ) •
    shellInverseFourierInterpolation (jetCircularSamplingCutoff (a x).val)
      (t • rgIntegerDisplacement z - rgIntegerDisplacement y)
  have harg : Continuous (fun p : X × ℝ => (a p.1, p.2 • rgIntegerDisplacement z - rgIntegerDisplacement y)) :=
    (ha.comp continuous_fst).prodMk ((continuous_snd.smul continuous_const).sub continuous_const)
  have hFactor : Continuous (fun p : X × ℝ => ((1 : ℝ) - p.2) ^ (r - 1)) :=
    ((continuous_const (y := (1 : ℝ))).sub
      (continuous_snd : Continuous (Prod.snd : X × ℝ → ℝ))).pow (r - 1)
  have hKernel := coefficientRgF54Sampling_continuous.comp harg
  have hf : Continuous (Function.uncurry f) := by
    exact (hFactor.smul hKernel).congr (fun p => rfl)
  have hc : Continuous (fun x => ∫ t in Set.Icc (0 : ℝ) 1, f x t) :=
    continuous_parametric_integral_of_continuous (μ := volume) (f := f) hf isCompact_Icc
  apply hc.congr
  intro x
  exact (integral_Icc_eq_integral_Ioc (f := f x)).trans (intervalIntegral.integral_of_le zero_le_one).symm

/-- The actual first and second Taylor sampling rows are continuous in
the moving chart. The interpolating argument ranges over the fixed
segment between the prescribed lattice points (§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgSampledTaylorRow_continuous
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    (D : X → AdaptedInfraredCutoffData) (k r : ℕ) (z y : ℤ × ℤ)
    (hScale : Continuous fun x => (D x).shell.dStar.val)
    (hInv : Continuous fun x => jetAdaptedMomentumInverse (D x)) :
    Continuous (fun x => @jetTaylorSampling (jetF54SamplingKernel (D x))
      (D x).shell k r z y) := by
  let d (x : X) := jetEnlargedSamplingRadius (D x) k
  have hs : Continuous fun x => infraredScale (D x).shell k := hScale.div_const _
  have hmax : Continuous fun x => max 1 ‖jetAdaptedMomentumInverse (D x)‖ :=
    continuous_const.max hInv.norm
  have hd : Continuous d := hmax.mul (hs.const_mul 2)
  have hdpos (x : X) : 0 < d x := mul_pos (zero_lt_one.trans_le (le_max_left _ _))
    (mul_pos (by norm_num) (div_pos (D x).shell.dStar.property (by positivity)))
  let a (x : X) : {d : ℝ // 0 < d} := ⟨d x, hdpos x⟩
  exact coefficientRgF54Taylor_continuous a (hd.subtype_mk _) r z y

end TiltedIsing.Impl.RG
