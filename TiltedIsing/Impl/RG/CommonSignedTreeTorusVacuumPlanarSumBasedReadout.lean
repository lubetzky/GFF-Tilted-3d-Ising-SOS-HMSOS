-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic

/-! # Centered mixed readout of a finite-window vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

/-- The two labelled directions use the same factorial normalization as
the physical coefficient readout. -/
theorem vacuumPlanar_two_readout_eq_directional_of_analyticAt
    {E : Finset CoefficientRgEdge} (f : CoefficientRgFiniteSource E → ℂ)
    (hf : AnalyticAt ℂ f 0) (e : Fin 2 → E) :
    let v (i : Fin 2) : CoefficientRgFiniteSource E := Pi.single (e i) 1
    coefficientRgSourceTaylorReadout f e = (2 : ℂ)⁻¹ * sourceDirectionalDerivative [v 0,v 1] f 0 := by
  intro v
  unfold coefficientRgSourceTaylorReadout
  have hdiff := (hf.contDiffAt : ContDiffAt ℂ (2 : ℕ) f 0).differentiableAt_iteratedFDeriv
    (m := 1) (by norm_num)
  rw [hdiff.iteratedFDeriv_succ_apply_left' (m := v)]
  simp [sourceDirectionalDerivative, iteratedFDeriv_one_apply, Fin.tail]

private theorem vacuumPlanar_basedLog_first_germ
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → ℂ} {x : X} (hf : AnalyticAt ℂ f x) (h0 : f x ≠ 0) (b : X) :
    (fun y => fderiv ℂ (fun z => Complex.log (f z / f x)) y b) =ᶠ[𝓝 x]
      fun y => fderiv ℂ f y b * (f y)⁻¹ := by
  let g (y : X) := f y / f x
  have hg : ContinuousAt g x := hf.continuousAt.div_const _
  have hx : g x ∈ Complex.slitPlane := by simpa only [g, div_self h0] using Complex.one_mem_slitPlane
  filter_upwards [hg.eventually (Complex.isOpen_slitPlane.mem_nhds hx), hf.eventually_analyticAt,
    hf.continuousAt.eventually_ne h0] with y hy hfy hny
  have hd := ((hfy.differentiableAt.hasFDerivAt).mul_const (f x)⁻¹).clog hy
  rw [show (fun z => Complex.log (f z / f x)) = (fun z => Complex.log (f z * (f x)⁻¹)) from
    funext (fun z => by rw [div_eq_mul_inv]), hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  field_simp [h0, hny]

/-- The mixed source derivative of the centered log is the exact
connected combination of the four unnormalized vacuum moments.
The directions are ordered, even when they are equal. -/
theorem vacuumPlanar_basedLog_directional_two_of_analyticAt
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : X → ℂ} {x : X} (hf : AnalyticAt ℂ f x) (h0 : f x ≠ 0) (a b : X) :
    sourceDirectionalDerivative [a,b] (fun y => Complex.log (f y / f x)) x =
      sourceDirectionalDerivative [a,b] f x / f x -
        (sourceDirectionalDerivative [a] f x * sourceDirectionalDerivative [b] f x) / (f x) ^ 2 := by
  let g (y : X) := fderiv ℂ f y b
  have hg : AnalyticAt ℂ g x := ((ContinuousLinearMap.apply ℂ ℂ b).analyticAt _).comp hf.fderiv
  have hi := (hasDerivAt_inv h0).comp_hasFDerivAt x hf.differentiableAt.hasFDerivAt
  have hprod := hg.differentiableAt.hasFDerivAt.mul hi
  simp only [sourceDirectionalDerivative]
  rw [(vacuumPlanar_basedLog_first_germ hf h0 b).fderiv_eq]
  change fderiv ℂ (g * ((fun y : ℂ => y⁻¹) ∘ f)) x a = fderiv ℂ g x a / f x - _
  rw [hprod.fderiv]
  simp only [ContinuousLinearMap.add_apply, smul_apply, smul_eq_mul, Function.comp_apply, g]
  field_simp [h0]
  <;> ring

/-- Convergence of the four moments is enough to pass the normalized
two-source readout through a fixed-window covariance limit. -/
theorem vacuumPlanar_basedLog_directional_two_tendsto_of_moments
    {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (l : Filter I) (f : I → X → ℂ) (g : X → ℂ) (x a b : X)
    (hf : ∀ᶠ i in l, AnalyticAt ℂ (f i) x) (hg : AnalyticAt ℂ g x) (h₀ : g x ≠ 0)
    (hbase : Tendsto (fun i => f i x) l (𝓝 (g x)))
    (ha : Tendsto (fun i => sourceDirectionalDerivative [a] (f i) x) l
        (𝓝 (sourceDirectionalDerivative [a] g x)))
    (hb : Tendsto (fun i => sourceDirectionalDerivative [b] (f i) x) l
        (𝓝 (sourceDirectionalDerivative [b] g x)))
    (hab : Tendsto (fun i => sourceDirectionalDerivative [a,b] (f i) x) l
        (𝓝 (sourceDirectionalDerivative [a,b] g x))) :
    Tendsto (fun i => sourceDirectionalDerivative [a,b] (fun y => Complex.log (f i y / f i x)) x) l
      (𝓝 (sourceDirectionalDerivative [a,b] (fun y => Complex.log (g y / g x)) x)) := by
  rw [vacuumPlanar_basedLog_directional_two_of_analyticAt hg h₀]
  refine ((hab.div hbase h₀).sub ((ha.mul hb).div (hbase.pow 2) (pow_ne_zero _ h₀))).congr' ?_
  filter_upwards [hf, hbase.eventually_ne h₀] with i hi hni
  exact (vacuumPlanar_basedLog_directional_two_of_analyticAt hi hni a b).symm

end TiltedIsing.Impl.RG.Packet3

