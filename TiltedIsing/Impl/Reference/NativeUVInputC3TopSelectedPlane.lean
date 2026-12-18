-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRealPeriod
public import TiltedIsing.Impl.RG.ReferencePlanarWidthLocalConvergence
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussianImages
import Mathlib.Tactic

/-! # The finite-cutoff C.3 volume limit at a fixed configuration

The period and width may vary together. The Gaussian factor tends to
the planar Gaussian at the limiting width. The signed finite logarithm
uses the transported band and keeps the same selected occurrences.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The reflected plane band including the same partial upper shell. -/
noncomputable def nativeUVC3TopPlaneBand (t : NativeUVC3TopDilation) (h M : ℕ)
    (ω : Bool) (x : ℝ × ℝ) : ℂ :=
  (∑ n ∈ Finset.range (M-h),
    shellInverseFourierInterpolation (nativeUVC3ShellPropagator ((M-n : ℕ) : ℤ) ω) (-x)) +
    shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t M ω) (-x)

/-- The finite-cutoff planar density for one retained selection. -/
noncomputable def nativeUVC3TopPlaneSelectedDensity {r q f : ℕ}
    (t : NativeUVC3TopDilation) (w : ℝ) (h M : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) : ℂ :=
  referencePlanar_barePotential (referencePlanar_widthPotential w) x *
    (referencePlanar_bareSelection χ s j).bandLogDensity (nativeUVC3TopPlaneBand t h M) x

/-- The selected finite-cutoff density on the lifted pinned central cell. -/
noncomputable def nativeUVC3TopLiftedSelectedDensity {r q f : ℕ}
    (t : NativeUVC3TopDilation) (w L : ℝ) (hL : 0 < L) (h M : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    ReferenceUVBarePositions r q → ℂ :=
  (referencePlanar_centralConfigs L (referenceUV_bareOutputSite s j)).indicator fun x =>
    referencePlanar_barePotential (referencePlanar_widthPeriodicLift w L) x *
      (referencePlanar_bareSelection χ s j).bandLogDensity (nativeUVC3TopSpatialBand L hL t h M) x

private theorem widthPotential_continuousAt {w : ℝ} (hw : 0 < w) (x : ℝ × ℝ) :
    ContinuousAt (fun z => referencePlanar_widthPotential z x) w := by
  simp only [referencePlanar_widthPotential, referencePlanar_dilatedGaussian_formula]
  have hn : w^2 ≠ 0 := pow_ne_zero _ hw.ne'
  refine Complex.continuous_ofReal.continuousAt.comp ?_
  fun_prop

private theorem widthPeriodicLift_tendsto_of_width_tendsto {a b w₀ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hw₀ : 0 < w₀)
    {ι : Type*} {F : Filter ι} (L : ι → {L : ℝ // 1 ≤ L}) (w : ι → ℝ)
    (hL : Tendsto L F atTop) (hw : Tendsto w F (𝓝 w₀))
    (hwb : ∀ᶠ i in F, w i ∈ Icc a b) (x : ℝ × ℝ) :
    Tendsto (fun i => referencePlanar_widthPeriodicLift (w i) (L i) x) F
      (𝓝 (referencePlanar_widthPotential w₀ x)) := by
  obtain ⟨D, hD, c, hc, H⟩ := nativeUVTorusPotential_imageError_le_on_interval ha hab
  have hside : Tendsto (fun i => (L i).val) F atTop := by
    refine tendsto_atTop.mpr fun R => ?_
    filter_upwards [hL.eventually (eventually_ge_atTop (⟨max 1 R, le_max_left _ _⟩ :
      {L : ℝ // 1 ≤ L}))] with i hi
    exact (le_max_right (1 : ℝ) R).trans hi
  have hzero : Tendsto
      (fun i => referencePlanar_widthPeriodicLift (w i) (L i) x -
        referencePlanar_widthPotential (w i) x) F (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn := Real.tendsto_sqrt_atTop.comp (hside.const_mul_atTop (inv_pos.mpr (ha.trans_le hab)))
    have hdecay := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop hc)).const_mul D
    simp only [Function.comp_apply, mul_zero] at hdecay
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hdecay
    filter_upwards [hwb, hside.eventually_ge_atTop (max b (4*‖x‖))] with i hi hLi
    have hp : 0 < (L i).val := zero_lt_one.trans_le (L i).property
    have hB := H (w i) hi.1 hi.2 (L i) hp ((le_max_left _ _).trans hLi) x
      (by linarith [(le_max_right b (4*‖x‖)).trans hLi])
    rw [show nativeUVTorusPotential (L i) (w i) hp (ha.trans_le hi.1)
      (referenceUV_toSquareTorus (L i) x) = referencePlanar_widthPeriodicLift (w i) (L i) x
      from congrFun (nativeUVTorusPotential_lift _ _ hp (ha.trans_le hi.1)) x] at hB
    simpa only [neg_mul] using hB
  have hplane : Tendsto (fun z => referencePlanar_widthPotential z x) (𝓝 w₀)
      (𝓝 (referencePlanar_widthPotential w₀ x)) := widthPotential_continuousAt hw₀ x
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hzero.add (hplane.comp hw)

/-- Fixed-cutoff selected densities converge pointwise along growing
real periods and convergent widths in the compact interval. This holds
with the upper dilation fixed and the original signs and pin. -/
theorem nativeUVC3TopLiftedSelectedDensity_tendsto
    {r q f : ℕ} [Nonempty (Fin (r+q))] {a b w₀ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hw₀ : 0 < w₀)
    {ι : Type*} {F : Filter ι} (L : ι → {L : ℝ // 1 ≤ L}) (w : ι → ℝ)
    (hL : Tendsto L F atTop) (hw : Tendsto w F (𝓝 w₀))
    (hwb : ∀ᶠ i in F, w i ∈ Icc a b)
    (t : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    Tendsto (fun i => nativeUVC3TopLiftedSelectedDensity t (w i) (L i)
      (zero_lt_one.trans_le (L i).property) h M χ s j x) F
      (𝓝 (nativeUVC3TopPlaneSelectedDensity t w₀ h M χ s j x)) := by
  have hpot : Tendsto (fun i => referencePlanar_barePotential
      (referencePlanar_widthPeriodicLift (w i) (L i)) x) F
      (𝓝 (referencePlanar_barePotential (referencePlanar_widthPotential w₀) x)) := by
    unfold referencePlanar_barePotential
    exact tendsto_finsetProd _ fun k _ =>
      widthPeriodicLift_tendsto_of_width_tendsto ha hab hw₀ L w hL hw hwb _
  have hband := (referencePlanar_bareSelection χ s j).bandLogDensity_tendsto
    (fun i => nativeUVC3TopSpatialBand (L i) (zero_lt_one.trans_le (L i).property) t h M)
    (nativeUVC3TopPlaneBand t h M) x
    (fun ω y => (nativeUVC3TopSpatialBand_realPeriod_tendsto t M h hh ω y).comp hL)
  have hinside : ∀ᶠ i in F, x ∈ referencePlanar_centralConfigs (L i)
      (referenceUV_bareOutputSite s j) := by
    have hall : ∀ k, ∀ᶠ i in F, ‖x k‖ ≤ (L i).val / 2 := by
      intro k
      let R : {L : ℝ // 1 ≤ L} := ⟨max 1 (2 * ‖x k‖), le_max_left _ _⟩
      filter_upwards [hL.eventually (eventually_ge_atTop R)] with i hi
      have h : 2 * ‖x k‖ ≤ (L i).val := (le_max_right _ _).trans hi
      linarith
    filter_upwards [eventually_all.mpr hall] with i hi
    unfold referencePlanar_centralConfigs
    intro k _
    dsimp only
    split_ifs
    · exact mem_univ _
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hi k
  refine (hpot.mul hband).congr' (hinside.mono fun i hi => ?_)
  dsimp only [nativeUVC3TopLiftedSelectedDensity]
  rw [indicator_of_mem hi]

end TiltedIsing.Impl.Reference
