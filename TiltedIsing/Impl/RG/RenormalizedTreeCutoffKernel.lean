-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeCutoffProjection
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeReconstruction
import Mathlib.Tactic

/-!
# The external cutoff as an absolutely summable lattice kernel

Step 1 of the proof of Proposition 5.12 [`st:first-external`]; eq. (5.13) [`eq:infrared-endpoint-norm`]. The inverse transform is
an actual function on the lattice, with uniform scale-rescaled weighted
L¹ cost. The torus reconstruction below fixes its Fourier convention.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The convolution kernel, in the source inverse-transform normalization. -/
@[expose] noncomputable def renormalizedExternalCutoffKernel
    (D : InfraredShellData) (j : ℕ) (x : ℤ × ℤ) : ℂ :=
  shellInverseFourierInterpolation (renormalizedExternalCutoff D j) (x.1, x.2)

/-- Uniform Gevrey decay and weighted L¹ cost of one projected leg.
Constants are chosen before the dispersion, scale, and weight exponent. -/
theorem renormalizedExternalCutoffKernel_bounds :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (D : InfraredShellData) (j : ℕ),
      2 * infraredScale D j ≤ 1 → ∀ a : ℝ,
      a ≤ c * Real.sqrt (2 * infraredScale D j) / 2 →
      (∀ x, ‖renormalizedExternalCutoffKernel D j x‖ ≤
        C * (2 * infraredScale D j) ^ 2 *
          Real.exp (-c * Real.sqrt (2 * infraredScale D j * momentumNorm (x.1,x.2)))) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖renormalizedExternalCutoffKernel D j x‖) ∧
      firstIntegrationExternalWeightedL1 a (renormalizedExternalCutoffKernel D j) ≤ C := by
  let ζ : ℝ × ℝ → ℂ := fun q => infraredExternalCutoffProfile q
  obtain ⟨hsm,A,B,hA,hB,hjet⟩ :=
    isGevreyTwo_ofReal infraredExternalCutoffProfile_gevreyTwo
  have hj (i : Unit) (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial ζ (a,b) q‖ ≤ A * B^(a+b) * (Nat.factorial (a+b) : ℝ)^2 :=
    (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hsm.contDiffOn q
      (Set.mem_univ q) a b).trans (hjet (a+b) q)
  obtain ⟨C,c,hC,hc,hb⟩ := firstIntegrationExternalProfile_bounds
    (fun _ : Unit => ζ) (fun _ => hsm) (fun _ => infraredExternalCutoffProfile_support)
    hA hB hj
  refine ⟨C,c,hC,hc,?_⟩
  intro D j hd a ha
  have hs : 0 < 2 * infraredScale D j := by
    have hp : 0 < infraredScale D j := div_pos D.dStar.property (by positivity)
    positivity
  have he : firstIntegrationRescaledSymbol ζ (2 * infraredScale D j) 0 0 =
      renormalizedExternalCutoff D j := by
    funext q
    simp only [firstIntegrationRescaledSymbol, pow_zero, one_mul, sub_zero,
      renormalizedExternalCutoff, ζ]
  have hh := hb () (2 * infraredScale D j) hs hd 0 0 a ha
  rw [he] at hh
  simp only [zero_add, pow_zero, mul_one] at hh
  exact hh

/-- The external chart is zero at every face of the fundamental square. -/
theorem renormalizedExternalCutoff_chart_boundary_zero (D : InfraredShellData) (j : ℕ)
    (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) :
    infraredUnitChart (renormalizedExternalCutoff D j) x = 0 := by
  obtain ⟨i, hi⟩ := hx
  let q : ℝ × ℝ := (2 * Real.pi * x 0, 2 * Real.pi * x 1)
  have hcomp : |2 * Real.pi * x i| ≤ ‖q‖ := by
    fin_cases i
    · exact norm_fst_le q
    · exact norm_snd_le q
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hcomp
  by_contra hz
  have hb := renormalizedExternalCutoff_support D j hz
  have hb' : ‖q‖ ≤ 4 * infraredScale D j := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb
  have hs := infraredScale_le_dStar D j
  have hc := D.chart_radius
  nlinarith [Real.pi_pos]

/-- Fourier coefficients are precisely the inverse transform, with the
negative lattice index required by the Fourier-series convention. -/
theorem renormalizedExternalCutoffKernel_fourierCoeff (D : InfraredShellData) (j : ℕ)
    (z : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
      (infraredCentralTorusLift (infraredUnitChart (renormalizedExternalCutoff D j))) z =
      renormalizedExternalCutoffKernel D j (-(z 0), -(z 1)) :=
  by
    simpa only [renormalizedExternalCutoffKernel, Int.cast_neg] using
      infraredUnitChart_fourierCoeff _ (renormalizedExternalCutoff_chart_boundary_zero D j) z

/-- Absolute summability for every scale follows from smooth compact
support, including the finitely many scales outside the small-scale bound. -/
theorem renormalizedExternalCutoffKernel_summable (D : InfraredShellData) (j : ℕ) :
    Summable (renormalizedExternalCutoffKernel D j) := by
  have hf : ContDiff ℝ ∞ (infraredUnitChart (renormalizedExternalCutoff D j)) :=
    (renormalizedExternalCutoff_contDiff D j).comp (by fun_prop [infraredUnitChart])
  have hs := renormalizedSmoothChart_coefficients_summable _ hf
    (renormalizedExternalCutoff_chart_boundary_zero D j)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    (finTwoArrowEquiv ℤ).trans (Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ))
  have he : UnitAddTorus.mFourierCoeff
      (infraredCentralTorusLift (infraredUnitChart (renormalizedExternalCutoff D j))) =
      fun z => renormalizedExternalCutoffKernel D j (e z) := by
    funext z
    exact renormalizedExternalCutoffKernel_fourierCoeff D j z
  rw [he] at hs
  exact e.summable_iff.mp hs

/-- Exact lattice series on the fundamental momentum chart. This is the
convolution symbol, rather than a newly stipulated Fourier multiplier. -/
theorem renormalizedExternalCutoffKernel_latticeSeries (D : InfraredShellData) (j : ℕ)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
    HasSum (fun z : Fin 2 → ℤ => renormalizedExternalCutoffKernel D j (-(z 0), -(z 1)) *
      UnitAddTorus.mFourier z
        ![(q.1 / (2 * Real.pi) : UnitAddCircle), (q.2 / (2 * Real.pi) : UnitAddCircle)])
      (renormalizedExternalCutoff D j q) := by
  let f := infraredUnitChart (renormalizedExternalCutoff D j)
  have hf : ContDiff ℝ ∞ f :=
    (renormalizedExternalCutoff_contDiff D j).comp (by fun_prop [infraredUnitChart])
  have hz := renormalizedExternalCutoff_chart_boundary_zero D j
  have hs := renormalizedSmoothChart_coefficients_summable f hf hz
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨infraredCentralTorusLift f, infraredCentralTorusLift_continuous hf.continuous hz⟩
  let x : Fin 2 → ℝ := ![q.1 / (2 * Real.pi), q.2 / (2 * Real.pi)]
  have hx : ∀ i, x i ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    intro i
    have ha : |if i = 0 then q.1 else q.2| ≤ Real.pi := by
      split_ifs
      · exact (norm_fst_le q).trans hq
      · exact (norm_snd_le q).trans hq
    have he : x i = (if i = 0 then q.1 else q.2) / (2 * Real.pi) := by
      fin_cases i <;> simp [x]
    rw [he, Set.mem_Icc, ← abs_le]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
    linarith
  have hh := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    (fun i => (x i : UnitAddCircle))
  have hv : F (fun i => (x i : UnitAddCircle)) = renormalizedExternalCutoff D j q := by
    rw [show F (fun i => (x i : UnitAddCircle)) = f x from
      infraredCentralTorusLift_coe f hz x hx]
    dsimp [f, infraredUnitChart, x]
    congr 1
    ext <;> field_simp
  rw [hv] at hh
  change HasSum (fun z => UnitAddTorus.mFourierCoeff
    (infraredCentralTorusLift (infraredUnitChart (renormalizedExternalCutoff D j))) z *
      UnitAddTorus.mFourier z (fun i => (x i : UnitAddCircle))) _ at hh
  simp_rw [renormalizedExternalCutoffKernel_fourierCoeff] at hh
  convert hh using 1
  funext z
  congr 2
  funext i
  fin_cases i <;> rfl

/-- On actual fields the convolution series is the identity, with no
restriction on the raw residue and with all sums absolutely convergent. -/
theorem renormalizedExternalCutoffKernel_on_field (D : InfraredShellData) (j : ℕ)
    (φ : RenormalizedScaleField D j) (q : ℝ × ℝ) :
    HasSum (fun z : Fin 2 → ℤ => renormalizedExternalCutoffKernel D j (-(z 0), -(z 1)) *
      UnitAddTorus.mFourier z
        ![(q.1 / (2 * Real.pi) : UnitAddCircle), (q.2 / (2 * Real.pi) : UnitAddCircle)] *
      φ.spectrum q) (φ.spectrum q) := by
  by_cases hz : φ.spectrum q = 0
  · simp only [hz, mul_zero]
    exact hasSum_zero
  have hq : ‖q‖ ≤ Real.pi := by
    have hp := (momentumProductNorm_le q).trans (φ.support hz).le
    have hs := infraredScale_le_dStar D j
    have hc := D.chart_radius
    linarith [D.dStar.property]
  have hh := (renormalizedExternalCutoffKernel_latticeSeries D j q hq).mul_right (φ.spectrum q)
  rw [φ.externalCutoff_spectrum] at hh
  exact hh

end TiltedIsing.Impl.RG
