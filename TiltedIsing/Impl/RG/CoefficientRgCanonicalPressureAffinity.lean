-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalAffinity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Tactic

/-! # Equal-density pressure affinity on the actual canonical torus laws -/

public section

namespace TiltedIsing.Impl.RG

open Set Lozenge Transfer
open scoped Classical

/-- The two nonconstant orientation densities determine the full pressure
differential in the source's logarithmic coordinates (Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem CoefficientRgCanonicalPressureTailData.fderiv_eq_of_density
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    {u v : ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (h : ∀ i : Fin 3, lozengeOrientationDensity (data.law u hu) i =
      lozengeOrientationDensity (data.law v hv) i) :
    fderiv ℝ data.pressure u = fderiv ℝ data.pressure v := by
  have h₁ := (data.gradient_density u hu).1.trans ((h 1).trans
    (data.gradient_density v hv).1.symm)
  have h₂ := (data.gradient_density u hu).2.trans ((h 0).trans
    (data.gradient_density v hv).2.symm)
  apply ContinuousLinearMap.ext
  intro x
  have hx : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [hx, map_add, map_smul, map_smul, h₁, h₂]
  rw [← map_smul, ← map_smul, ← map_add, ← hx]

/-- Convexity and equality of the endpoint differentials force the pressure
on the full segment to be the linear interpolation of its endpoint values
(the proof of Lemma 5.43 [`lem:pressure-equal-density`]). The positive densities imply that the recorded
differential is nonzero, hence the pressure is differentiable at both
endpoints, including at the boundary of the chart. -/
theorem CoefficientRgCanonicalPressureTailData.affine_on_segment_of_density
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    {u v : ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (hd : ∀ i : Fin 3, lozengeOrientationDensity (data.law u hu) i =
      lozengeOrientationDensity (data.law v hv) i)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    data.pressure ((1 - t) • u + t • v) =
      (1 - t) * data.pressure u + t * data.pressure v := by
  let L : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap u v
  let p := data.pressure ∘ L
  have hL : MapsTo L (Icc 0 1) U := by
    intro r hr
    rw [show L r = (1 - r) • u + r • v from AffineMap.lineMap_apply_module _ _ _]
    exact data.pressure_convex.1 hu hv
      (sub_nonneg.mpr hr.2) hr.1 (by ring)
  have hc : ConvexOn ℝ (Icc 0 1) p :=
    (data.pressure_convex.comp_affineMap L).subset hL (convex_Icc _ _)
  have hdAt {x : ℝ × ℝ} (hx : x ∈ U) : DifferentiableAt ℝ data.pressure x := by
    by_contra hn
    have he := (data.gradient_density x hx).1
    rw [fderiv_zero_of_not_differentiableAt hn, ContinuousLinearMap.zero_apply] at he
    exact (ne_of_gt ((data.law x hx).density_positive 1)) he.symm
  have h0 : L 0 = u := AffineMap.lineMap_apply_zero _ _
  have h1 : L 1 = v := AffineMap.lineMap_apply_one _ _
  have hdu : HasDerivAt p (fderiv ℝ data.pressure u (v - u)) 0 := by
    have hf : HasFDerivAt data.pressure (fderiv ℝ data.pressure u) (L 0) := by
      rw [h0]
      exact (hdAt hu).hasFDerivAt
    exact hf.comp_hasDerivAt 0 AffineMap.hasDerivAt_lineMap
  have hdv : HasDerivAt p (fderiv ℝ data.pressure v (v - u)) 1 := by
    have hf : HasFDerivAt data.pressure (fderiv ℝ data.pressure v) (L 1) := by
      rw [h1]
      exact (hdAt hv).hasFDerivAt
    exact hf.comp_hasDerivAt 1 AffineMap.hasDerivAt_lineMap
  have hder := congrArg (fun D : (ℝ × ℝ) →L[ℝ] ℝ => D (v - u))
    (data.fderiv_eq_of_density hu hv hd)
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have ho : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hs : fderiv ℝ data.pressure u (v - u) = p 1 - p 0 := by
    have hl := hc.le_slope_of_hasDerivAt hz ho zero_lt_one hdu
    have hr := hc.slope_le_of_hasDerivAt hz ho zero_lt_one hdv
    simp only [slope_def_field, sub_zero, div_one] at hl hr
    exact le_antisymm hl (hr.trans_eq hder.symm)
  have ha : p t = (1 - t) * p 0 + t * p 1 := by
    by_cases he : t = 0
    · simp [he]
    have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm he)
    have hlo := hc.le_slope_of_hasDerivAt hz ht hpos hdu
    rw [hs, slope_def_field, sub_zero, le_div_iff₀ hpos] at hlo
    have hhi := hc.2 hz ho (sub_nonneg.mpr ht.2) ht.1 (show 1 - t + t = 1 by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hhi
    exact le_antisymm hhi (by linarith)
  simpa only [p, Function.comp_apply, h0, h1, L, AffineMap.lineMap_apply_module] using ha

/-- At two equal-density weights in the liquid chart, the actual
canonical torus laws have a common strictly positive Hellinger lower
bound on every torus beyond the cutoff (the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalLaw_affinity_lower_of_density
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    (data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP)
    (T : RGTorusShape) (hT : T ∈ F.tori) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (hsize : NP ≤ (T.scale : ℕ))
    {u v : ℝ × ℝ} (hu : u ∈ U) (hv : v ∈ U)
    (hd : ∀ i : Fin 3, lozengeOrientationDensity (data.law u hu) i =
      lozengeOrientationDensity (data.law v hv) i) :
    Real.exp (-2 * data.pressure_error_constant) ≤
      ∑ M : RGTorusPerfectEdgeMatching T, Real.sqrt
        ((coefficientRgCanonicalLaw F hβ hξ T hT (data.weights u hu) hne M).toReal *
          (coefficientRgCanonicalLaw F hβ hξ T hT (data.weights v hv) hne M).toReal) := by
  let m := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hm : m ∈ U :=
    data.pressure_convex.1 hu hv
      (by norm_num) (by norm_num) (by norm_num)
  have h := data.affine_on_segment_of_density hu hv hd
    (show (1 / 2 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  have hp : data.pressure m = (data.pressure u + data.pressure v) / 2 := by
    change data.pressure m = _ at h
    linarith
  have ha := coefficientRgCanonicalLaw_affinity_lower_of_midpoint data T hT hne hsize
    hu hv hm rfl hp
  have huniv : @Finset.univ (RGTorusPerfectEdgeMatching T) (Fintype.ofFinite _) =
      Finset.univ := by ext M; simp
  rwa [huniv] at ha

/-! ## Statement

The basis evaluations are the two nonconstant orientation densities in
the same log chart. For endpoints with equal densities, apply
the supporting inequalities on the affine line through the endpoints.
The common line slope makes the pressure affine. The finite-volume
conclusion applies to the actual PMFs and uses the common pressure error
of the chart, with no dependence on the volume of the chosen torus.
-/

end TiltedIsing.Impl.RG
