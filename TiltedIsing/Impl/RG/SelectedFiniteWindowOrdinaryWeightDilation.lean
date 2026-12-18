-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySeedMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticMomentDilation

/-! # Pulling the window diameter weight back through C.3 dilation -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem finiteWindow_torusSteinerWeight_le_of_dilation {I : Type*} [Fintype I] [Nonempty I]
    (L s κ : ℝ) (hL : 0 < L) (hs : 0 < s) (hκ : 0 ≤ κ)
    [Fact (0 < L)] [Fact (0 < s*L)] (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L 0 x ≤
      ENNReal.ofReal ((max 1 s⁻¹)^2) * referenceUV_torusSteinerWeight (s*L) κ (s • x) := by
  classical
  let z (i : I) := referenceUV_toSquareTorus L (x i)
  let y (i : I) := referenceUV_toSquareTorus (s*L) (s • x i)
  let X := Finset.univ.image z
  let Y := Finset.univ.image y
  have hdY : 0 ≤ Metric.diam (Y : Set (ReferenceUVSquareTorus (s*L))) :=
    Metric.diam_nonneg
  have hsub (T : ℝ) (u v : ℝ × ℝ) :
      referenceUV_toSquareTorus T (u-v) =
        referenceUV_toSquareTorus T u - referenceUV_toSquareTorus T v :=
    Prod.ext (AddCircle.coe_sub T u.1 v.1) (AddCircle.coe_sub T u.2 v.2)
  have hD : Metric.diam (X : Set (ReferenceUVSquareTorus L)) ≤
      s⁻¹ * Metric.diam (Y : Set (ReferenceUVSquareTorus (s*L))) := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hs.le) hdY) ?_
    intro p hp q hq
    have hp' : p ∈ Finset.univ.image z := hp
    have hq' : q ∈ Finset.univ.image z := hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq'
    change dist (referenceUV_toSquareTorus L (x i)) (referenceUV_toSquareTorus L (x j)) ≤ _
    rw [dist_eq_norm, ← hsub]
    have hh := torusNorm_le_dilated L s hL hs (x i - x j)
    have hscale : referenceUV_toSquareTorus (s*L) (s • (x i - x j)) = y i - y j := by
      rw [smul_sub]
      exact hsub (s*L) (s • x i) (s • x j)
    rw [hscale] at hh
    have hi : y i ∈ (Y : Set (ReferenceUVSquareTorus (s*L))) :=
      Finset.mem_image_of_mem y (Finset.mem_univ i)
    have hj : y j ∈ (Y : Set (ReferenceUVSquareTorus (s*L))) :=
      Finset.mem_image_of_mem y (Finset.mem_univ j)
    have hDist := Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded hi hj
    rw [dist_eq_norm] at hDist
    exact hh.trans (mul_le_mul_of_nonneg_left hDist (inv_nonneg.mpr hs.le))
  have hY : Y.Nonempty := Finset.univ_nonempty.image _
  have hA : 1 ≤ max 1 s⁻¹ := le_max_left _ _
  have hD' : 1 + Metric.diam (X : Set (ReferenceUVSquareTorus L)) ≤
      max 1 s⁻¹ * (1 + Metric.diam (Y : Set (ReferenceUVSquareTorus (s*L)))) := by
    rw [mul_add, mul_one]
    exact add_le_add hA (hD.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hdY))
  have hExp : 1 ≤ Real.exp (2*κ*referenceUV_steinerLength Y) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hκ) (referenceUV_steinerLength_nonneg Y hY))
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  simp only [Pi.smul_apply, mul_zero, zero_mul, Real.exp_zero, mul_one]
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change (1 + Metric.diam (X : Set (ReferenceUVSquareTorus L)))^2 ≤
    (max 1 s⁻¹)^2 * ((1 + Metric.diam (Y : Set (ReferenceUVSquareTorus (s*L))))^2 * _)
  rw [← mul_assoc, ← mul_pow]
  exact (pow_le_pow_left₀ (add_nonneg zero_le_one Metric.diam_nonneg) hD' 2).trans
    (le_mul_of_one_le_right (sq_nonneg _) hExp)

/-- The original torus diameter mass is controlled by the native mass
of the dilated measure. Its width factor precedes the field labels. -/
theorem finiteWindow_torusDiameterMass_le_of_dilation {f q : ℕ}
    (L s κ : ℝ) (hL : 0 < L) (hs : 0 < s) (hκ : 0 ≤ κ)
    [Fact (0 < L)] [Fact (0 < s*L)] (o : Slots f q) (μ : VM f q) :
    (∫⁻ x, referenceUV_torusSteinerWeight L 0 x ∂μ.variation) ≤
      ENNReal.ofReal ((max 1 s⁻¹)^2) *
        (∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ x ∂(μ.map (fun x => s • x)).variation) := by
  letI : Nonempty (Slots f q) := ⟨o⟩
  let S (x : Pos f q) := s • x
  let U (x : Pos f q) := s⁻¹ • x
  have hU : Measurable U := measurable_const_smul _
  have hSU : U ∘ S = id := by
    funext x
    change s⁻¹ • s • x = x
    rw [← mul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hUS (x : Pos f q) : S (U x) = x := by
    change s • s⁻¹ • x = x
    rw [← mul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hμ : μ = (μ.map S).map U := by
    rw [vmap_map μ (measurable_const_smul _) hU, hSU, VectorMeasure.map_id]
  calc
    _ ≤ ∫⁻ x, referenceUV_torusSteinerWeight L 0 x ∂(μ.map S).variation.map U := by
      apply lintegral_mono' _ le_rfl
      exact (congrArg VectorMeasure.variation hμ).le.trans VectorMeasure.variation_map_le
    _ = ∫⁻ x, referenceUV_torusSteinerWeight L 0 (U x) ∂(μ.map S).variation :=
      lintegral_map (referenceUV_torusSteinerWeight_measurable L 0) hU
    _ ≤ _ := by
      rw [← lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable (s*L) κ)]
      apply lintegral_mono
      intro x
      have h := finiteWindow_torusSteinerWeight_le_of_dilation L s κ hL hs hκ (U x)
      change _ ≤ ENNReal.ofReal ((max 1 s⁻¹)^2) * referenceUV_torusSteinerWeight (s*L) κ (S (U x)) at h
      rwa [hUS] at h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
