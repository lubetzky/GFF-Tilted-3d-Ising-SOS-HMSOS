-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
public import TiltedIsing.Impl.RG.ReferencePlanarWidthHessianBound
import Mathlib.Tactic

/-! # Uniform periodized Gaussian budgets on a compact width interval

The Gaussian is normalized under a real dilation of the torus. Scaling
down from the largest width preserves the weighted mass bound and costs
an inverse square in the supremum and the integrated Hessian bound.
-/

public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem nativeGaussian_liftAux (L w T : ℝ) (hw : 0 < w) (hT : 0 < T)
    (e : w*T = L) :
    (fun x => referencePlanar_widthTorusPotential T w hT hw
      (cast (congrArg ReferenceUVSquareTorus e.symm) (referenceUV_toSquareTorus L x))) =
      referencePlanar_widthPeriodicLift w L := by
  subst L
  exact referencePlanar_widthTorusPotential_lift T w hT hw

/-- The native quotient potential lifts to the physical Gaussian
periodization at its own width. -/
theorem nativeUVTorusPotential_lift (L w : ℝ) (hL : 0 < L) (hw : 0 < w) :
    nativeUVTorusPotential L w hL hw ∘ referenceUV_toSquareTorus L =
      referencePlanar_widthPeriodicLift w L :=
  nativeGaussian_liftAux L w (L/w) hw (div_pos hL hw) (mul_div_cancel₀ L hw.ne')

private theorem widthPeriodicLift_scale (s W L : ℝ) (hs : 0 < s) (hW : 0 < W)
    (x : ℝ × ℝ) :
    referencePlanar_widthPeriodicLift (s*W) (s*L) x =
      (((s^2)⁻¹ : ℝ) : ℂ) * referencePlanar_widthPeriodicLift W L (s⁻¹ • x) := by
  have hside : s*L/(s*W) = L/W := by field_simp
  have hx : (s*W)⁻¹ • x = W⁻¹ • (s⁻¹ • x) := by
    rw [mul_inv_rev, smul_smul]
  unfold referencePlanar_widthPeriodicLift
  rw [hx]
  have hquot := congrArg (fun T : ℝ => referenceUV_gaussianTorusPotential T
    (referenceUV_toSquareTorus T (W⁻¹ • s⁻¹ • x))) hside
  rw [hquot, mul_pow, mul_inv_rev, Complex.ofReal_mul]
  ring

private theorem torusEdgeWeight_shrink (L κ s : ℝ) [Fact (0 < L)] (hκ : 0 ≤ κ)
    (hs₁ : s ≤ 1) (z : ReferenceUVSquareTorus L) :
    referenceUV_torusScalarEdgeWeight L (κ * Real.sqrt s) z ≤
      referenceUV_torusScalarEdgeWeight L κ z := by
  have hroot : Real.sqrt s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs₁
  unfold referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
  apply ENNReal.ofReal_le_ofReal
  gcongr
  exact mul_le_of_le_one_right hκ hroot

private theorem potentialBounds_scaleDown (W L s κ A B D : ℝ)
    [Fact (0 < L)] (hL : 0 < L) (hW : 0 < W) (hs : 0 < s) (hs₁ : s ≤ 1)
    [Fact (0 < s*L)] (hκ : 0 ≤ κ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hv : ReferenceUVTorusPotentialBounds L κ A B D (nativeUVTorusPotential L W hL hW)) :
    ReferenceUVTorusPotentialBounds (s*L) κ ((s^2)⁻¹*A) B ((s^2)⁻¹*D)
      (nativeUVTorusPotential (s*L) (s*W) (mul_pos hs hL) (mul_pos hs hW)) := by
  let v := nativeUVTorusPotential L W hL hW
  let v' := nativeUVTorusPotential (s*L) (s*W) (mul_pos hs hL) (mul_pos hs hW)
  let back := referencePlanar_widthTorusBack L s hL hs
  let c : ℝ := (s^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hb := referencePlanar_widthTorusBack_continuous L s hL hs
  have hback (x : ℝ × ℝ) : back (referenceUV_toSquareTorus (s*L) x) =
      referenceUV_toSquareTorus L (s⁻¹ • x) :=
    referencePlanar_widthTorusBack_toSquareTorus L s hL hs x
  have heq (z : ReferenceUVSquareTorus (s*L)) : v' z = (c : ℂ) * v (back z) := by
    let x := referenceUV_squareCellLift (s*L) z
    have hx : referenceUV_toSquareTorus (s*L) x = z := referenceUV_squareCellLift_quotient _ _
    rw [← hx]
    change (v' ∘ referenceUV_toSquareTorus (s*L)) x =
      (c : ℂ) * v (back (referenceUV_toSquareTorus (s*L) x))
    rw [show v' ∘ referenceUV_toSquareTorus (s*L) = referencePlanar_widthPeriodicLift (s*W) (s*L)
        from nativeUVTorusPotential_lift _ _ _ _,
      hback]
    change _ = (c : ℂ) * (v ∘ referenceUV_toSquareTorus L) (s⁻¹ • x)
    rw [show v ∘ referenceUV_toSquareTorus L = referencePlanar_widthPeriodicLift W L
      from nativeUVTorusPotential_lift _ _ _ _]
    exact widthPeriodicLift_scale s W L hs hW x
  have hvc : Continuous v' := (continuous_const.mul (hv.continuous.comp hb)).congr (fun z => (heq z).symm)
  have hwMass (a C : ℝ) (ha : 0 ≤ a) (hC : 0 ≤ C) (F : ReferenceUVSquareTorus L → ℝ≥0∞)
      (hF : Measurable F)
      (hMass : (∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z * F z) ≤ ENNReal.ofReal C) :
      (∫⁻ z, referenceUV_torusScalarEdgeWeight (s*L) κ z * (ENNReal.ofReal a * F (back z))) ≤
        ENNReal.ofReal (a * (s^2 * C)) := by
    have hsmaller := (lintegral_mono (fun z =>
      mul_le_mul' (torusEdgeWeight_shrink L κ s hκ hs₁ z) (le_refl (F z)))).trans hMass
    simpa only [max_eq_left hs₁, one_pow, one_mul] using
      referencePlanar_widthTorus_scaled_majorant_mass L s κ C a hL hs hκ hC ha F hF hsmaller
  have hSup (z : ReferenceUVSquareTorus (s*L)) : ‖v' z‖ ≤ c*A := by
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (hv.supNorm _) hc.le
  refine ⟨hvc, ?_, hSup, ?_, ?_⟩
  · intro z
    have hn : back (-z) = -back z := by
      unfold back referencePlanar_widthTorusBack
      apply Prod.ext <;> simp [map_neg]
    change v' (-z) = v' z
    rw [heq, heq, hn]
    exact congrArg ((c : ℂ) * ·) (hv.even (back z))
  · have hvi : Integrable v volume :=
      hv.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hv'i : Integrable v' volume :=
      hvc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hMass := hv.variation
    rw [Measure.variation_withDensityᵥ hvi, lintegral_withDensity_eq_lintegral_mul₀
      hv.continuous.measurable.enorm.aemeasurable
      (referenceUV_torusScalarEdgeWeight_measurable L κ).aemeasurable] at hMass
    rw [Measure.variation_withDensityᵥ hv'i, lintegral_withDensity_eq_lintegral_mul₀
      hvc.measurable.enorm.aemeasurable
      (referenceUV_torusScalarEdgeWeight_measurable (s*L) κ).aemeasurable]
    have h := hwMass c B hc.le hB (fun z => ‖v z‖ₑ) hv.continuous.measurable.enorm
      (by simpa only [Pi.mul_apply, mul_comm] using hMass)
    have hcscale : c * (s^2 * B) = B := by dsimp [c]; field_simp
    rw [hcscale] at h
    simpa only [Pi.mul_apply, heq, enorm_mul, ← ofReal_norm (c : ℂ), Complex.norm_real,
      Real.norm_of_nonneg hc.le, mul_comm (ENNReal.ofReal c * _)] using h
  · obtain ⟨hC2, F, hFm, hF, hFmass⟩ := hv.hessian
    let S : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := s⁻¹ • ContinuousLinearMap.id ℝ _
    let g := v ∘ referenceUV_toSquareTorus L
    have hS : ‖S‖ ≤ s⁻¹ := by simp [S, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    have he : v' ∘ referenceUV_toSquareTorus (s*L) = (c : ℂ) • (g ∘ S) := by
      funext x
      simp [Function.comp_apply, heq, hback, g, S]
    have hgS : ContDiff ℝ 2 (g ∘ S) := hC2.comp S.contDiff
    let a := c*(s⁻¹)^2
    have ha : 0 ≤ a := by dsimp [a]; positivity
    refine ⟨by rw [he]; exact hgS.const_smul (c : ℂ), fun z => ENNReal.ofReal a * F (back z),
      measurable_const.mul (hFm.comp hb.measurable), fun x => ?_, ?_⟩
    · rw [he, iteratedFDeriv_const_smul_apply hgS.contDiffAt, S.iteratedFDeriv_comp_right hC2 x le_rfl]
      calc
        ‖(c : ℂ) • (iteratedFDeriv ℝ 2 g (S x)).compContinuousLinearMap (fun _ => S)‖ₑ
            ≤ ENNReal.ofReal a * ‖iteratedFDeriv ℝ 2 g (S x)‖ₑ := by
          dsimp [a]
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul ha,
            norm_smul, Real.norm_of_nonneg hc.le, mul_assoc]
          apply ENNReal.ofReal_le_ofReal
          refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_) hc.le
          rw [mul_comm ((s⁻¹)^2)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hS 2) (norm_nonneg _)
        _ ≤ ENNReal.ofReal a * F (back (referenceUV_toSquareTorus (s*L) x)) := by
          rw [hback]
          exact mul_le_mul' le_rfl (hF (S x))
    · have h := hwMass a D ha hD F hFm hFmass
      have hscale : a * (s^2 * D) = c*D := by dsimp [a]; field_simp
      rwa [hscale] at h

/-- All three periodized Gaussian budgets are uniform on any positive
closed width interval and for every side at least one. -/
theorem nativeUVTorusPotential_uniformBounds_on_interval (w₀ w₁ κ : ℝ)
    (hw₀ : 0 < w₀) (hw₁ : w₀ ≤ w₁) (hκ : 0 ≤ κ) :
    ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ (w : ℝ) (hw : w₀ ≤ w), w ≤ w₁ → ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
        ReferenceUVTorusPotentialBounds L κ A B D
          (nativeUVTorusPotential L w hL (hw₀.trans_le hw)) := by
  have hW := hw₀.trans_le hw₁
  obtain ⟨A, B, D, hA, hB, hD, H⟩ := nativeUVTorusPotential_uniformBounds w₁ κ hW hκ
  let C := ((w₀/w₁)^2)⁻¹
  refine ⟨C*A, B, C*D, by positivity, hB, by positivity, ?_⟩
  intro w hw hWw L inst hL hL₁
  let s := w/w₁
  let T := L/s
  have hs : 0 < s := div_pos (hw₀.trans_le hw) hW
  have hs₁ : s ≤ 1 := (div_le_one hW).mpr hWw
  have hT : 0 < T := div_pos hL hs
  have hT₁ : 1 ≤ T := (one_le_div hs).mpr (hs₁.trans hL₁)
  have periodT : Fact (0 < T) := ⟨hT⟩
  have periodScaled : Fact (0 < s*T) := ⟨mul_pos hs hT⟩
  have H' := potentialBounds_scaleDown w₁ T s κ A B D hT hW hs hs₁ hκ hB hD (H T hT hT₁)
  have hsC : (s^2)⁻¹ ≤ C := by
    have hp : 0 < (w₀/w₁)^2 := by positivity
    apply inv_anti₀ hp
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw hW.le) 2
  have eL : s*T = L := mul_div_cancel₀ L hs.ne'
  have ew : s*w₁ = w := div_mul_cancel₀ w hW.ne'
  have H'' : ReferenceUVTorusPotentialBounds L κ ((s^2)⁻¹*A) B ((s^2)⁻¹*D)
      (nativeUVTorusPotential L w hL (hw₀.trans_le hw)) := by
    have transport (L' w' : ℝ) [Fact (0 < L')] (hL' : 0 < L') (hw' : 0 < w')
        (e : L' = L) (e' : w' = w) (J : ReferenceUVTorusPotentialBounds L' κ ((s^2)⁻¹*A) B ((s^2)⁻¹*D)
          (nativeUVTorusPotential L' w' hL' hw')) :
        ReferenceUVTorusPotentialBounds L κ ((s^2)⁻¹*A) B ((s^2)⁻¹*D)
          (nativeUVTorusPotential L w hL (hw₀.trans_le hw)) := by
      subst L'
      subst w'
      exact J
    exact transport _ _ _ _ eL ew H'
  obtain ⟨hv, he, hsup, hmass, hd, F, hm, hbound, hF⟩ := H''
  exact ⟨hv, he, fun x => (hsup x).trans (mul_le_mul_of_nonneg_right hsC hA),
    hmass, hd, F, hm, hbound, hF.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsC hD))⟩

/-- Compact positive width sets give common bounds for the periodized
Gaussian, its weighted variation, and its weighted Hessian. -/
theorem nativeUVTorusPotential_uniformBounds_on_compact (K : Set ℝ) (hK : IsCompact K)
    (hpos : K ⊆ Ioi 0) (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ A B D : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ D ∧
      ∀ (w : ℝ) (hw : w ∈ K) (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
        ReferenceUVTorusPotentialBounds L κ A B D (nativeUVTorusPotential L w hL (hpos hw)) := by
  by_cases hn : K.Nonempty
  · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hn continuous_id.continuousOn
    obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hn continuous_id.continuousOn
    obtain ⟨A, B, D, hA, hB, hD, H⟩ :=
      nativeUVTorusPotential_uniformBounds_on_interval a b κ (hpos ha) (hmin hb) hκ
    exact ⟨A, B, D, hA, hB, hD, fun w hw L _ hL hL₁ => H w (hmin hw) (hmax hw) L hL hL₁⟩
  · exact ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, fun w hw => (hn ⟨w, hw⟩).elim⟩

end TiltedIsing.Impl.Reference
