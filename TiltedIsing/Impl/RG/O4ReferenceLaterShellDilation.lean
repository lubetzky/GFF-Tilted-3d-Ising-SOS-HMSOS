-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
public import TiltedIsing.Impl.RG.ReferencePlanarWidthTorusMeasure
import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Tactic

/-! # Spatial change of units between successive absorbed shells -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Shrinking all positions and the torus period by the same factor
can only decrease the Steiner weight with a fixed parameter. In
particular the factor two used between adjacent unit shell charts
requires no loss of spatial reserve. -/
theorem o4TorusSteinerWeight_dilate_le
    {I : Type*} [Fintype I] [Nonempty I]
    (L w : ℝ) (hL : 0 < L) (hw : 1 ≤ w) [Fact (0 < L)] [Fact (0 < w*L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (fun i => w⁻¹ • x i) ≤
      referenceUV_torusSteinerWeight (w*L) κ x := by
  classical
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  let T := AddCircle.equivAddCircle (w*L) L (mul_pos hw₀ hL).ne' hL.ne'
  let e := Equiv.prodCongr T.toEquiv T.toEquiv
  have he (z : ReferenceUVSquareTorus (w*L)) : e z = referencePlanar_widthTorusBack L w hL hw₀ z := rfl
  have hdist (y z : ReferenceUVSquareTorus (w*L)) : dist (e y) (e z) ≤ 1 * dist y z := by
    have hsub : e (y-z) = e y - e z := Prod.ext (map_sub T y.1 z.1) (map_sub T y.2 z.2)
    have hn := referencePlanar_widthTorusBack_norm L w hL hw₀ (y-z)
    rw [← he, hsub] at hn
    simpa only [one_mul, dist_eq_norm, hn] using
      mul_le_mul_of_nonneg_right hw (norm_nonneg (e y-e z))
  let v := fun i => referenceUV_toSquareTorus (w*L) (x i)
  have hv (i : I) : referenceUV_toSquareTorus L (w⁻¹ • x i) = e (v i) :=
    (referencePlanar_widthTorusBack_toSquareTorus L w hL hw₀ (x i)).symm
  have hh : Finset.univ.image (fun i => e (v i)) = (Finset.univ.image v).map e.toEmbedding := by
    ext y
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨v i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨z, ⟨i, hi⟩, hz⟩
      exact ⟨i, (congrArg e hi).trans hz⟩
  have hne : (Finset.univ.image v).Nonempty := Finset.univ_nonempty.image v
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  simp_rw [hv, hh]
  apply ENNReal.ofReal_le_ofReal
  simpa only [one_pow, Real.sqrt_one, one_mul] using
    referenceUV_steinerWeight_map_le e 1 le_rfl hdist κ hκ (Finset.univ.image v) hne

/-- The pushed pinned measure obeys the same weighted variation
budget in the next shell's spatial units. -/
theorem o4TorusSteinerVariation_dilate_le
    {I : Type*} [Fintype I] [Nonempty I]
    (L w : ℝ) (hL : 0 < L) (hw : 1 ≤ w) [Fact (0 < L)] [Fact (0 < w*L)]
    (κ : ℝ) (hκ : 0 ≤ κ) (μ : VectorMeasure (I → ℝ × ℝ) ℂ) :
    let δ := fun (x : I → ℝ × ℝ) i => w⁻¹ • x i
    (∫⁻ y, referenceUV_torusSteinerWeight L κ y ∂(μ.map δ).variation) ≤
      ∫⁻ y, referenceUV_torusSteinerWeight (w*L) κ y ∂μ.variation := by
  intro δ
  have hm : Measurable δ := Measurable.of_eval fun i =>
    (measurable_pi_apply i).const_smul (w⁻¹ : ℝ)
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans ?_
  rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ) hm]
  exact lintegral_mono (o4TorusSteinerWeight_dilate_le L w hL hw κ hκ)

end TiltedIsing.Impl.RG
