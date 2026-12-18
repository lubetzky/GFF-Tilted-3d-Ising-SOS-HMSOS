-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusPotentialBudgets
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import TiltedIsing.Impl.RG.ReferenceUVTorusBaseChart
import TiltedIsing.Impl.RG.ReferenceUVTorusCellLift
import Mathlib.Tactic

/-! # The potential leaves of the UV chain without evenness 

The five evenness leaves of the
ultraviolet chain are generalized to a NON-EVEN potential `v` (needed for the modulated potentials of the
insertion half of route X's input (U)). This file treats the three leaves that are pure
change-of-variables statements, as NEW declarations; the even versions are unchanged and
follow from these when `v ∘ neg = v`.

* L4 (edge budget, `referenceUV_torusPotentialEdgeBudget_eq`): evenness is NOT needed; the
 weight depends only on `‖z‖` and Haar measure of the torus is reflection invariant.
* L2 (edge map, `referenceUV_torusPotentialEdge_map`): oriented, the pushforward is the density
 of `v ∘ neg`.
* L3 (density reflection, `referenceUV_torusPotentialDensity_map_neg_eq`): oriented, the
 reflected density is the density of `v ∘ neg`.
* L1 (bare vertex order, `referenceUV_bareInteraction_reversedDensityOrder_eq_fourier_of_even`):
 oriented, the reversed density order is the Fourier interaction of `v ∘ neg`.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- Reflection preserves the Haar measure of the square torus (a public copy of the private
`squareTorus_neg_preserving`, `ReferenceUVTorusSmoothedScalarProduct.lean`). -/
theorem referenceUV_squareTorus_neg_measurePreserving (L : ℝ) [Fact (0 < L)] :
    MeasurePreserving Neg.neg (volume : Measure (ReferenceUVSquareTorus L)) volume := by
  let Q := referenceUV_toSquareTorus L
  let C := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let m := (volume : Measure (ℝ × ℝ)).restrict C
  have hQ : MeasurePreserving Q m volume := referenceUV_squareCell_measurePreserving L
  have hV : MeasurePreserving Neg.neg (volume : Measure (ℝ × ℝ)) volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hC : (Neg.neg : (ℝ × ℝ) → ℝ × ℝ) ⁻¹' C = C := by
    ext x
    simp [C, Metric.mem_closedBall, dist_zero_right, norm_neg]
  have hm : MeasurePreserving Neg.neg m m := by
    refine ⟨measurable_neg, ?_⟩
    change Measure.map Neg.neg (volume.restrict C) = volume.restrict C
    conv_lhs => rw [← hC]
    rw [← Measure.restrict_map measurable_neg measurableSet_closedBall, hV.map_eq]
  have h := (hQ.comp hm).map_eq
  change Measure.map (Neg.neg ∘ Q) m = volume at h
  rw [← Measure.map_map measurable_neg hQ.measurable, hQ.map_eq] at h
  exact ⟨measurable_neg, h⟩

/-- **L3, oriented.** The reflection of the potential density is the density of the reflected
potential; no evenness. -/
theorem referenceUV_torusPotentialDensity_map_neg_eq_reflected
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let m : Measure (ReferenceUVSquareTorus L) := volume
    (m.withDensityᵥ v).map Neg.neg = m.withDensityᵥ (v ∘ Neg.neg) := by
  intro m
  have hm : MeasurePreserving Neg.neg m m := referenceUV_squareTorus_neg_measurePreserving L
  have hi : Integrable v m :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : Integrable (v ∘ Neg.neg) m := hm.integrable_comp_of_integrable hi
  ext S hS
  rw [VectorMeasure.map_apply _ measurable_neg hS, withDensityᵥ_apply hi (measurable_neg hS),
    withDensityᵥ_apply he hS]
  have hmap : (m.restrict (Neg.neg ⁻¹' S)).map Neg.neg = m.restrict S := by
    rw [← Measure.restrict_map measurable_neg hS, hm.map_eq]
  rw [← hmap, integral_map measurable_neg.aemeasurable
    (hv.comp continuous_neg).measurable.aestronglyMeasurable]
  simp only [Function.comp_apply, neg_neg]

/-- The even case of L3 is the existing statement. -/
theorem referenceUV_torusPotentialDensity_map_neg_eq_of_reflected
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hev : ∀ x, v (-x) = v x) :
    let m : Measure (ReferenceUVSquareTorus L) := volume
    (m.withDensityᵥ v).map Neg.neg = m.withDensityᵥ v := by
  intro m
  have h : v ∘ Neg.neg = v := funext hev
  have := referenceUV_torusPotentialDensity_map_neg_eq_reflected L v hv
  rwa [h] at this

/-- **L2, oriented.** The coordinate quotient sends the lifted displacement potential
`x ↦ v(Q(-x))` to the Haar density of `v ∘ neg`; no evenness. -/
theorem referenceUV_torusPotentialEdge_map_reflected
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (m.withDensityᵥ (fun x => v (referenceUV_toSquareTorus L (-x)))).map
      (referenceUV_toSquareTorus L) = volume.withDensityᵥ (v ∘ Neg.neg) := by
  intro m
  let Q := referenceUV_toSquareTorus L
  let v' := v ∘ Neg.neg
  have hv' : Continuous v' := hv.comp continuous_neg
  have hm : MeasurePreserving Q m volume := referenceUV_squareCell_measurePreserving L
  have hi : Integrable v' volume :=
    hv'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hV (x : ℝ × ℝ) : v (Q (-x)) = (v' ∘ Q) x := by
    change v (-Q x) = v (-Q x)
    rfl
  change (m.withDensityᵥ (fun x => v (Q (-x)))).map Q = volume.withDensityᵥ v'
  rw [funext hV]
  ext S hS
  rw [VectorMeasure.map_apply _ hm.measurable hS,
    withDensityᵥ_apply (hm.integrable_comp_of_integrable hi) (hm.measurable hS),
    withDensityᵥ_apply hi hS, ← hm.map_eq, Measure.restrict_map hm.measurable hS]
  exact (integral_map hm.measurable.aemeasurable hv'.measurable.aestronglyMeasurable).symm

/-- **L4 without evenness.** The interaction product uses the same weighted potential mass as
the scalar convolution, for every continuous potential: the binder `hev` of
`referenceUV_torusPotentialEdgeBudget_eq` is not needed. -/
theorem referenceUV_torusPotentialEdgeBudget_eq_of_continuous
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) =
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation := by
  let Q := referenceUV_toSquareTorus L
  let S := referenceUV_squareCellLift L
  let w := referenceUV_torusScalarEdgeWeight L κ
  have hv₀ : Integrable v volume :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hw : Measurable w := by
    unfold w referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
    fun_prop
  rw [Measure.variation_withDensityᵥ hv₀, lintegral_withDensity_eq_lintegral_mul₀
    hv.measurable.enorm.aemeasurable hw.aemeasurable]
  have hQ : Continuous Q := ((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)
  have h := (referenceUV_squareCellLift_preserving L).lintegral_comp
    (show Measurable (fun x : ℝ × ℝ => referenceUV_torusProductEdgeWeight L κ x*‖v (Q (-x))‖ₑ) by
      have he (x : ℝ × ℝ) : referenceUV_torusProductEdgeWeight L κ x = w (Q x) := by
        simp [w, Q, referenceUV_torusProductEdgeWeight, referenceUV_torusScalarEdgeWeight,
          referenceUV_steinerEdgeWeight, referenceUV_edgeWeight]
      simp only [he]
      exact (hw.comp hQ.measurable).mul ((hv.comp (hQ.comp continuous_neg)).measurable.enorm))
  rw [← h]
  have hwneg (z : ReferenceUVSquareTorus L) : w (-z) = w z := by
    simp [w, referenceUV_torusScalarEdgeWeight]
  have hG : Measurable ((fun y : ReferenceUVSquareTorus L => ‖v y‖ₑ) * w) :=
    hv.measurable.enorm.mul hw
  rw [← (referenceUV_squareTorus_neg_measurePreserving L).lintegral_comp hG]
  apply lintegral_congr
  intro z
  have hz : Q (S z) = z := referenceUV_squareCellLift_quotient L z
  have hz' : Q (-S z) = -z := by
    rw [show Q (-S z) = -Q (S z) from rfl, hz]
  change referenceUV_torusProductEdgeWeight L κ (S z) * ‖v (Q (-S z))‖ₑ = ‖v (-z)‖ₑ * w (-z)
  have hW : referenceUV_torusProductEdgeWeight L κ (S z) = w z := by
    unfold referenceUV_torusProductEdgeWeight referenceUV_steinerEdgeWeight
    change ENNReal.ofReal ((1 + dist (0 : ReferenceUVSquareTorus L) (Q (S z)))^2 *
      Real.exp (2*κ*Real.sqrt (dist (0 : ReferenceUVSquareTorus L) (Q (S z))))) = w z
    rw [hz, dist_zero_left]
    unfold w referenceUV_torusScalarEdgeWeight referenceUV_edgeWeight
    congr 2
  rw [hW, hz', hwneg, mul_comm]

/-- The even statement is the special case. -/
theorem referenceUV_torusPotentialEdgeBudget_eq_of_even
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (_hev : ∀ z, v (-z) = v z) :
    (∫⁻ d, referenceUV_torusProductEdgeWeight L κ d * ‖v (referenceUV_toSquareTorus L (-d))‖ₑ
      ∂(volume.restrict (Metric.closedBall 0 (L/2)))) =
      ∫⁻ z, referenceUV_torusScalarEdgeWeight L κ z ∂(volume.withDensityᵥ v).variation :=
  referenceUV_torusPotentialEdgeBudget_eq_of_continuous L κ v hv

open scoped FirstSourceGaussianBanach in
/-- **L1, oriented.** Interchanging the two density sites of the bare interaction gives the
Fourier interaction of the REFLECTED potential `v ∘ neg`; no evenness. For a modulated
potential this is the oriented deformation with the reflected kernel in the reversed order. -/
theorem referenceUV_bareInteraction_reversedDensityOrder_eq_fourier_reflected
    (L : ℝ) [hL : Fact (0 < L)] (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L,
      v (z.1-z.2) • (referenceUV_densityOnTorus L hL.out M false z.1 *
        referenceUV_densityOnTorus L hL.out M true z.2)) =
      referenceDensityTorusInteraction L hL.out M 1
        (referenceUV_potentialFourier L (v ∘ Neg.neg)) := by
  let G := ReferenceUVSquareTorus L
  let F := fun z : G × G => v (z.1-z.2) •
    (referenceUV_densityOnTorus L hL.out M false z.1 * referenceUV_densityOnTorus L hL.out M true z.2)
  change (∫ z, F z ∂(volume : Measure G).prod volume) = _
  rw [← integral_prod_swap F]
  convert referenceUV_bareInteraction_integral_eq_fourier L M (v ∘ Neg.neg)
    (hv.comp continuous_neg) using 1
  apply integral_congr_ae
  filter_upwards [] with z
  change v (z.2-z.1) • (referenceUV_densityOnTorus L hL.out M false z.2 *
    referenceUV_densityOnTorus L hL.out M true z.1) = _
  rw [((referenceUV_densityOnTorus_even L hL.out M false z.2).commute _).eq]
  simp only [Function.comp_apply, neg_sub]

end TiltedIsing.Impl.RG
