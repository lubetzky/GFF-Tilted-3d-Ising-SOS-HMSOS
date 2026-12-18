-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearPinning
public import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusSelectedTests
import Mathlib.Tactic

/-! # Pinned tests of the mixed logarithmic measures -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem bilinearPotential_continuous {r q : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    Continuous (referenceUV_barePotentialDensity (r := r) (q := q) L v) := by
  unfold referenceUV_barePotentialDensity
  apply continuous_finsetProd
  intro i _
  apply hv.comp
  exact (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
      ((continuous_apply _).sub (continuous_apply _))

private theorem continuous_integrable_pinned {m : ℕ} (L : ℝ) (hL : 0 < L) (a : Fin m)
    (F : (Fin m → ℝ × ℝ) → ℂ) (hF : Continuous F) :
    Integrable F (referenceUV_bareHaarOnLift L a) := by
  let K := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let μ (i : Fin m) := if i = a then Measure.dirac (0 : ℝ × ℝ) else volume.restrict K
  have hK : (0 : ℝ × ℝ) ∈ K := Metric.mem_closedBall_self (by positivity)
  have hfinite (i : Fin m) : IsFiniteMeasure (μ i) := by
    unfold μ
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hmem (i : Fin m) : ∀ᵐ x ∂μ i, x ∈ K := by
    unfold μ
    split_ifs
    · simpa using hK
    · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
  have hs : ∀ᵐ x ∂Measure.pi μ, x ∈ Set.univ.pi (fun _ : Fin m => K) := by
    have h (i : Fin m) : ∀ᵐ x ∂Measure.pi μ, x i ∈ K :=
      (Measure.tendsto_eval_ae_ae (μ := μ) (i := i)).eventually (hmem i)
    filter_upwards [Filter.eventually_all.mpr h] with x hx
    exact fun i _ => hx i
  change Integrable F (Measure.pi μ)
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_closedBall _ _)

/-- The full-cell integral of a tested mixed selection equals the
pairing with its pinned coefficient multiplied by the torus area.
The test is invariant under common translation and has the retained
fermions' antiperiodic character under independent lift changes. -/
theorem referenceUV_bilinearSelectedLog_fullCell_eq_area_mul_pair
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ReferenceUVBilinearChiralities q)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (T : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hT : Continuous T)
    (B : ℝ) (hB : ∀ y, ‖T y‖ ≤ B)
    (hInv : ∀ z t a, T (fun i => z i + t + referenceUV_imageDisplacement L (a i)) =
      referenceUV_liftSign a * T z) :
    let A := referenceUV_bilinearSelectedCoefficient L v χ s j
    let full := Measure.pi fun _ : Fin (2*r+q) => volume.restrict (Metric.closedBall 0 (L/2))
    (∫ x, referenceUV_barePotentialDensity L v x * (A.logDensity L hL M h n x * T (A.positions x))
      ∂full) =
      (L : ℂ)^2 * ∫ᵛ y, T y ∂[ContinuousLinearMap.mul ℝ ℂ; A.anchoredLog L hL M h n j] := by
  classical
  intro A full
  let u := referenceUV_bareOutputSites s
  let m := referenceUV_bareHaarOnLift L (u j)
  let P := referenceUV_barePotentialDensity (r := r) (q := q) L v
  let D := A.logDensity L hL M h n
  let keep (x : ReferenceUVBarePositions r q) := x ∘ u
  have hk : Continuous keep := continuous_pi fun i => continuous_apply (u i)
  have hsub (y : (Fin f ⊕ Fin q) → ℝ × ℝ) : T (referenceUV_reanchor j y) = T y := by
    have hz : referenceUV_imageDisplacement L 0 = 0 := by
      simp [referenceUV_imageDisplacement]
    have hs : referenceUV_liftSign (fun _ : Fin f ⊕ Fin q => 0) = 1 := by
      simp [referenceUV_liftSign, referenceDensityTorusImageSign]
    change T (fun i => y i - y j) = T y
    simpa only [sub_eq_add_neg, hz, add_zero, hs, one_mul]
      using hInv y (-y j) (fun _ => 0)
  have hP : Continuous P := bilinearPotential_continuous L v hv
  have hD : Continuous D := by
    rw [show D = _ from funext (A.logDensity_eq_markedSum L hL M h n)]
    refine continuous_finsetSum _ fun S hS => continuous_finsetSum _ fun H _ => ?_
    exact referenceUV_bilinearSelectedCoefficient_markedContinuous L hL v χ s j M h n S hS H
  have hPi : Integrable P m := continuous_integrable_pinned L hL (u j) P hP
  have hDi : Integrable (fun x => D x * P x) m :=
    continuous_integrable_pinned L hL (u j) _ (hD.mul hP)
  have hDvec : (m.withDensityᵥ P).Integrable D := by
    change Integrable D (m.withDensityᵥ P).variation
    rw [Measure.variation_withDensityᵥ hPi]
    rw [integrable_withDensity_iff_integrable_smul₀' (hP.measurable.enorm.aemeasurable)
      (Filter.Eventually.of_forall fun _ => enorm_lt_top)]
    simp only [toReal_enorm]
    have hc : Continuous (fun x => ‖P x‖ • D x) := hP.norm.smul hD
    apply (integrable_norm_iff hc.aestronglyMeasurable).mp
    exact hDi.norm.congr (Filter.Eventually.of_forall fun x => by
      simp [norm_mul, norm_smul, mul_comm])
  have hf : A.anchoredLog L hL M h n j =
      (m.withDensityᵥ (fun x => D x * P x)).map (referenceUV_reanchor j ∘ keep) := by
    change ((m.withDensityᵥ P).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map _ = _
    rw [referenceUV_withDensityᵥ_mul m P D hPi hD.measurable hDvec (by simpa only [mul_comm] using hDi)]
    simp only [mul_comm (P _) (D _)]
    rfl
  rw [hf, referenceUV_pair_projectedDensity m _ hDi _
    ((referenceUV_reanchor_measurable j).comp hk.measurable) T hT.measurable B hB]
  simp only [Function.comp_apply, hsub]
  have hfull : Integrable (fun x => T (keep x) * (P x * D x)) full := by
    unfold full
    rw [← Measure.restrict_pi_pi]
    exact ((hT.comp hk).mul (hP.mul hD)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_closedBall _ _)
  calc
    _ = ∫ x, T (keep x) * (P x * D x) ∂full := by
      apply integral_congr_ae
      filter_upwards with x
      change P x * (D x * T (keep x)) = _
      ring
    _ = (L : ℂ)^2 * ∫ x, T (keep x) * (P x * D x) ∂m := by
      apply referenceUV_integral_fullLift_eq_area_mul_pinned_of_invariant L (u j) _ hfull
      intro p
      have hD' : D (referenceUV_restoreLift L p) =
          referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * D p.2 := by
        unfold D
        rw [A.logDensity_eq_markedSum, A.logDensity_eq_markedSum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun H _ => ?_
        exact referenceUV_bilinearMarkedDensity_restoreLift L hL v χ s j M h n S H p
      have hT' : T (keep (referenceUV_restoreLift L p)) =
          referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) * T (keep p.2) := by
        rw [show keep (referenceUV_restoreLift L p) =
          fun i => keep p.2 i + referenceUV_squareCellLift L p.1 +
            referenceUV_imageDisplacement L (referenceUV_restoreLiftImages L p (u i)) from
          funext fun i => referenceUV_restoreLift_apply_eq_add_image L p (u i)]
        exact hInv _ _ _
      simp only [hD', hT', show P (referenceUV_restoreLift L p) = P p.2 from
        referenceUV_barePotentialDensity_restoreLift L v p]
      calc
        _ = referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u) ^ 2 *
          (T (keep p.2) * (P p.2 * D p.2)) := by ring
        _ = _ := by
          rw [show (referenceUV_liftSign (referenceUV_restoreLiftImages L p ∘ u)) ^ 2 = 1 by
            simp only [referenceUV_liftSign, ← Finset.prod_pow, referenceUV_imageSign_sq, Finset.prod_const_one], one_mul]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      ring

end TiltedIsing.Impl.RG
