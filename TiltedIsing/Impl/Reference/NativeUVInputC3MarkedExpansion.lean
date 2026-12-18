-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BareRestoration
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Signed expansion of the actual Appendix C.3 position coefficients -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem bareHaarOnLift_integrable_of_continuous {r q : ℕ} (L : ℝ) (hL : 0 < L)
    (anchor : Fin (2*r+q)) (F : ReferenceUVBarePositions r q → ℂ) (hF : Continuous F) :
    Integrable F (referenceUV_bareHaarOnLift L anchor) := by
  let K : Set (ReferenceUVBarePositions r q) :=
    Set.univ.pi (fun _ => Metric.closedBall 0 (L/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let m (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = anchor then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have hm (i) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hk : ∀ᵐ x ∂Measure.pi m, x ∈ K := by
    have hi (i : Fin (2*r+q)) :
        ∀ᵐ u ∂m i, u ∈ Metric.closedBall (0 : ℝ × ℝ) (L/2) := by
      dsimp [m]
      split_ifs
      · rw [ae_dirac_eq]
        change (0 : ℝ × ℝ) ∈ Metric.closedBall 0 (L/2)
        exact Metric.mem_closedBall_self (by positivity)
      · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    filter_upwards [Filter.eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
      with x hx
    exact fun i _ => hx i
  change Integrable F (Measure.pi m)
  rw [← Measure.restrict_eq_self_of_ae_mem hk]
  exact hF.continuousOn.integrableOn_compact hK

private theorem barePotential_continuous {r q : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) :
    Continuous (referenceUV_barePotentialDensity (r := r) (q := q) L v) := by
  unfold referenceUV_barePotentialDensity
  apply continuous_finsetProd
  intro i _
  apply hv.comp
  apply (((AddCircle.continuous_mk' L).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd)).comp
  exact (continuous_apply _).sub (continuous_apply _)

private theorem barePinnedMeasure_integrable
    {r q : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (anchor : Fin (2*r+q)) (D : ReferenceUVBarePositions r q → ℂ) (hD : Continuous D) :
    (referenceUV_barePinnedMeasure L v anchor).Integrable D := by
  let K : Set (ReferenceUVBarePositions r q) :=
    Set.univ.pi (fun _ => Metric.closedBall 0 (L/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let m (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = anchor then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
  have hm (i) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hk : ∀ᵐ x ∂Measure.pi m, x ∈ K := by
    have hi (i : Fin (2*r+q)) :
        ∀ᵐ u ∂m i, u ∈ Metric.closedBall (0 : ℝ × ℝ) (L/2) := by
      dsimp [m]
      split_ifs
      · rw [ae_dirac_eq]
        change (0 : ℝ × ℝ) ∈ Metric.closedBall 0 (L/2)
        exact Metric.mem_closedBall_self (by positivity)
      · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    filter_upwards [Filter.eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
      with x hx
    exact fun i _ => hx i
  let P := fun x : ReferenceUVBarePositions r q => ∏ i : Fin r,
    v (referenceUV_toSquareTorus L (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))
  have hP : Continuous P := barePotential_continuous L v hv
  have hPi : Integrable P (Measure.pi m) :=
    bareHaarOnLift_integrable_of_continuous L hL anchor P hP
  change Integrable D ((Measure.pi m).withDensityᵥ P).variation
  rw [Measure.variation_withDensityᵥ hPi]
  have : IsFiniteMeasure ((Measure.pi m).withDensity fun x => ‖P x‖ₑ) :=
    ⟨by simpa [MeasureTheory.withDensity_apply] using (show (∫⁻ x, ‖P x‖ₑ ∂Measure.pi m) < ⊤ from hPi.2)⟩
  have hk' : ∀ᵐ x ∂((Measure.pi m).withDensity fun x => ‖P x‖ₑ), x ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le hk
  rw [← Measure.restrict_eq_self_of_ae_mem hk']
  exact hD.continuousOn.integrableOn_compact hK

/-- The actual marked density is integrable against its potential-weighted
bare Haar measure. -/
theorem nativeUVC3SelectedMarkedDensity_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    (referenceUV_bareSelectedCoefficient L v χ s j).measure.Integrable
      (nativeUVC3BareMarkedDensity L hL v χ s j h M S H) :=
  barePinnedMeasure_integrable L hL v hv (referenceUV_bareOutputSites s j) _
    (nativeUVC3BareMarkedDensity_continuous L hL v χ s j h M S hS H)

/-- The actual pinned marked pushforward uses the product of its
potential and Gaussian BBF densities. Its retained anchor is already
zero on the pinned Haar measure. -/
theorem nativeUVC3SelectedMarkedPushforward_eq_densityPushforward
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v) (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    let A := referenceUV_bareSelectedCoefficient L v χ s j
    let u := referenceUV_bareOutputSites s
    let P := referenceUV_barePotentialDensity L v
    let D := nativeUVC3BareMarkedDensity L hL v χ s j h M S H
    ((A.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
        (referenceUV_reanchor j ∘ A.positions)) =
      ((referenceUV_bareHaarOnLift L (u j)).withDensityᵥ (fun x => P x * D x)).map
        (fun x => x ∘ u) := by
  intro a₀ u P D
  let m := referenceUV_bareHaarOnLift L (u j)
  let F := fun x => P x * D x
  let p := fun x : ReferenceUVBarePositions r q => x ∘ u
  have hP := barePotential_continuous (r := r) (q := q) L v hv
  have hD := nativeUVC3BareMarkedDensity_continuous L hL v χ s j h M S hS H
  have hI := nativeUVC3SelectedMarkedDensity_integrable L hL v hv χ s j h M S hS H
  have hF : Integrable F m := bareHaarOnLift_integrable_of_continuous L hL (u j) F (hP.mul hD)
  have hPD : a₀.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ) = m.withDensityᵥ F :=
    referenceUV_withDensityᵥ_mul m P D
      (bareHaarOnLift_integrable_of_continuous L hL (u j) P hP) hD.measurable hI hF
  have hpin : ∀ᵐ x ∂m, x (u j) = 0 := by
    let m₀ (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
      if i = u j then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))
    have hm (i : Fin (2*r+q)) : IsFiniteMeasure (m₀ i) := by
      unfold m₀
      split_ifs
      · infer_instance
      · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    change ∀ᵐ x ∂Measure.pi m₀, x (u j) = 0
    have hi : ∀ᵐ x ∂m₀ (u j), x = 0 := by simp [m₀, ae_dirac_eq]
    exact Measure.tendsto_eval_ae_ae.eventually hi
  have hp : Measurable p := Measurable.of_eval fun i => measurable_pi_apply (u i)
  have hQ : (m.withDensityᵥ F).map p = (m.withDensityᵥ F).map (referenceUV_reanchor j ∘ p) := by
    ext T hT
    have hcomp := (referenceUV_reanchor_measurable j).comp hp
    rw [VectorMeasure.map_apply _ hp hT, VectorMeasure.map_apply _ hcomp hT,
      withDensityᵥ_apply hF (hp hT), withDensityᵥ_apply hF (hcomp hT)]
    congr 1
    apply Measure.restrict_congr_set
    filter_upwards [hpin] with x hx
    have he : referenceUV_reanchor j (p x) = p x := by
      funext i
      change x (u i) - x (u j) = x (u i)
      rw [hx, sub_zero]
    simp [Set.mem_preimage, Function.comp_apply, he]
  change (a₀.measure.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ p) =
    (m.withDensityᵥ F).map p
  rw [hPD, hQ]

/-- The product density is integrable on the pinned Haar chart. -/
theorem nativeUVC3BareMarkedDensity_pinned_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (h : ℤ) (M : ℕ)
    (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory (referenceUV_bareSelectedCoefficient L v χ s j).contractedPairs
      S.toList.length) :
    Integrable (fun x => referenceUV_barePotentialDensity L v x *
      nativeUVC3BareMarkedDensity L hL v χ s j h M S H x)
      (referenceUV_bareHaarOnLift L (referenceUV_bareOutputSites s j)) :=
  bareHaarOnLift_integrable_of_continuous L hL _ _
    ((barePotential_continuous L v hv).mul
      (nativeUVC3BareMarkedDensity_continuous L hL v χ s j h M S hS H))

/-- The direct position coefficient equals the signed sum of BBF marked
pushforwards on the bare pin, with the original factorials and labels. -/
theorem nativeUVC3OrderedCoefficient_eq_markedTrees
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (h : ℤ) (M : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) :
    nativeUVC3OrderedCoefficient (r := r) L hL v h M χ α j =
      (((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹) •
        ∑ s ∈ Finset.univ.filter
          (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
            referenceUV_bareRetainedWord χ s = α),
          let A := referenceUV_bareSelectedCoefficient L v χ s j
          ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
            A.occurrences.blackVertex A.occurrences.whiteVertex,
            (A.measure.withDensity (nativeUVC3BareMarkedDensity L hL v χ s j h M S H)
              (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ A.positions) := by
  classical
  unfold nativeUVC3OrderedCoefficient
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  let A := referenceUV_bareSelectedCoefficient L v χ s j
  let C := fun x => nativeUVC3OccurrenceCovariance L hL h M A.blackChirality A.whiteChirality
    (A.blackPosition x) (A.whitePosition x)
  have hp : Measurable (referenceUV_reanchor j ∘ A.positions) :=
    (referenceUV_reanchor_measurable j).comp
      (Measurable.of_eval fun i => measurable_pi_apply (referenceUV_bareOutputSites s i))
  have hi (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory A.contractedPairs S.toList.length) :
      A.measure.Integrable (nativeUVC3BareMarkedDensity L hL v χ s j h M S H) :=
    barePinnedMeasure_integrable L hL v hv (referenceUV_bareOutputSites s j) _
      (nativeUVC3BareMarkedDensity_continuous L hL v χ s j h M S hS H)
  have htree := referenceUV_gaussianLog_pushforward_eq_markedTrees A.occurrences id id
    A.retainedProbes C A.monomial A.evenWords A.measure
    (referenceUV_reanchor j ∘ A.positions) hp (fun S hS H _ => hi S hS H)
  simp_rw [referenceUV_gaussianPartitionSeries_log_coeff] at htree
  exact htree

end TiltedIsing.Impl.Reference
