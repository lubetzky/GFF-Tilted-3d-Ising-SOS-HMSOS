-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLocalConvergence
public import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
public import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # The torus selected coefficients as pushforwards of lifted densities

The torus selected coefficient at side `L` with the
periodized Gaussian potential is the pushforward, under the PLANAR pinned measure,
of the lifted torus density `referencePlanar_liftedTorusDensity` (potential times
logarithm on central-square configurations, `0` elsewhere). The planar coefficient
is the pushforward of the planar density under the same measure and the same map.
So torus and planar selected coefficients differ in total variation by at most the
`L¹` distance of the two densities (`referencePlanar_variation_map_sub_le`).

* `referencePlanar_torusPinned_eq_restrict`: the torus pinned Haar measure is the planar
 pinned measure restricted to central-square configurations.
* `referencePlanar_torusPinned_integrable`: continuous functions are integrable for the
 torus pinned measure.
* `referencePlanar_anchoredLog_eq_lifted`: the identification of the selected torus
 pushforward.
* `referencePlanar_selectedLog_sub_variation_le`: the total-variation comparison of one
 selection.
-/

public section

open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Classical Grassmann

/-- The torus band is continuous (the finite torus shell is a finite Fourier sum). -/
theorem referencePlanar_torusSpatialBand_continuous
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) :
    Continuous (referenceUV_spatialBand L hL M h n ω) := by
  unfold referenceUV_spatialBand
  apply continuous_finsetSum
  intro j _
  unfold referenceDensityFiniteTorusShellKernel
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  apply Continuous.mul _ continuous_const
  apply Complex.continuous_exp.comp
  unfold referenceDensityTorusRawFourierPhase
  fun_prop

/-- The factors of the torus pinned Haar measure. -/
@[expose] noncomputable def referencePlanar_torusPinnedFactor {r q : ℕ} (L : ℝ)
    (anchor : Fin (2*r+q)) (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
  if i = anchor then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (L/2))

instance referencePlanar_torusPinnedFactor_finite {r q : ℕ} (L : ℝ) (anchor : Fin (2*r+q))
    (i : Fin (2*r+q)) : IsFiniteMeasure (referencePlanar_torusPinnedFactor L anchor i) := by
  unfold referencePlanar_torusPinnedFactor
  split_ifs
  · infer_instance
  · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top

/-- The torus pinned Haar measure is the planar pinned measure restricted to the
central-square configurations. -/
theorem referencePlanar_torusPinned_eq_restrict {r q : ℕ} (L : ℝ) (anchor : Fin (2*r+q)) :
    Measure.pi (referencePlanar_torusPinnedFactor L anchor) =
      (referencePlanar_barePinnedMeasure anchor).restrict
        (referencePlanar_centralConfigs L anchor) := by
  let μ : Fin (2*r+q) → Measure (ℝ × ℝ) := fun i =>
    if i = anchor then Measure.dirac (0 : ℝ × ℝ) else volume
  have : ∀ i, SigmaFinite (μ i) := fun i => by
    dsimp only [μ]; split_ifs <;> infer_instance
  change _ = (Measure.pi μ).restrict _
  unfold referencePlanar_centralConfigs
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  unfold referencePlanar_torusPinnedFactor
  dsimp only [μ]
  split_ifs <;> simp

/-- Continuous functions are integrable for the torus pinned Haar measure: it is a
finite measure carried by a compact set of configurations. -/
theorem referencePlanar_torusPinned_integrable {r q : ℕ} (L : ℝ) (anchor : Fin (2*r+q))
    (g : ReferenceUVBarePositions r q → ℂ) (hg : Continuous g) :
    Integrable g (Measure.pi (referencePlanar_torusPinnedFactor L anchor)) := by
  let K : Set (ReferenceUVBarePositions r q) :=
    Set.univ.pi (fun _ => Metric.closedBall 0 (|L|/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  have hk : ∀ᵐ x ∂Measure.pi (referencePlanar_torusPinnedFactor L anchor), x ∈ K := by
    have hi (i : Fin (2*r+q)) : ∀ᵐ u ∂referencePlanar_torusPinnedFactor L anchor i,
        u ∈ Metric.closedBall (0 : ℝ × ℝ) (|L|/2) := by
      unfold referencePlanar_torusPinnedFactor
      split_ifs
      · rw [ae_dirac_eq]
        exact Metric.mem_closedBall_self (by positivity)
      · refine (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun u hu => ?_
        exact Metric.closedBall_subset_closedBall
          (div_le_div_of_nonneg_right (le_abs_self L) (by norm_num)) hu
    filter_upwards [eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
      with x hx
    exact fun i _ => hx i
  rw [← Measure.restrict_eq_self_of_ae_mem hk]
  exact hg.continuousOn.integrableOn_compact hK

/-- `withDensityᵥ` of a restricted measure is `withDensityᵥ` of the indicator. -/
theorem referencePlanar_withDensityᵥ_restrict {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {s : Set X} (hs : MeasurableSet s) (F : X → ℂ) :
    (μ.restrict s).withDensityᵥ F = μ.withDensityᵥ (s.indicator F) := by
  by_cases hF : Integrable F (μ.restrict s)
  · have hF' : Integrable (s.indicator F) μ := (integrable_indicator_iff hs).mpr hF
    ext E hE
    rw [withDensityᵥ_apply hF hE, withDensityᵥ_apply hF' hE, setIntegral_indicator hs,
      Measure.restrict_restrict hE]
  · have hF' : ¬ Integrable (s.indicator F) μ := fun h => hF ((integrable_indicator_iff hs).mp h)
    rw [Measure.withDensityᵥ, dite_eq_right hF, Measure.withDensityᵥ, dite_eq_right hF']

/-- The periodized Gaussian potential product is continuous in the configuration. -/
theorem referencePlanar_torusPotentialProduct_continuous {r q : ℕ} (L : ℝ) (hL₁ : 1 ≤ L) :
    Continuous (referencePlanar_barePotential (r := r) (q := q)
      (fun y => referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L y))) := by
  let P : ReferenceUVBarePositions r q → ℂ := referencePlanar_barePotential
    (fun y => referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L y))
  have hθ : Continuous (referenceUV_theta L) :=
    referenceUV_thetaSum_continuous (Real.continuous_exp.comp (continuous_pow 2).neg)
      (fun x => (referenceUV_gaussJet_le x).1) hL₁
  have hP : Continuous P := by
    apply continuous_finsetProd
    intro i _
    have hfun : (fun x : ReferenceUVBarePositions r q => referenceUV_gaussianTorusPotential L
        (referenceUV_toSquareTorus L
          (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))) =
        fun x => ((Real.pi⁻¹ * referenceUV_theta L
          (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)).1 * referenceUV_theta L
          (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)).2 : ℝ) : ℂ) := by
      funext x
      exact referenceUV_gaussianTorusPotential_toSquareTorus L _
    change Continuous (fun x : ReferenceUVBarePositions r q => referenceUV_gaussianTorusPotential L
        (referenceUV_toSquareTorus L (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1))))
    rw [hfun]
    refine Complex.continuous_ofReal.comp ?_
    have hd : Continuous fun x : ReferenceUVBarePositions r q =>
        x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1) :=
      (continuous_apply _).sub (continuous_apply _)
    exact (continuous_const.mul (hθ.comp (continuous_fst.comp hd))).mul
      (hθ.comp (continuous_snd.comp hd))
  exact hP

/-- The Gaussian logarithm of the torus band is continuous in the configuration. -/
theorem referencePlanar_torusBandLog_continuous {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Continuous ((referencePlanar_bareSelection χ s j).bandLogDensity
      (referenceUV_spatialBand L hL M h n)) := by
  let D : ReferenceUVBarePositions r q → ℂ :=
    (referencePlanar_bareSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n)
  have hD : Continuous D := by
    have hfun : D = fun x => gaussianMarkedTreeCoefficient
        (referencePlanar_bareSelection χ s j).occurrences id id
        ((referencePlanar_bareSelection χ s j).retainedProbes x)
        (referenceUV_bandOccurrenceCovariance (referenceUV_spatialBand L hL M h n)
          (referencePlanar_bareSelection χ s j).blackChirality
          (referencePlanar_bareSelection χ s j).whiteChirality
          ((referencePlanar_bareSelection χ s j).blackPosition x)
          ((referencePlanar_bareSelection χ s j).whitePosition x))
        (referencePlanar_bareSelection χ s j).monomial := by
      funext x
      exact ReferenceUVSelectedCoefficient.bandLogDensity_eq_markedTree _ _ x
    rw [hfun]
    have hC : Continuous fun x : ReferenceUVBarePositions r q => (fun i k =>
        referenceUV_bandOccurrenceCovariance (referenceUV_spatialBand L hL M h n)
          (referencePlanar_bareSelection χ s j).blackChirality
          (referencePlanar_bareSelection χ s j).whiteChirality
          ((referencePlanar_bareSelection χ s j).blackPosition x)
          ((referencePlanar_bareSelection χ s j).whitePosition x) i k :
        Fin (referencePlanar_bareSelection χ s j).contractedPairs →
          Fin (referencePlanar_bareSelection χ s j).contractedPairs → ℂ) := by
      refine continuous_pi fun i => continuous_pi fun k => ?_
      simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply]
      split_ifs
      · refine ((referencePlanar_torusSpatialBand_continuous L hL M h n _).comp ?_).neg
        exact (continuous_apply i).comp (continuous_pi fun _ => continuous_apply _) |>.sub
          ((continuous_apply k).comp (continuous_pi fun _ => continuous_apply _))
      · exact continuous_const
    exact (referenceUV_gaussianMarkedTreeCoefficient_continuous _ _ _).comp hC
  exact hD

/-- The lifted torus density is integrable for the planar pinned measure. -/
theorem referencePlanar_liftedTorusDensity_integrable {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    Integrable (referencePlanar_liftedTorusDensity L hL M h n χ s j)
      (referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)) := by
  have hQ : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L
      (referenceUV_bareOutputSite s j)) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  unfold referencePlanar_liftedTorusDensity
  refine (integrable_indicator_iff hQ).mpr ?_
  change Integrable _ ((referencePlanar_barePinnedMeasure _).restrict _)
  rw [← referencePlanar_torusPinned_eq_restrict]
  exact referencePlanar_torusPinned_integrable L _ _
    ((referencePlanar_torusPotentialProduct_continuous L hL₁).mul
      (referencePlanar_torusBandLog_continuous L hL M h n χ s j))

/-- **The selected torus pushforward is the pushforward of the lifted density.** At
side `L`, with the periodized Gaussian potential, the anchored logarithmic coefficient
of a retained selection equals the pushforward, under the planar pinned measure and
the planar output map, of `referencePlanar_liftedTorusDensity`. -/
theorem referencePlanar_anchoredLog_eq_lifted {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (M : ℕ) (h : ℤ) (n : ℕ) (χ : Fin q → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r q f}) (j : Fin f ⊕ Fin q) :
    (referenceUV_bareSelectedCoefficient L (referenceUV_gaussianTorusPotential L) χ s j).anchoredLog
        L hL M h n j =
      ((referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)).withDensityᵥ
          (referencePlanar_liftedTorusDensity L hL M h n χ s j)).map
        (referenceUV_reanchor j ∘ fun x i => x (referenceUV_bareOutputSite s i)) := by
  set a := referenceUV_bareSelectedCoefficient L (referenceUV_gaussianTorusPotential L) χ s j
  set anchor := referenceUV_bareOutputSite s j
  set m := Measure.pi (referencePlanar_torusPinnedFactor L anchor) with hm
  let P : ReferenceUVBarePositions r q → ℂ := referencePlanar_barePotential
    (fun y => referenceUV_gaussianTorusPotential L (referenceUV_toSquareTorus L y))
  let D : ReferenceUVBarePositions r q → ℂ :=
    (referencePlanar_bareSelection χ s j).bandLogDensity (referenceUV_spatialBand L hL M h n)
  have hP : Continuous P := referencePlanar_torusPotentialProduct_continuous L hL₁
  have hD : Continuous D := referencePlanar_torusBandLog_continuous L hL M h n χ s j
  have hPi := referencePlanar_torusPinned_integrable L anchor P hP
  have hPD := referencePlanar_torusPinned_integrable L anchor _ (hP.mul hD)
  have hmeas : a.measure = m.withDensityᵥ P := rfl
  have hlog : a.logDensity L hL M h n = D := by
    funext x
    rw [ReferenceUVSelectedCoefficient.logDensity_eq_band]
    exact referencePlanar_bareSelection_bandLogDensity L _ χ s j _ x
  have hi : (m.withDensityᵥ P).Integrable D := by
    change Integrable D (m.withDensityᵥ P).variation
    rw [Measure.variation_withDensityᵥ hPi]
    have hfin : IsFiniteMeasure (m.withDensity fun x => ‖P x‖ₑ) :=
      ⟨by simpa [MeasureTheory.withDensity_apply] using
        (show (∫⁻ x, ‖P x‖ₑ ∂m) < ⊤ from hPi.2)⟩
    let K : Set (ReferenceUVBarePositions r q) :=
      Set.univ.pi (fun _ => Metric.closedBall 0 (|L|/2))
    have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
    have hk : ∀ᵐ x ∂m, x ∈ K := by
      have hi (i : Fin (2*r+q)) : ∀ᵐ u ∂referencePlanar_torusPinnedFactor L anchor i,
          u ∈ Metric.closedBall (0 : ℝ × ℝ) (|L|/2) := by
        unfold referencePlanar_torusPinnedFactor
        split_ifs
        · rw [ae_dirac_eq]
          exact Metric.mem_closedBall_self (by positivity)
        · refine (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun u hu => ?_
          exact Metric.closedBall_subset_closedBall
            (div_le_div_of_nonneg_right (le_abs_self L) (by norm_num)) hu
      filter_upwards [eventually_all.mpr (fun i => Measure.tendsto_eval_ae_ae.eventually (hi i))]
        with x hx
      exact fun i _ => hx i
    have hk' : ∀ᵐ x ∂(m.withDensity fun x => ‖P x‖ₑ), x ∈ K :=
      (withDensity_absolutelyContinuous _ _).ae_le hk
    rw [← Measure.restrict_eq_self_of_ae_mem hk']
    exact hD.continuousOn.integrableOn_compact hK
  have hQ : MeasurableSet (referencePlanar_centralConfigs (r := r) (q := q) L anchor) := by
    unfold referencePlanar_centralConfigs
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs
    · exact MeasurableSet.univ
    · exact Metric.isClosed_closedBall.measurableSet
  unfold ReferenceUVSelectedCoefficient.anchoredLog
  rw [hmeas, hlog, referenceUV_withDensityᵥ_mul m P D hPi hD.measurable hi hPD, hm,
    referencePlanar_torusPinned_eq_restrict,
    referencePlanar_withDensityᵥ_restrict _ hQ]
  rfl

end TiltedIsing.Impl.RG
