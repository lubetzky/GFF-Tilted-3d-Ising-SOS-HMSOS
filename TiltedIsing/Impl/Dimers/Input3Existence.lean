-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.Input3Step5

import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic

/-!
# Route B, (i) and (ii): existence of a torus limit and translation invariance

The free square-torus laws `freeSquareTorusMeasure n w` are probability measures on the compact
space of plane matchings.  A subsequence converges weakly (`exists_subseq_tendsto_freeSquareTorusProb`).
Cylinders are clopen, so every cylinder probability of the limit is the limit of the torus
probabilities along the subsequence; since the full sequence converges
(`exists_tendsto_freeSquareTorusMeasure_cylinder`), the limit is a local limit in the frozen sense
(`isFreeTorusLocalLimit_of_tendsto`).  Translation invariance follows because the torus law is
invariant under translation by every class of the torus lattice
(`freeSquareTorusMeasure_translate_preimage`) and translated cylinders are clopen
(`isTranslationInvariant_of_tendsto`).  The compactness template is
`Transfer/HmsosCanonicalLawCofinal.lean` (`exists_planeLift_subsequence`, there private).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open scoped BigOperators Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG

/-- The free square-torus law as a probability measure on plane matchings. -/
noncomputable def freeSquareTorusProb (n : ℕ) (w : LiquidHoneycombWeights) :
    ProbabilityMeasure PlaneHoneycombMatching :=
  ⟨freeSquareTorusMeasure n w, by
    rw [freeSquareTorusMeasure_eq_planeLift]; infer_instance⟩

theorem coe_freeSquareTorusProb (n : ℕ) (w : LiquidHoneycombWeights) :
    (freeSquareTorusProb n w : Measure PlaneHoneycombMatching) = freeSquareTorusMeasure n w :=
  rfl

/-- A finite orientation cylinder is clopen. -/
theorem input3Cylinder_isClopen (S : Finset HexVertex) (η : S → Fin 3) :
    IsClopen {M : PlaneHoneycombMatching | ∀ v : S, M.val v.val = η v} := by
  have he : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.val = η v} =
      (fun M : PlaneHoneycombMatching => S.restrict M.val) ⁻¹' {η} := by
    ext M
    simp [Finset.restrict, funext_iff]
  rw [he]
  exact (isClopen_discrete _).preimage (continuous_pi fun v =>
    (continuous_apply v.val).comp continuous_subtype_val)

/-- Translation of plane matchings is continuous. -/
theorem continuous_translatePlaneMatching (t : HexCoord) :
    Continuous (translatePlaneMatching t) :=
  continuous_induced_rng.2 (continuous_pi fun v =>
    (continuous_apply (translateHex (-t) v)).comp continuous_subtype_val)

theorem translatePlaneMatching_measurable (t : HexCoord) :
    Measurable (translatePlaneMatching t) :=
  (continuous_translatePlaneMatching t).measurable

section Compact

/-- The space of plane matchings is metrizable (closed embedding into a countable product). -/
theorem input3PlaneMetrizable : TopologicalSpace.MetrizableSpace PlaneHoneycombMatching :=
  Transfer.hmsosRawMatchingObservation_isClosedEmbedding.isEmbedding.metrizableSpace

/-- The space of plane matchings is compact (closed embedding into a compact product). -/
theorem input3PlaneCompact : CompactSpace PlaneHoneycombMatching := by
  have hraw := Transfer.hmsosRawMatchingObservation_isClosedEmbedding
  exact ⟨hraw.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hraw.isClosed_range.isCompact)⟩

/-- Every sequence of probability measures on plane matchings has a weakly convergent
subsequence. -/
theorem exists_subseq_tendsto_probabilityMeasure
    (P : ℕ → ProbabilityMeasure PlaneHoneycombMatching) :
    ∃ (ν : ProbabilityMeasure PlaneHoneycombMatching) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (P ∘ φ) atTop (𝓝 ν) := by
  have := input3PlaneMetrizable
  have := input3PlaneCompact
  obtain ⟨ν, -, φ, hφ, hlim⟩ :=
    (isCompact_univ (X := ProbabilityMeasure PlaneHoneycombMatching)).tendsto_subseq
      (x := P) (fun _ => Set.mem_univ _)
  exact ⟨ν, φ, hφ, hlim⟩

/-- Real masses of clopen events pass through weak limits. -/
theorem tendsto_real_of_isClopen_of_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure PlaneHoneycombMatching}
    {ν : ProbabilityMeasure PlaneHoneycombMatching} {E : Set PlaneHoneycombMatching}
    (hlim : Tendsto P l (𝓝 ν)) (hE : IsClopen E) :
    Tendsto (fun k => ((P k : ProbabilityMeasure PlaneHoneycombMatching) :
      Measure PlaneHoneycombMatching).real E) l
      (𝓝 ((ν : Measure PlaneHoneycombMatching).real E)) := by
  have := input3PlaneMetrizable
  have hcl := ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto hlim hE
  simpa only [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toReal, Function.comp_def] using (NNReal.continuous_coe.tendsto _).comp hcl

end Compact

/-- A weak subsequential limit of the free torus laws is a full-sequence local limit. -/
theorem isFreeTorusLocalLimit_of_tendsto (w : LiquidHoneycombWeights) {μ : ProbabilityMeasure
    PlaneHoneycombMatching} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hlim : Tendsto (fun k => freeSquareTorusProb (φ k) w) atTop (𝓝 μ)) :
    IsFreeTorusLocalLimit w (μ : Measure PlaneHoneycombMatching) := by
  intro S η
  obtain ⟨c, hc⟩ := exists_tendsto_freeSquareTorusMeasure_cylinder w S η
  have h1 := hc.comp hφ.tendsto_atTop
  have h2 := tendsto_real_of_isClopen_of_tendsto hlim (input3Cylinder_isClopen S η)
  have h3 : c = (μ : Measure PlaneHoneycombMatching).real {M | ∀ v : S, M.val v.1 = η v} :=
    tendsto_nhds_unique h1 h2
  rw [h3] at hc
  exact hc

/-! ### Translation invariance -/

theorem squareTorusPlaneLift_val (n : ℕ) (M : SquareTorusOrientationMatching n) (v : HexVertex) :
    (squareTorusPlaneLift n M).val v = M.val (quotientHex (squareHoneycombPeriod n) v) := by
  change M.toTorus.orientation (quotientHex (squareHoneycombPeriod n) v) = _
  exact squareTorusOrientationMatching_toTorus_orientation n M _

/-- Translating the plane lift of a torus matching translates the torus matching. -/
theorem translatePlaneMatching_squareTorusPlaneLift (n : ℕ) (t : HexCoord)
    (M : SquareTorusOrientationMatching n) :
    translatePlaneMatching t (squareTorusPlaneLift n M) =
      squareTorusPlaneLift n (squareTorusTranslateMatching n (QuotientAddGroup.mk t) M) := by
  apply Subtype.ext
  funext v
  rw [squareTorusPlaneLift_val]
  change (squareTorusPlaneLift n M).val (translateHex (-t) v) = _
  rw [squareTorusPlaneLift_val]
  change M.val (quotientHex (squareHoneycombPeriod n) (translateHex (-t) v)) =
    M.val (QuotientAddGroup.mk v.1 - QuotientAddGroup.mk t, v.2)
  congr 1

/-- The free torus law is invariant under translation of plane matchings. -/
theorem freeSquareTorusMeasure_translate_preimage (n : ℕ) (w : LiquidHoneycombWeights)
    (t : HexCoord) {E : Set PlaneHoneycombMatching} (hE : MeasurableSet E) :
    freeSquareTorusMeasure n w (translatePlaneMatching t ⁻¹' E) =
      freeSquareTorusMeasure n w E := by
  classical
  have hι : Measurable (squareTorusPlaneLift n) := measurable_of_finite _
  have hτ : Measurable (squareTorusTranslateEquiv n (QuotientAddGroup.mk t)) :=
    measurable_of_finite _
  rw [freeSquareTorusMeasure_eq_planeLift,
    PMF.toMeasure_map_apply _ _ _ hι ((translatePlaneMatching_measurable t) hE),
    PMF.toMeasure_map_apply _ _ _ hι hE]
  have hP : ∀ M, (freeSquareTorusPMF n w) (squareTorusTranslateEquiv n (QuotientAddGroup.mk t) M)
      = (freeSquareTorusPMF n w) M := fun M =>
    (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
      (freeSquareTorusPMF_toReal_translate n w _ M)
  have hpre : squareTorusPlaneLift n ⁻¹' (translatePlaneMatching t ⁻¹' E) =
      (squareTorusTranslateEquiv n (QuotientAddGroup.mk t)) ⁻¹' (squareTorusPlaneLift n ⁻¹' E) := by
    ext M
    simp only [Set.mem_preimage]
    rw [show squareTorusTranslateEquiv n (QuotientAddGroup.mk t) M =
      squareTorusTranslateMatching n (QuotientAddGroup.mk t) M from rfl,
      ← translatePlaneMatching_squareTorusPlaneLift]
  rw [hpre, PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  rw [← Equiv.sum_comp (squareTorusTranslateEquiv n (QuotientAddGroup.mk t))
    (fun x => (squareTorusPlaneLift n ⁻¹' E).indicator (freeSquareTorusPMF n w) x)]
  refine Finset.sum_congr rfl fun M _ => ?_
  simp only [Set.indicator_apply, Set.mem_preimage, hP]

/-- A weak subsequential limit of the free torus laws is translation invariant. -/
theorem isTranslationInvariant_of_tendsto (w : LiquidHoneycombWeights) {μ : ProbabilityMeasure
    PlaneHoneycombMatching} {φ : ℕ → ℕ}
    (hlim : Tendsto (fun k => freeSquareTorusProb (φ k) w) atTop (𝓝 μ)) :
    IsTranslationInvariant (μ : Measure PlaneHoneycombMatching) := by
  intro t S η
  have hC := input3Cylinder_isClopen S η
  have hT : IsClopen {M : PlaneHoneycombMatching |
      ∀ v : S, (translatePlaneMatching t M).val v.1 = η v} :=
    hC.preimage (continuous_translatePlaneMatching t)
  have h1 := tendsto_real_of_isClopen_of_tendsto hlim hT
  have h2 := tendsto_real_of_isClopen_of_tendsto hlim hC
  have h3 : ∀ k, ((freeSquareTorusProb (φ k) w : ProbabilityMeasure PlaneHoneycombMatching) :
      Measure PlaneHoneycombMatching).real {M : PlaneHoneycombMatching |
        ∀ v : S, (translatePlaneMatching t M).val v.1 = η v} =
      ((freeSquareTorusProb (φ k) w : ProbabilityMeasure PlaneHoneycombMatching) :
      Measure PlaneHoneycombMatching).real {M : PlaneHoneycombMatching |
        ∀ v : S, M.val v.1 = η v} := by
    intro k
    rw [measureReal_def, measureReal_def, coe_freeSquareTorusProb]
    exact congrArg ENNReal.toReal
      (freeSquareTorusMeasure_translate_preimage (φ k) w t hC.2.measurableSet)
  have h4 := tendsto_nhds_unique (by simpa only [h3] using h1) h2
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h4

/-- **Routes (i) and (ii).** For every liquid weight there is a weakly convergent subsequence of
the free torus laws whose limit is a full-sequence local limit and translation invariant. -/
theorem exists_freeSquareTorusProb_subseq (w : LiquidHoneycombWeights) :
    ∃ (μ : ProbabilityMeasure PlaneHoneycombMatching) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => freeSquareTorusProb (φ k) w) atTop (𝓝 μ) ∧
      IsFreeTorusLocalLimit w (μ : Measure PlaneHoneycombMatching) ∧
      IsTranslationInvariant (μ : Measure PlaneHoneycombMatching) := by
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_subseq_tendsto_probabilityMeasure
    (fun n => freeSquareTorusProb n w)
  exact ⟨μ, φ, hφ, hlim, isFreeTorusLocalLimit_of_tendsto w hφ hlim,
    isTranslationInvariant_of_tendsto w hlim⟩

end TiltedIsing.Impl.Dimers

end

