-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryReferenceShift
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryConditionalMeans
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryConditionalMeanMixing
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryWindowCovariance

/-! # Conditional means for spatially shifted SOS window events -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local notation "Edge" => HexVertex × HexVertex
local notation "Data" => PhysicalPalmDiagonalData SosPlanarHistoryObservation

local instance sosShiftedMeanTriangleEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) :=
  Classical.decEq _

/-- Shift the record at the translated query back to the queried window. -/
def sosHistoryWindowSpatialShift (u : HexCoord) (x : Data) : Data :=
  (x.1 ∘ translatedEdge u,
    Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift (u.1,u.2,0))) x.2)

theorem sosHistoryWindowSpatialShift_continuous (u : HexCoord) :
    Continuous (sosHistoryWindowSpatialShift u) := by
  let f : SosPlanarHistoryObservation → SosPlanarHistoryObservation :=
    Option.map (fun F => F.image (SosPlanarHistoryCode.spatialShift (u.1,u.2,0)))
  have hf : Continuous f := continuous_of_discreteTopology
  exact (continuous_pi fun _ => (continuous_apply _).comp continuous_fst).prodMk
    (hf.comp continuous_snd)

private theorem chartConditionalEvent_query
    {n a b : ℕ+} {β r : ℝ} {p : DiagonalPoint}
    (hβ : 0 < β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalHistoryChartSystem n a b β r p) (A : Finset HexVertex)
    (E : Set Data) (hE : MeasurableSet E) (M : RootingVolumeTorusTiling n a b) :
    let s := hmsosPhysicalReferenceEdgeField M
    let π := sosCompleteHistoryPMF B (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) hβ'
    sosHistoryConditionalEvent (sosHistoryChartRecordLaw hβ B C)
        (sosHistoryRecordQuery A ⁻¹' E) s =
      (π.map (fun h => (C M).completeObservation (sosPhysicalImageReference_monotone M) B A h)).toMeasure.real
        {d | (s,d) ∈ E} := by
  intro s π
  let e := sosPhysicalDiagonalHistoryEquiv n a b
  let dec (p : SosPhysicalDiagonalHistory n a b) (W : Finset HexVertex) :=
    (C p.1).completeObservation (sosPhysicalImageReference_monotone p.1) B W p.2
  change sosHistoryConditionalEvent
    ((sosPhysicalDiagonalMeasure β (dec ∘ e.symm)).map sosHistoryJointRecordEquiv)
    (sosHistoryRecordQuery A ⁻¹' E) s = _
  rw [sosHistoryConditionalEvent_eq_completeFiber hβ B hβ' dec _
    ((sosHistoryRecordQuery_continuous A).measurable hE) M]
  let U : Set SosPlanarHistoryObservation := {d | (s,d) ∈ E}
  let f (x : Finset HexVertex → SosPlanarHistoryObservation) := x A
  change (π.map (fun h => dec ⟨M,h⟩)).toMeasure.real (f ⁻¹' U) =
    (π.map (f ∘ fun h => dec ⟨M,h⟩)).toMeasure.real U
  rw [← PMF.map_comp, Measure.real, Measure.real,
    PMF.toMeasure_map_apply _ _ _ (measurable_pi_apply _) MeasurableSet.of_discrete]

private theorem chartConditionalMean_shift
    {n a b : ℕ+} {β r : ℝ} {p : DiagonalPoint}
    (hβ : 0 < β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (B : SosEnlargedCoefficientScales n a b β) (u : HexCoord)
    (C : SosPhysicalHistoryChartSystem n a b β r p)
    (D : SosPhysicalHistoryChartSystem n a b β r (p + realHex (-u)))
    (W : Finset HexVertex) (E : Set Data) (hE : MeasurableSet E)
    (M N : RootingVolumeTorusTiling n a b)
    (hN : hmsosPhysicalReferenceEdgeField N = hmsosPhysicalReferenceEdgeField M ∘ translatedEdge u) :
    let π (T : RootingVolumeTorusTiling n a b) := sosCompleteHistoryPMF B
      (sosPhysicalImageReference T) (sosPhysicalImageReference_monotone T) hβ'
    ((π M).map (fun h => (C M).completeObservation (sosPhysicalImageReference_monotone M) B
      (W.image (translateHex u)) h)).toMeasure.real
        {d | sosHistoryWindowSpatialShift u (hmsosPhysicalReferenceEdgeField M,d) ∈ E} =
    ((π N).map (fun h => (D N).completeObservation (sosPhysicalImageReference_monotone N) B W h)).toMeasure.real
        {d | (hmsosPhysicalReferenceEdgeField N,d) ∈ E} := by
  intro π
  let S := sosHistoryRecordQuery W ⁻¹' E
  have hS : MeasurableSet S := (sosHistoryRecordQuery_continuous W).measurable hE
  have hT : MeasurableSet (sosHistoryWindowSpatialShift u ⁻¹' E) :=
    (sosHistoryWindowSpatialShift_continuous u).measurable hE
  have h := sosHistoryChartRecordLaw_conditionalEvent_shift hβ B u C D S hS
    (hmsosPhysicalReferenceEdgeField M)
  have he : sosHistoryJointSpatialShift u ⁻¹' S =
      sosHistoryRecordQuery (W.image (translateHex u)) ⁻¹' (sosHistoryWindowSpatialShift u ⁻¹' E) := rfl
  rw [he, ← hN, chartConditionalEvent_query hβ hβ' B C _ _ hT M,
    chartConditionalEvent_query hβ hβ' B D W E hE N] at h
  exact h

/-- The actual conditional probability of a translated window can be
localized in the fixed untranslated window before taking the reference
covariance. The two chart errors are bounded by the same annealed
locality bound at the untranslated window. -/
theorem sosHistoryVolumeShiftedMean_error_le
    {n a b n₀ a₀ b₀ : ℕ+} {β r : ℝ} {o p : DiagonalPoint}
    (hβ : 0 < β) (hβp : sosPlanarKernelThreshold ≤ β) (hβ' : sosKernelTemperatureThreshold ≤ β)
    (B₀ : SosEnlargedCoefficientScales n₀ a₀ b₀ β)
    (hB : Nonempty (SosEnlargedCoefficientScales n a b β))
    (hC : Nonempty (SosPhysicalHistoryChartSystem n a b β
      (sosPhysicalHistoryVolumeRadius n a b β o) o))
    (u : HexCoord)
    (C : SosPhysicalHistoryChartSystem n a b β r p)
    (D : SosPhysicalHistoryChartSystem n a b β r (p + realHex (-u)))
    (W : Finset HexVertex) (J : Finset Edge)
    (E : Set ((J → Bool) × SosPlanarHistoryObservation))
    (hr : r + periodDistance true p o ≤ (sosPhysicalHistoryVolumeRadius n a b β o : ℝ))
    (hW : ∀ x ∈ W, periodDistance true (triangleCenter x) (p + realHex (-u)) ≤ r + 1)
    (hlarge : ∀ x ∈ W.image (translateHex u), periodDistance true (triangleCenter x) o ≤
      (sosPhysicalHistoryVolumeRadius n a b β o : ℝ) + 1) :
    let B := hB.some
    let S : Set Data := (fun x : Data => (J.restrict x.1,x.2)) ⁻¹' E
    let g := sosHistoryCutoffEventMean hβp B₀ (p + realHex (-u)) r W J E
    let mean (M : RootingVolumeTorusTiling n a b) :=
      ((sosCompleteHistoryPMF B (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)
        hβ').map (fun h => sosPhysicalHistoryVolumeObservation β o ⟨M,h⟩
          (W.image (translateHex u)))).toMeasure.real
        {d | sosHistoryWindowSpatialShift u (hmsosPhysicalReferenceEdgeField M,d) ∈ S}
    sosImageExpectation β (fun M => |mean M - g.eval (hmsosPhysicalReferenceEdgeField M ∘ translatedEdge u)|) ≤
      2 * sosImageExpectation β (sosPhysicalImageLocalTV B hβ'
        (W.image (quotientHex (diagonalLattice n a b)))
        (flatTorusProjection n a b (p + realHex (-u))) r) := by
  intro B S g mean
  let Bad : Set Data := Set.univ ×ˢ {SosPlanarHistoryObservation.failed}
  let π (M : RootingVolumeTorusTiling n a b) := sosCompleteHistoryPMF B
    (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M) hβ'
  let pre (M : RootingVolumeTorusTiling n a b) :=
    ((π M).map (fun h => (C M).completeObservation (sosPhysicalImageReference_monotone M) B
      (W.image (translateHex u)) h)).toMeasure
  let post (M : RootingVolumeTorusTiling n a b) :=
    ((π M).map (fun h => (D M).completeObservation (sosPhysicalImageReference_monotone M) B W h)).toMeasure
  let s (M : RootingVolumeTorusTiling n a b) := hmsosPhysicalReferenceEdgeField M
  let U (M : RootingVolumeTorusTiling n a b) := {d | (s M,d) ∈ S}
  let V (M : RootingVolumeTorusTiling n a b) := {d | sosHistoryWindowSpatialShift u (s M,d) ∈ S}
  let fail : Set SosPlanarHistoryObservation := {SosPlanarHistoryObservation.failed}
  have hS : MeasurableSet S :=
    ((Finset.measurable_restrict J).comp measurable_fst |>.prodMk measurable_snd) MeasurableSet.of_discrete
  have hBad : MeasurableSet Bad := MeasurableSet.univ.prod (measurableSet_singleton _)
  have he₁ : sosImageExpectation β (fun M => (pre M).real fail) =
      sosImageExpectation β (fun M => (post M).real fail) := by
    apply sosHistoryImageExpectation_eq_of_translatedReference hβ hβ' B u C D
    intro M N hN
    have he := chartConditionalMean_shift hβ hβ' B u C D W Bad hBad M N hN
    have hpre : {d | sosHistoryWindowSpatialShift u (s M,d) ∈ Bad} = fail := by
      ext d
      simp only [Set.mem_setOf_eq, Bad, fail, Set.mem_prod, Set.mem_univ, true_and,
        sosHistoryWindowSpatialShift, SosPlanarHistoryObservation.failed]
      cases d with
      | none => rfl
      | some d =>
        change (some _ : Option (Finset SosPlanarHistoryCode)) = none ↔ some d = none
        simp
    have hpost : {d | (s N,d) ∈ Bad} = fail := by ext d; simp [Bad, fail]
    change (pre M).real {d | sosHistoryWindowSpatialShift u (s M,d) ∈ Bad} =
      (post N).real {d | (s N,d) ∈ Bad} at he
    simpa only [hpre, hpost] using he
  have he₂ : sosImageExpectation β (fun M => |(pre M).real (V M) - g.eval (s M ∘ translatedEdge u)|) =
      sosImageExpectation β (fun M => |(post M).real (U M) - g.eval (s M)|) := by
    apply sosHistoryImageExpectation_eq_of_translatedReference hβ hβ' B u C D
    intro M N hN
    have he := chartConditionalMean_shift hβ hβ' B u C D W S hS M N hN
    change (pre M).real (V M) = (post N).real (U N) at he
    change s N = s M ∘ translatedEdge u at hN
    rw [← hN, he]
  let k (M : RootingVolumeTorusTiling n a b) :=
    (sosPlanarNormalizedHistoryKernel hβp B (D M).tiles
      ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
        (D M).inReference⟩ W).toMeasure
  have hkg (M : RootingVolumeTorusTiling n a b) : g.eval (s M) = (k M).real (U M) :=
    sosHistoryCutoffEventMean_eval_on_reference hβp B₀ B M (D M) W J E
  have hk (M : RootingVolumeTorusTiling n a b) : (k M).real fail = 0 := by
    unfold Measure.real
    rw [show k M fail = 0 from sosPlanarNormalizedHistoryKernel_none hβp B (D M).tiles
      ⟨planarHistory_reference (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
        (D M).inReference⟩ W, ENNReal.toReal_zero]
  have h₁ := sosPhysicalDiagonalHistoryKernel_annealedMeanError B D hβ hβp hβ' W hW (fun _ => fail)
  have h₂ := sosPhysicalDiagonalHistoryKernel_annealedMeanError B D hβ hβp hβ' W hW U
  change sosImageExpectation β (fun M => |(post M).real fail - (k M).real fail|) ≤ _ at h₁
  change sosImageExpectation β (fun M => |(post M).real (U M) - (k M).real (U M)|) ≤ _ at h₂
  simp only [hk, sub_zero, abs_of_nonneg measureReal_nonneg] at h₁
  have hdiff := sosImageExpectation_mono β hβ fun M =>
    (abs_sub_le (mean M) ((pre M).real (V M)) (g.eval (s M ∘ translatedEdge u))).trans
      (add_le_add (sosPhysicalHistoryVolumeChart_eventError hB hC C hβ'
        (W.image (translateHex u)) hr hlarge M (V M)) le_rfl)
  rw [sosImageExpectation_add, he₁, he₂] at hdiff
  simp_rw [hkg] at hdiff
  rw [two_mul]
  exact hdiff.trans (add_le_add h₁ h₂)

end
end TiltedIsing.Impl.Transfer
end
