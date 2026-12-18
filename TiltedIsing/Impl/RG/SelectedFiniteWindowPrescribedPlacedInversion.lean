-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPlaneInversion
public import TiltedIsing.Impl.Reference.PlaneCoefficientProductDilation
import TiltedIsing.Impl.Reference.PlanePlacedComplexScale
import TiltedIsing.Impl.Reference.PlaneVectorFubini
import all TiltedIsing.Impl.Reference.PlanePlacedPushforwardDilation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryFourier

/-! # Spatial inversion of pinned signed plane rows -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Inverting the positions and tree displacements of a pinned history
preserves the translation measure and transfers the eigenvalues of
the incoming measure and the signed density to the outgoing measure. -/
theorem pinnedHistoryPushforward_map_inversion
    {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {n : ℕ}
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (e : X ≃ᵐ X) (rev : Z → Z) (hrev : Measurable rev)
    (D : X × (Fin n → ℝ × ℝ) → ℂ) (keep : X × (Fin n → ℝ × ℝ) → Z)
    (hD : Measurable D) (hKeep : Measurable keep)
    (hInt : Integrable D (μ.variation.prod volume))
    (a b : ℂ)
    (hμ : μ.map e = a • μ)
    (hDrev : ∀ x y, D (e x, -y) = b * D (x, y))
    (hKrev : ∀ x y, keep (e x, -y) = rev (keep (x, y))) :
    b • (pinnedHistoryPushforward μ volume D keep).map rev =
      a • pinnedHistoryPushforward μ volume D keep := by
  let ν := μ.map e
  let : IsFiniteMeasure ν.variation := by
    dsimp only [ν]
    rw [e.measurableEmbedding.variation_map]
    infer_instance
  have hν : ν = a • μ := hμ
  have hInt' : Integrable D (ν.variation.prod volume) := by
    rw [hν, VectorMeasure.variation_smul, Measure.prod_smul_left]
    exact hInt.smul_measure_nnreal
  have hSigned : pinnedHistoryPushforward ν volume D keep =
      a • pinnedHistoryPushforward μ volume D keep := by
    rw [hν]
    exact pinnedHistoryPushforward_complex_smul μ volume D hD hInt keep hKeep a
  rw [← hSigned]
  ext s hs
  rw [smul_apply, VectorMeasure.map_apply _ hrev hs,
    pinnedHistoryPushforward_apply_indicator μ volume D hD hInt keep hKeep (hrev hs),
    pinnedHistoryPushforward_apply_indicator ν volume D hD hInt' keep hKeep hs]
  let indicator := (rev ⁻¹' s).indicator (fun _ : Z => (1 : ℂ))
  have hIndicator : Measurable (fun p => indicator (keep p)) :=
    (measurable_const.indicator (hrev hs)).comp hKeep
  have hNorm : ∀ p, ‖indicator (keep p)‖ ≤ 1 := by
    intro p
    by_cases hp : keep p ∈ rev ⁻¹' s <;> simp [indicator, hp]
  have hTest : Integrable (fun p => indicator (keep p) * D p) (μ.variation.prod volume) :=
    hInt.bdd_mul hIndicator.aestronglyMeasurable (ae_of_all _ hNorm)
  let T (x : X) := ∫ y : Fin n → ℝ × ℝ, indicator (keep (x, y)) * D (x, y)
  have hT : Measurable T := ((hIndicator.mul hD).stronglyMeasurable.integral_prod_right').measurable
  have hTInt : μ.Integrable T := hTest.integral_prod_left
  change b * (∫ᵛ x, T x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) = _
  rw [← vectorIntegral_const_mul μ b T hT hTInt]
  change _ = ∫ᵛ x, _ ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map e]
  rw [VectorMeasure.integral_map_equiv]
  apply VectorMeasure.integral_congr_ae
  filter_upwards with x
  let F (y : Fin n → ℝ × ℝ) := s.indicator (fun _ => (1 : ℂ)) (keep (e x, y)) * D (e x, y)
  change b * (∫ y, _ ) = ∫ y, F y
  rw [← integral_const_mul]
  calc
    _ = ∫ y : Fin n → ℝ × ℝ, F (-y) := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [F]
      rw [hDrev, hKrev]
      by_cases h : keep (x,y) ∈ rev ⁻¹' s
      · have h' : rev (keep (x,y)) ∈ s := h
        simp only [indicator, Set.indicator_of_mem h, Set.indicator_of_mem h', one_mul]
      · have h' : rev (keep (x,y)) ∉ s := h
        simp only [indicator, Set.indicator_of_notMem h, Set.indicator_of_notMem h', zero_mul, mul_zero]
    _ = ∫ y, F y :=
      (Measure.measurePreserving_neg volume).integral_comp' (f := MeasurableEquiv.neg _) F

/-- A signed plane row carries the product of the incoming position
phases and the contracted occurrence phases. The hypothesis prices
the density on the actual product of incoming variations and the
plane tree displacements. -/
theorem nativePositionPlacedHistoryRow_map_inversion_atRatio
    {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ) (c : Fin (r + 1) → ℂ)
    (hc : ∀ i, (U i).map Neg.neg = c i • U i)
    (hInt : Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAtRatio D z j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2))
        ((referenceUV_coefficientProduct U).variation.prod volume)) :
    let a (i : Fin q) := (-1 : ℂ) ^ ((dirs (pick (.inl i)).1 (pick (.inl i)).2).length + 1)
    let b (k : Fin q) := (-1 : ℂ) ^ (dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2).length
    let μ := nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z) A pick H
      root χ ψ dirs keepSource anchor U factor
    ((∏ i, a i) * ∏ k, b k) • μ.map Neg.neg = (∏ i, c i) • μ := by
  intro a b μ
  rw [show μ = _ from nativePositionPlacedHistoryRow_plane_atRatio D z j A pick H root χ ψ dirs
      keepSource anchor U factor]
  simp only [one_mul]
  let e := MeasurableEquiv.neg (PlacedBlocks f src)
  let K := referenceUV_coefficientProduct U
  let : IsFiniteMeasure K.variation := referenceUV_coefficientProduct_finite U
  have hK : K.map e = (∏ i, c i) • K := by
    have hProd := referenceUV_coefficientProduct_scaled_maps U
      (fun _ => Neg.neg) (fun _ => measurable_neg) (fun _ => (1 : ℂ))
    simp only [one_smul, Finset.prod_const_one] at hProd
    change referenceUV_coefficientProduct (fun i => (U i).map Neg.neg) = K.map e at hProd
    rw [← hProd]
    simp_rw [hc]
    have hScale := referenceUV_coefficientProduct_scaled_maps U
      (fun _ => id) (fun _ => measurable_id) c
    change _ = (∏ i, c i) • K.map id at hScale
    simpa only [VectorMeasure.map_id] using hScale
  obtain ⟨hMeas, hKeep⟩ := planeHistoryAtRatio_measurable D z j hz A pick χ ψ dirs H root keepSource
  apply pinnedHistoryPushforward_map_inversion K e Neg.neg measurable_neg
    _ _ (measurable_const.mul hMeas) ((referenceUV_reanchor_measurable anchor).comp hKeep)
    (hInt.const_mul factor) _ _ hK
  · intro x y
    have he : nativePositionHistoryPlacement A pick H root (e x) (-y) =
        fun i l => -nativePositionHistoryPlacement A pick H root x y i l := by
      change nativePositionHistoryPlacement A pick H root (fun i l => -x i l) (fun k => -y k) = _
      simpa only [neg_one_smul, Pi.neg_apply] using
        nativePositionHistoryPlacement_smul A pick H root x y (-1)
    change factor * planeHistoryDensityAtRatio D z j A pick χ ψ dirs H.1.val H.2.val
        (nativePositionHistoryPlacement A pick H root (e x) (-y)) = _
    rw [he, planeHistoryDensityAtRatio_inversion D z j hz]
    dsimp only [a, b, Pi.mul_apply]
    ac_rfl
  · intro x y
    have he : nativePositionHistoryPlacement A pick H root (e x) (-y) =
        fun i l => -nativePositionHistoryPlacement A pick H root x y i l := by
      change nativePositionHistoryPlacement A pick H root (fun i l => -x i l) (fun k => -y k) = _
      simpa only [neg_one_smul, Pi.neg_apply] using
        nativePositionHistoryPlacement_smul A pick H root x y (-1)
    change referenceUV_reanchor anchor
        (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root (e x) (-y))) =
      -(referenceUV_reanchor anchor
        (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root x y)))
    rw [he]
    have hr : ∀ P : PlacedBlocks f src,
        placedRetained pick keepSource (fun i l => -P i l) =
          -placedRetained pick keepSource P := by
      intro P
      funext l
      cases l <;> rfl
    rw [hr]
    funext l
    simp only [referenceUV_reanchor, Pi.neg_apply]
    abel

end TiltedIsing.Impl.Reference.Packet7R1
