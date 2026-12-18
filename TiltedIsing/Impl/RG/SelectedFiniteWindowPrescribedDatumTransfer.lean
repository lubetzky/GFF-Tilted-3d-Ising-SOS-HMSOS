-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryFourier
public import TiltedIsing.Impl.Reference.PlaneTransfer
public import TiltedIsing.Impl.Reference.PlaneRootShift
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedHistoryFourier
import Mathlib.Tactic

/-! # Placement and slot changes at the prescribed ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

theorem planeConnectedWickSum_relabel_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src)
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    planeConnectedWickSumAtRatio D z₀ j (relabelledFamily A κb κw κt) (relabelPick pick κb κw κt)
        (χ ∘ κb) (ψ ∘ κw) dirs P =
      (Equiv.Perm.sign κb : ℂ) * (Equiv.Perm.sign κw : ℂ) *
        planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P := by
  unfold planeConnectedWickSumAtRatio
  conv_rhs => rw [← Equiv.sum_comp (wickRelabel κb κw)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hb : (relabelledFamily A κb κw κt).blackVertex = A.blackVertex ∘ κb :=
    funext (relabelledFamily_blackVertex A κb κw κt)
  have hw : (relabelledFamily A κb κw κt).whiteVertex = A.whiteVertex ∘ κw :=
    funext (relabelledFamily_whiteVertex A κb κw κt)
  rw [hb, hw, diracWickContractionGraph_relabel]
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex
      (wickRelabel κb κw σ)).reachableSetoid = ⊤
  · simp only [hc, ite_true]
    unfold gaussianMomentCoefficient
    have hsign : ((Equiv.Perm.sign (wickRelabel κb κw σ) : ℤˣ) : ℂ) =
        (Equiv.Perm.sign κb : ℂ) * (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign κw : ℂ) := by
      simp [wickRelabel, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
    have hprod : ∏ i, nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j χ ψ (placedBlack pick P)
        (placedWhite pick P) (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)
        (wickRelabel κb κw σ i) i =
        ∏ i, nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j (χ ∘ κb) (ψ ∘ κw)
          (placedBlack (relabelPick pick κb κw κt) P) (placedWhite (relabelPick pick κb κw κt) P)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inl i)).1
            ((relabelPick pick κb κw κt) (Sum.inl i)).2)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).1
            ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).2) (σ i) i := by
      rw [← Equiv.prod_comp κw]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [wickRelabel_apply]
      simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, relabelPick_inl,
        relabelPick_inr_inl, placedBlack, placedWhite, Function.comp_apply]
    rw [hprod, hsign]
    have hsq : ((Equiv.Perm.sign κb : ℤˣ) : ℂ) * ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign κb) with h | h <;> simp [h]
    have hsq' : ((Equiv.Perm.sign κw : ℤˣ) : ℂ) * ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign κw) with h | h <;> simp [h]
    generalize ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = a at hsq ⊢
    generalize ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = b at hsq' ⊢
    generalize ((Equiv.Perm.sign σ : ℤˣ) : ℂ) = c
    generalize (∏ i, nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j (χ ∘ κb) (ψ ∘ κw)
          (placedBlack (relabelPick pick κb κw κt) P) (placedWhite (relabelPick pick κb κw κt) P)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inl i)).1
            ((relabelPick pick κb κw κt) (Sum.inl i)).2)
          (fun i => dirs ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).1
            ((relabelPick pick κb κw κt) (Sum.inr (Sum.inl i))).2) (σ i) i) = x
    linear_combination (-(c * x * b * b)) * hsq + (-(c * x)) * hsq'
  · simp only [hc, ite_false, mul_zero]

/-- Relabelling the slots inside the blocks changes the signed connected Wick sum only by the
retained sign. -/
theorem wickSign_mul_planeConnectedWickSum_relabel_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src)
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    (relabelledFamily A κb κw κt).wickSign * planeConnectedWickSumAtRatio D z₀ j
        (relabelledFamily A κb κw κt) (relabelPick pick κb κw κt) (χ ∘ κb) (ψ ∘ κw) dirs P =
      (Equiv.Perm.sign κt : ℂ) * (A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P) := by
  rw [relabelledFamily_wickSign, planeConnectedWickSum_relabel_atRatio]
  have hsq : ((Equiv.Perm.sign κb : ℤˣ) : ℂ) * ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign κb) with h | h <;> simp [h]
  have hsq' : ((Equiv.Perm.sign κw : ℤˣ) : ℂ) * ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign κw) with h | h <;> simp [h]
  generalize ((Equiv.Perm.sign κb : ℤˣ) : ℂ) = a at hsq ⊢
  generalize ((Equiv.Perm.sign κw : ℤˣ) : ℂ) = b at hsq' ⊢
  generalize ((Equiv.Perm.sign κt : ℤˣ) : ℂ) = c
  generalize planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P = x
  generalize A.wickSign = w
  linear_combination (c * w * x * b * b) * hsq + (c * w * x) * hsq'

/-- The Fourier readout of the summed plane history rows of `(A, pick)` is the routed readout of
any second pair `(A₂, pick₂)` with pointwise equal signed Wick sums (up to the constant `c`) and
equal retained tests.  CONDITIONAL on `hint` for `(A, pick)`. -/
theorem planeHistoryRowSum_fourier_readout_transfer_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (hz : ‖z₀‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0)
    (A₂ : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick₂ : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb₂ : ∀ i, (pick₂ (.inl i)).1 = A₂.blackVertex i)
    (hw₂ : ∀ i, (pick₂ (.inr (.inl i))).1 = A₂.whiteVertex i)
    (χ₂ ψ₂ : Fin q → Bool) (dirs₂ : ∀ i, Fin (f i) → List (Fin 2))
    (κ₂ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ₂ : ∑ k, κ₂ k = 0) (c : ℂ)
    (hW : ∀ P : PlacedBlocks f src,
      A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P =
        c * (A₂.wickSign * planeConnectedWickSumAtRatio D z₀ j A₂ pick₂ χ₂ ψ₂ dirs₂ P))
    (hT : ∀ P : PlacedBlocks f src,
      planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
          (placedRetained pick keepSource P) =
        planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ₂
          (placedRetained pick₂ keepSource P)) :
    (∫ᵛ z, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ z
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          planeHistoryRowSumAtRatio D z₀ j A pick root χ ψ dirs keepSource anchor U factor]) =
      (factor * c) * (A₂.wickSign * ∑ σ, planeRoutedReadoutTermAtRatio D z₀ j A₂ pick₂ root χ₂ ψ₂ dirs₂
        keepSource U κ₂ σ) := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hs := planeHalf_pos D
  rw [planeHistoryRowSum_readout_of_integrable_atRatio D z₀ j hz A pick root χ ψ dirs keepSource anchor U
    factor hint (planeRetainedTest (packet7C3Parameters D) hs κ)
    (measurable_planeRetainedTest _ hs κ) 1 (fun z => (norm_planeRetainedTest _ hs κ z).le)]
  set μ := referenceUV_coefficientProduct U with hμ
  have hin : ∀ y : PlacedBlocks f src, (∫ Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ,
        planeRetainedTest (packet7C3Parameters D) hs κ
          (referenceUV_reanchor anchor
            (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
          (1 * (factor * (A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs
            (nativePositionVertexPlacement root y Z))))
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      (factor * c * A₂.wickSign) * ∑ σ, planeRetainedTest (packet7C3Parameters D) hs κ₂
          (placedRetained pick₂ keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j A₂ pick₂ root χ₂ ψ₂ dirs₂ keepSource κ₂ σ y := by
    intro y
    have hpt : ∀ Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ,
        planeRetainedTest (packet7C3Parameters D) hs κ
          (referenceUV_reanchor anchor
            (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
          (1 * (factor * (A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs
            (nativePositionVertexPlacement root y Z)))) =
        c * (planeRetainedTest (packet7C3Parameters D) hs κ₂
          (referenceUV_reanchor anchor
            (placedRetained pick₂ keepSource (nativePositionVertexPlacement root y Z))) *
          (1 * (factor * (A₂.wickSign * planeConnectedWickSumAtRatio D z₀ j A₂ pick₂ χ₂ ψ₂ dirs₂
            (nativePositionVertexPlacement root y Z))))) := by
      intro Z
      have h1 : planeRetainedTest (packet7C3Parameters D) hs κ
            (referenceUV_reanchor anchor
              (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) =
          planeRetainedTest (packet7C3Parameters D) hs κ₂
            (referenceUV_reanchor anchor
              (placedRetained pick₂ keepSource (nativePositionVertexPlacement root y Z))) := by
        rw [planeRetainedTest_reanchor _ hs κ hκ, planeRetainedTest_reanchor _ hs κ₂ hκ₂, hT]
      rw [h1, hW]
      ring
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
      planeInner_eq_atRatio D z₀ j hz A₂ pick₂ root hb₂ hw₂ χ₂ ψ₂ dirs₂ keepSource anchor factor κ₂ hκ₂ y,
      ← Finset.mul_sum, mul_assoc]
    ring
  have hall := fun σ => planeMatchingCenterTermAtRatio_readout D z₀ j hz A₂ pick₂ root χ₂ ψ₂ dirs₂
    keepSource U κ₂ σ
  rw [VectorMeasure.integral_congr_ae (ae_of_all _ hin)]
  have hmeas : Measurable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ₂ (placedRetained pick₂ keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j A₂ pick₂ root χ₂ ψ₂ dirs₂ keepSource κ₂ σ y) :=
    Finset.measurable_sum _ fun σ _ => (hall σ).1
  have hintg : μ.Integrable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ₂ (placedRetained pick₂ keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j A₂ pick₂ root χ₂ ψ₂ dirs₂ keepSource κ₂ σ y) :=
    VectorMeasure.Integrable.fun_finsetSum _ fun σ _ => (hall σ).2.1
  rw [vectorIntegral_const_mul μ _ _ hmeas hintg,
    VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ)
      (Finset.univ : Finset (Equiv.Perm (Fin q))) (fun σ _ => (hall σ).2.1)]
  rw [Finset.sum_congr rfl fun σ _ => (hall σ).2.2]
  ring

/-- The readout against the Fourier test of the retained legs, for the relabelling of the slots
inside the blocks followed by the exchange of black and white: the routed readout of
`exchangedFamily (relabelledFamily A κb κw κt)`, up to the retained sign. -/
theorem planeHistoryRowSum_fourier_readout_relabelled_exchanged_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (hz : ‖z₀‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0)
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t)) :
    (∫ᵛ z, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ z
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          planeHistoryRowSumAtRatio D z₀ j A pick root χ ψ dirs keepSource anchor U factor]) =
      (factor * (Equiv.Perm.sign κt : ℂ)) *
        ((exchangedFamily (relabelledFamily A κb κw κt)).wickSign *
          ∑ σ, planeRoutedReadoutTermAtRatio D z₀ j (exchangedFamily (relabelledFamily A κb κw κt))
            (exchangedPick (relabelPick pick κb κw κt)) root (ψ ∘ κw) (χ ∘ κb) dirs keepSource U
            (κ ∘ Sum.map κt id) σ) := by
  have hs := planeHalf_pos D
  have hb' : ∀ i, (relabelPick pick κb κw κt (.inl i)).1 = (relabelledFamily A κb κw κt).blackVertex i := by
    intro i; rw [relabelledFamily_blackVertex, relabelPick_inl, hb]
  have hw' : ∀ i, (relabelPick pick κb κw κt (.inr (.inl i))).1 =
      (relabelledFamily A κb κw κt).whiteVertex i := by
    intro i; rw [relabelledFamily_whiteVertex, relabelPick_inr_inl, hw]
  obtain ⟨hb'', hw''⟩ := exchanged_compat (relabelledFamily A κb κw κt)
    (relabelPick pick κb κw κt) hb' hw'
  have hκ₂ : ∑ k, (κ ∘ Sum.map κt id) k = 0 := by
    rw [← hκ]
    exact Equiv.sum_comp (Equiv.sumCongr κt (Equiv.refl (Fin m))) κ
  refine planeHistoryRowSum_fourier_readout_transfer_atRatio D z₀ j hz A pick root χ ψ dirs keepSource anchor
    U factor hint κ hκ (exchangedFamily (relabelledFamily A κb κw κt))
    (exchangedPick (relabelPick pick κb κw κt)) hb'' hw'' (ψ ∘ κw) (χ ∘ κb) dirs
    (κ ∘ Sum.map κt id) hκ₂ (Equiv.Perm.sign κt : ℂ) ?_ ?_
  · intro P
    have h1 := wickSign_mul_planeConnectedWickSumAtRatio_exchange D z₀ j hz
      (relabelledFamily A κb κw κt) (relabelPick pick κb κw κt) (χ ∘ κb) (ψ ∘ κw) dirs P
    have h2 := wickSign_mul_planeConnectedWickSum_relabel_atRatio D z₀ j A pick χ ψ dirs P κb κw κt
    rw [h1, h2]
    have hsq : ((Equiv.Perm.sign κt : ℤˣ) : ℂ) * ((Equiv.Perm.sign κt : ℤˣ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign κt) with h | h <;> simp [h]
    generalize ((Equiv.Perm.sign κt : ℤˣ) : ℂ) = c at hsq ⊢
    generalize A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P = x
    linear_combination (-x) * hsq
  · intro P
    rw [placedRetained_exchangedPick, placedRetained_relabelPick,
      planeRetainedTest_relabel _ hs κt κ]

/-- The plane history row does not depend on the root of the placement. -/
theorem planeHistoryRow_root_independent_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root root' : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H root χ ψ dirs
        keepSource anchor U factor =
      nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H root' χ ψ dirs
        keepSource anchor U factor := by
  rw [nativePositionPlacedHistoryRow_plane_atRatio, nativePositionPlacedHistoryRow_plane_atRatio]
  have h1 : (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2))) =
      fun p => 1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root' p.1 p.2)) := by
    funext p
    obtain ⟨c, hc⟩ := nativePositionHistoryPlacement_root_shift A pick hb hw H root root' p.1 p.2
    rw [hc, planeHistoryDensityAtRatio_translate]
  have h2 : (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) =
      fun p => referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root' p.1 p.2)) := by
    funext p
    obtain ⟨c, hc⟩ := nativePositionHistoryPlacement_root_shift A pick hb hw H root root' p.1 p.2
    rw [hc, referenceUV_reanchor_placedRetained_translate]
  rw [h1, h2]

/-- The summed plane history rows do not depend on the root of the placement. -/
theorem planeHistoryRowSum_root_independent_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i) (root root' : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    planeHistoryRowSumAtRatio D z₀ j A pick root χ ψ dirs keepSource anchor U factor =
      planeHistoryRowSumAtRatio D z₀ j A pick root' χ ψ dirs keepSource anchor U factor := by
  unfold planeHistoryRowSumAtRatio
  exact Finset.sum_congr rfl fun H _ =>
    planeHistoryRow_root_independent_atRatio D z₀ j A pick hb hw H root root' χ ψ dirs keepSource anchor U
      factor

/-- The finite-mass input `hint` of the plane readouts does not depend on the root of the
placement: the placed densities at two roots agree pointwise. -/
theorem planeHistoryDensity_placement_root_independent_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root root' : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)) (factor : ℂ) :
    (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2))) =
      fun p => 1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root' p.1 p.2)) := by
  funext p
  obtain ⟨c, hc⟩ := nativePositionHistoryPlacement_root_shift A pick hb hw H root root' p.1 p.2
  rw [hc, planeHistoryDensityAtRatio_translate]

end TiltedIsing.Impl.Reference.Packet7R1
