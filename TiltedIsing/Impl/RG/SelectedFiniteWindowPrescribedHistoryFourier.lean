-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCenterReadout
public import TiltedIsing.Impl.Reference.PlanePrescribedTrack
import TiltedIsing.Impl.Reference.PlanePrescribedLineMass
import TiltedIsing.Impl.Reference.PlaneFourierReadout
import Mathlib.Tactic

/-! # Signed Fourier reads of the actual placed histories at the prescribed ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The signed BBF density of one history at a placed configuration, with the plane covariance. -/
@[expose] noncomputable def planeHistoryDensityAtRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) : ℂ :=
  nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j χ ψ (placedBlack pick P) (placedWhite pick P)
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)) S H

/-- Translating all blocks does not change the density. -/
private theorem planeHistoryDensityAtRatio_translate
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) (c : ℝ × ℝ) :
    planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs S H (fun i l => P i l + c) =
      planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs S H P := by
  have hdiff (i k : Fin q) :
      placedWhite pick (fun i l => P i l + c) k - placedBlack pick (fun i l => P i l + c) i =
        placedWhite pick P k - placedBlack pick P i := by
    simp only [placedBlack, placedWhite, add_sub_add_right_eq_sub]
  have hC : nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j χ ψ
      (placedBlack pick (fun i l => P i l + c)) (placedWhite pick (fun i l => P i l + c))
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2) =
      nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j χ ψ (placedBlack pick P) (placedWhite pick P)
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2) := by
    ext i k
    simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, hdiff]
  unfold planeHistoryDensityAtRatio
  rw [hC]

/-- Measurability of the placed density and of the placed retained positions. -/
private theorem planeHistoryAtRatio_measurable
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (hz : ‖z₀‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (keepSource : Fin m → Σ i, Fin (src i)) :
    Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
        (nativePositionHistoryPlacement A pick H root p.1 p.2)) ∧
    Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2)) := by
  have hPl := nativePositionHistoryPlacement_measurable A pick H root (src := src)
  have hPos (l : Σ i, Fin (f i)) :
      Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        nativePositionHistoryPlacement A pick H root p.1 p.2 l.1 (.inl l.2)) :=
    (measurable_pi_apply (.inl l.2 : Fin (f l.1) ⊕ Fin (src l.1))).comp
      ((measurable_pi_apply l.1).comp hPl)
  refine ⟨?_, ?_⟩
  · have hu : Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        placedBlack pick (nativePositionHistoryPlacement A pick H root p.1 p.2)) :=
      Measurable.of_eval fun h => hPos (pick (.inl h))
    have hv : Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        placedWhite pick (nativePositionHistoryPlacement A pick H root p.1 p.2)) :=
      Measurable.of_eval fun h => hPos (pick (.inr (.inl h)))
    have hCov := (measurable_nativeSquarePlanarPlacementCovarianceAtRatio D j (hz.trans_lt (by norm_num)) χ ψ
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)).comp (hu.prodMk hv)
    exact (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable.comp hCov
  · apply Measurable.of_eval
    intro l
    cases l with
    | inl l => exact hPos (pick (.inr (.inr l)))
    | inr l =>
        exact (measurable_pi_apply (.inr (keepSource l).2 : Fin (f (keepSource l).1) ⊕ Fin (src (keepSource l).1))).comp
          ((measurable_pi_apply (keepSource l).1).comp hPl)

/-- The plane history row is the pinned pushforward of its placed density. -/
private theorem nativePositionPlacedHistoryRow_plane_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H root χ ψ dirs
        keepSource anchor U factor =
      pinnedHistoryPushforward (referenceUV_coefficientProduct U)
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))
        (fun p => 1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        (fun p => referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
  rfl

/-- Readout of one plane history row by a bounded measurable test: an iterated integral over the
incoming coordinates and the translations of the non-root vertices.  The integrability of the
placed density against the incoming variation and the line displacements is the finite-mass input
of the plane budget; no estimate is used here. -/
private theorem planeHistoryRow_readout_of_integrable_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (hz : ‖z₀‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
        (nativePositionHistoryPlacement A pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct U).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ) (hT : Measurable T) (K : ℝ) (hK : ∀ z, ‖T z‖ ≤ K) :
    (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H root χ ψ dirs
        keepSource anchor U factor]) =
      ∫ᵛ y, (∫ Z, T (referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
        (1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionVertexPlacement root y Z)))
          ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  have : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  obtain ⟨hDens, hRet⟩ := planeHistoryAtRatio_measurable D z₀ j hz A pick χ ψ dirs H root keepSource
  have hKeep : Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      referenceUV_reanchor anchor
        (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
    (referenceUV_reanchor_measurable anchor).comp hRet
  rw [nativePositionPlacedHistoryRow_plane_atRatio]
  have hspec := (pinnedHistoryPushforward_spec (referenceUV_coefficientProduct U)
    (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))
    (fun p => 1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
      (nativePositionHistoryPlacement A pick H root p.1 p.2)))
    (measurable_const.mul (measurable_const.mul hDens)) hint _ hKeep).2.2 T hT K hK
  rw [hspec]
  congr 1
  funext y
  have hF := integral_nativePositionHistoryPlacement A pick H root y
    (fun P => T (referenceUV_reanchor anchor (placedRetained pick keepSource P)) *
      (1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val P)))
    (fun c P => by
      simp only [referenceUV_reanchor_placedRetained_translate, planeHistoryDensityAtRatio_translate])
  exact hF
/-- The plane history rows of a fixed occurrence family, summed over all compatible
spanning-tree histories. -/
@[expose] noncomputable def planeHistoryRowSumAtRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    VectorMeasure ((Fin t ⊕ Fin m) → ℝ × ℝ) ℂ :=
  ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
    nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H root χ ψ dirs
      keepSource anchor U factor

/-- Pointwise, the history densities add up to the Wick sign times the connected Wick sum. -/
private theorem planeHistoryDensityAtRatio_sum
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) :
    ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val P =
      A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P :=
  nativePositionHistoryDensity_sum_eq A _

/-- The tested placed history integrand. -/
private noncomputable def planeHistoryTestedAtRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (anchor : Fin t ⊕ Fin m) (factor : ℂ)
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) : ℂ :=
  T (referenceUV_reanchor anchor (placedRetained pick keepSource P)) *
    (1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs S H P))

private theorem planeHistoryTestedAtRatio_translate
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (anchor : Fin t ⊕ Fin m) (factor : ℂ)
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) (c : ℝ × ℝ) :
    planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T S H
        (fun i l => P i l + c) =
      planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T S H P := by
  unfold planeHistoryTestedAtRatio
  rw [referenceUV_reanchor_placedRetained_translate, planeHistoryDensityAtRatio_translate]

/-- A plane history row with an integrable placed density has finite variation. -/
private theorem planeHistoryRow_variation_finite_atRatio
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (hz : ‖z₀‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (hint : Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) :
    IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H
      root χ ψ dirs keepSource anchor U factor).variation := by
  have : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  obtain ⟨hDens, hRet⟩ := planeHistoryAtRatio_measurable D z₀ j hz A pick χ ψ dirs H root keepSource
  rw [nativePositionPlacedHistoryRow_plane_atRatio]
  exact (pinnedHistoryPushforward_spec (referenceUV_coefficientProduct U)
    (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))
    (fun p => 1 * (factor * planeHistoryDensityAtRatio D z₀ j A pick χ ψ dirs H.1.val H.2.val
      (nativePositionHistoryPlacement A pick H root p.1 p.2)))
    (measurable_const.mul (measurable_const.mul hDens)) hint _
    ((referenceUV_reanchor_measurable anchor).comp hRet)).1

/-- Readout of the summed plane history rows by a bounded measurable test: the iterated integral,
over the incoming coordinates and the vertex translations, of the connected Wick graph sum of the
plane covariance at the placed endpoints.  The integrability of each placed history density
against the incoming variation and the line displacements is the finite-mass input of the plane
budget. -/
private theorem planeHistoryRowSum_readout_of_integrable_atRatio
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
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ) (hT : Measurable T) (K : ℝ) (hK : ∀ z, ‖T z‖ ≤ K) :
    (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ;
      planeHistoryRowSumAtRatio D z₀ j A pick root χ ψ dirs keepSource anchor U factor]) =
      ∫ᵛ y, (∫ Z, T (referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
        (1 * (factor * (A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs
          (nativePositionVertexPlacement root y Z))))
          ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hGi (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))) := by
    obtain ⟨hDens, hRet⟩ := planeHistoryAtRatio_measurable D z₀ j hz A pick χ ψ dirs H root keepSource
    have hKeep : Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
      (referenceUV_reanchor_measurable anchor).comp hRet
    refine (hint H).bdd_mul (hT.comp hKeep).aestronglyMeasurable
      (ae_of_all _ fun p => hK _) |>.congr (ae_of_all _ fun p => ?_)
    simp only [planeHistoryTestedAtRatio, Function.comp_apply]
  have hrowFin (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H
        root χ ψ dirs keepSource anchor U factor).variation :=
    planeHistoryRow_variation_finite_atRatio D z₀ j hz A pick root χ ψ dirs keepSource anchor U factor H (hint H)
  have hTint (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      (nativePositionPlacedHistoryRow (nativePositionShellGeometryPAtRatio D j z₀) A pick H
        root χ ψ dirs keepSource anchor U factor).Integrable T := by
    have := hrowFin H
    exact Integrable.of_bound hT.aestronglyMeasurable K (ae_of_all _ hK)
  unfold planeHistoryRowSumAtRatio
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun H _ => hTint H)]
  rw [Finset.sum_congr rfl (fun H _ => planeHistoryRow_readout_of_integrable_atRatio D z₀ j hz A pick H root
    χ ψ dirs keepSource anchor U factor (hint H) T hT K hK)]
  let gH (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (y : PlacedBlocks f src) : ℂ :=
    ∫ Z, planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val
      (nativePositionVertexPlacement root y Z)
      ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))
  have hgEq (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (y : PlacedBlocks f src) :
      gH H y = ∫ x, planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val
        (nativePositionHistoryPlacement A pick H root y x)
        ∂Measure.pi (fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))) :=
    (integral_nativePositionHistoryPlacement A pick H root y
      (planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val)
      (fun c P => planeHistoryTestedAtRatio_translate D z₀ j A pick χ ψ dirs keepSource anchor factor T
        H.1.val H.2.val P c)).symm
  have hgInt (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      (referenceUV_coefficientProduct U).Integrable (gH H) := by
    have h := (hGi H).integral_prod_left
    refine h.congr (ae_of_all _ fun y => ?_)
    exact (hgEq H y).symm
  have hsum := VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ)
    (μ := referenceUV_coefficientProduct U) (Finset.univ : Finset (JetKernelOneStepWickHistories
      A.blackVertex A.whiteVertex)) (f := gH) (fun H _ => hgInt H)
  change ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      ∫ᵛ y, gH H y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] = _
  rw [← hsum]
  apply VectorMeasure.integral_congr_ae
  have hae : ∀ᵐ y ∂(referenceUV_coefficientProduct U).variation,
      ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        Integrable (fun Z => planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T
          H.1.val H.2.val (nativePositionVertexPlacement root y Z))
          (Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))) := by
    rw [ae_all_iff]
    intro H
    filter_upwards [(hGi H).prod_right_ae] with y hy
    exact (integrable_nativePositionHistoryPlacement A pick H root y
      (planeHistoryTestedAtRatio D z₀ j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val)
      (fun c P => planeHistoryTestedAtRatio_translate D z₀ j A pick χ ψ dirs keepSource anchor factor T
        H.1.val H.2.val P c)).mp hy
  filter_upwards [hae] with y hy
  change ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex, gH H y = _
  simp only [gH]
  rw [← integral_finsetSum _ (fun H _ => hy H)]
  congr 1
  funext Z
  simp only [planeHistoryTestedAtRatio]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, planeHistoryDensityAtRatio_sum]
/-- At the prescribed incoming ratio, the Fourier test of the signed placed
history rows is the signed sum of routed matchings. The integrability input
is taken against the variation of the actual incoming product measure. -/
theorem planeHistoryRowSum_fourier_readout_of_integrable_atRatio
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
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0) :
    (∫ᵛ z, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ z
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          planeHistoryRowSumAtRatio D z₀ j A pick root χ ψ dirs keepSource anchor U factor]) =
      factor * (A.wickSign * ∑ σ, planeRoutedReadoutTermAtRatio D z₀ j A pick root χ ψ dirs keepSource U κ σ) := by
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
      (factor * A.wickSign) * ∑ σ, planeRetainedTest (packet7C3Parameters D) hs κ
          (placedRetained pick keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j A pick root χ ψ dirs keepSource κ σ y := by
    intro y
    rw [planeInner_eq_atRatio D z₀ j hz A pick root hb hw χ ψ dirs keepSource anchor factor κ hκ y,
      ← Finset.mul_sum, mul_assoc]
  have hall := fun σ => planeMatchingCenterTermAtRatio_readout D z₀ j hz A pick root χ ψ dirs keepSource U κ σ
  rw [VectorMeasure.integral_congr_ae (ae_of_all _ hin)]
  have hmeas : Measurable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j A pick root χ ψ dirs keepSource κ σ y) :=
    Finset.measurable_sum _ fun σ _ => (hall σ).1
  have hintg : μ.Integrable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j A pick root χ ψ dirs keepSource κ σ y) :=
    VectorMeasure.Integrable.fun_finsetSum _ fun σ _ => (hall σ).2.1
  rw [vectorIntegral_const_mul μ _ _ hmeas hintg,
    VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ)
      (Finset.univ : Finset (Equiv.Perm (Fin q))) (fun σ _ => (hall σ).2.1)]
  rw [Finset.sum_congr rfl fun σ _ => (hall σ).2.2]
  ring

/-- The signed Fourier read in lattice orientation uses the exchanged
black and white blocks and the same prescribed shell ratio. -/
theorem planeHistoryRowSum_fourier_readout_exchanged_atRatio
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
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0) :
    (∫ᵛ z, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ z
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          planeHistoryRowSumAtRatio D z₀ j A pick root χ ψ dirs keepSource anchor U factor]) =
      factor * ((exchangedFamily A).wickSign * ∑ σ, planeRoutedReadoutTermAtRatio D z₀ j
        (exchangedFamily A) (exchangedPick pick) root ψ χ dirs keepSource U κ σ) := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hs := planeHalf_pos D
  obtain ⟨hb', hw'⟩ := exchanged_compat A pick hb hw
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
      (factor * (exchangedFamily A).wickSign) * ∑ σ, planeRetainedTest (packet7C3Parameters D) hs κ
          (placedRetained (exchangedPick pick) keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j (exchangedFamily A) (exchangedPick pick) root ψ χ dirs
          keepSource κ σ y := by
    intro y
    have hW : ∀ Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ,
        A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs (nativePositionVertexPlacement root y Z) =
          (exchangedFamily A).wickSign * planeConnectedWickSumAtRatio D z₀ j (exchangedFamily A)
            (exchangedPick pick) ψ χ dirs (nativePositionVertexPlacement root y Z) :=
      fun Z => (wickSign_mul_planeConnectedWickSumAtRatio_exchange D z₀ j hz A pick χ ψ dirs _).symm
    simp_rw [hW, ← placedRetained_exchangedPick pick keepSource]
    rw [planeInner_eq_atRatio D z₀ j hz (exchangedFamily A) (exchangedPick pick) root hb' hw' ψ χ dirs
      keepSource anchor factor κ hκ y, ← Finset.mul_sum, mul_assoc]
  have hall := fun σ => planeMatchingCenterTermAtRatio_readout D z₀ j hz (exchangedFamily A)
    (exchangedPick pick) root ψ χ dirs keepSource U κ σ
  rw [VectorMeasure.integral_congr_ae (ae_of_all _ hin)]
  have hmeas : Measurable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained (exchangedPick pick) keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j (exchangedFamily A) (exchangedPick pick) root ψ χ dirs
          keepSource κ σ y) :=
    Finset.measurable_sum _ fun σ _ => (hall σ).1
  have hintg : μ.Integrable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained (exchangedPick pick) keepSource y) *
        planeMatchingCenterTermAtRatio D z₀ j (exchangedFamily A) (exchangedPick pick) root ψ χ dirs
          keepSource κ σ y) :=
    VectorMeasure.Integrable.fun_finsetSum _ fun σ _ => (hall σ).2.1
  rw [vectorIntegral_const_mul μ _ _ hmeas hintg,
    VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ)
      (Finset.univ : Finset (Equiv.Perm (Fin q))) (fun σ _ => (hall σ).2.1)]
  rw [Finset.sum_congr rfl fun σ _ => (hall σ).2.2]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
