-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneHistoryReadout
public import TiltedIsing.Impl.Reference.PlaneHistorySum
import Mathlib.Tactic

/-! # Readout of the summed plane history rows as a connected Wick integral

Step (b1) of the plane readout, piece 4.  Summing the plane history rows over all compatible
spanning-tree histories of a fixed occurrence family, the readout of a bounded measurable test
is an iterated integral over the incoming coordinates and the vertex translations of the
connected Wick graph sum of the plane covariance at the placed endpoints.  No tree or history
survives in the integrand. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The plane history rows of a fixed occurrence family, summed over all compatible
spanning-tree histories. -/
@[expose] noncomputable def planeHistoryRowSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    VectorMeasure ((Fin t ⊕ Fin m) → ℝ × ℝ) ℂ :=
  ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
    nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H root χ ψ dirs
      keepSource anchor U factor

/-- The connected Wick graph sum of the plane covariance at a placed configuration. -/
@[expose] noncomputable def planeConnectedWickSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) : ℂ :=
  ∑ σ : Equiv.Perm (Fin q),
    if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient
        (nativeSquarePlanarPlacementCovariance D g j χ ψ (placedBlack pick P) (placedWhite pick P)
          (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
          (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)) σ
    else 0

/-- Pointwise, the history densities add up to the Wick sign times the connected Wick sum. -/
theorem planeHistoryDensityAt_sum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) :
    ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val P =
      A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P :=
  nativePositionHistoryDensity_sum_eq A _

/-- The tested placed history integrand. -/
@[expose] noncomputable def planeHistoryTested
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (anchor : Fin t ⊕ Fin m) (factor : ℂ)
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) : ℂ :=
  T (referenceUV_reanchor anchor (placedRetained pick keepSource P)) *
    (1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs S H P))

theorem planeHistoryTested_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (anchor : Fin t ⊕ Fin m) (factor : ℂ)
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ)
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) (c : ℝ × ℝ) :
    planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T S H
        (fun i l => P i l + c) =
      planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T S H P := by
  unfold planeHistoryTested
  rw [referenceUV_reanchor_placedRetained_translate, planeHistoryDensityAt_translate]

/-- A plane history row with an integrable placed density has finite variation. -/
theorem planeHistoryRow_variation_finite
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (hint : Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) :
    IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H
      root χ ψ dirs keepSource anchor U factor).variation := by
  have : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  obtain ⟨hDens, hRet⟩ := planeHistory_measurable D g j hz A pick χ ψ dirs H root keepSource
  rw [nativePositionPlacedHistoryRow_plane]
  exact (pinnedHistoryPushforward_spec (referenceUV_coefficientProduct U)
    (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))
    (fun p => 1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
      (nativePositionHistoryPlacement A pick H root p.1 p.2)))
    (measurable_const.mul (measurable_const.mul hDens)) hint _
    ((referenceUV_reanchor_measurable anchor).comp hRet)).1

/-- Readout of the summed plane history rows by a bounded measurable test: the iterated integral,
over the incoming coordinates and the vertex translations, of the connected Wick graph sum of the
plane covariance at the placed endpoints.  The integrability of each placed history density
against the incoming variation and the line displacements is the finite-mass input of the plane
budget. -/
theorem planeHistoryRowSum_readout_of_integrable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ) (hT : Measurable T) (K : ℝ) (hK : ∀ z, ‖T z‖ ≤ K) :
    (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ;
      planeHistoryRowSum D g j A pick root χ ψ dirs keepSource anchor U factor]) =
      ∫ᵛ y, (∫ Z, T (referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
        (1 * (factor * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs
          (nativePositionVertexPlacement root y Z))))
          ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  -- the tested integrand on the product space and its integrability, history by history
  have hGi (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))) := by
    obtain ⟨hDens, hRet⟩ := planeHistory_measurable D g j hz A pick χ ψ dirs H root keepSource
    have hKeep : Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
      (referenceUV_reanchor_measurable anchor).comp hRet
    refine (hint H).bdd_mul (hT.comp hKeep).aestronglyMeasurable
      (ae_of_all _ fun p => hK _) |>.congr (ae_of_all _ fun p => ?_)
    simp only [planeHistoryTested, Function.comp_apply]
  have hrowFin (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      IsFiniteMeasure (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H
        root χ ψ dirs keepSource anchor U factor).variation :=
    planeHistoryRow_variation_finite D g j hz A pick root χ ψ dirs keepSource anchor U factor H (hint H)
  have hTint (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) :
      (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H
        root χ ψ dirs keepSource anchor U factor).Integrable T := by
    have := hrowFin H
    exact Integrable.of_bound hT.aestronglyMeasurable K (ae_of_all _ hK)
  unfold planeHistoryRowSum
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun H _ => hTint H)]
  rw [Finset.sum_congr rfl (fun H _ => planeHistoryRow_readout_of_integrable D g j hz A pick H root
    χ ψ dirs keepSource anchor U factor (hint H) T hT K hK)]
  -- the vertex-coordinate integrand of one history
  let gH (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
      (y : PlacedBlocks f src) : ℂ :=
    ∫ Z, planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val
      (nativePositionVertexPlacement root y Z)
      ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))
  have hgEq (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (y : PlacedBlocks f src) :
      gH H y = ∫ x, planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val
        (nativePositionHistoryPlacement A pick H root y x)
        ∂Measure.pi (fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))) :=
    (integral_nativePositionHistoryPlacement A pick H root y
      (planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val)
      (fun c P => planeHistoryTested_translate D g j A pick χ ψ dirs keepSource anchor factor T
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
        Integrable (fun Z => planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T
          H.1.val H.2.val (nativePositionVertexPlacement root y Z))
          (Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ)))) := by
    rw [ae_all_iff]
    intro H
    filter_upwards [(hGi H).prod_right_ae] with y hy
    exact (integrable_nativePositionHistoryPlacement A pick H root y
      (planeHistoryTested D g j A pick χ ψ dirs keepSource anchor factor T H.1.val H.2.val)
      (fun c P => planeHistoryTested_translate D g j A pick χ ψ dirs keepSource anchor factor T
        H.1.val H.2.val P c)).mp hy
  filter_upwards [hae] with y hy
  change ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex, gH H y = _
  simp only [gH]
  rw [← integral_finsetSum _ (fun H _ => hy H)]
  congr 1
  funext Z
  simp only [planeHistoryTested]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, planeHistoryDensityAt_sum]

end

end TiltedIsing.Impl.Reference.Packet7R1
