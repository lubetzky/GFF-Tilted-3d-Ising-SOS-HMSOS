-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneVertexCoordinates
public import TiltedIsing.Impl.Reference.PositionPlanePlacementMass
import Mathlib.Tactic

/-! # Readout of a plane history row in vertex coordinates

Step (b1) of the plane readout, piece 3.  A placed history row of the plane shell is read out by
a bounded measurable test as an iterated integral over the incoming coordinates and the vertex
translations.  The integrand is the signed BBF density of the covariance matrix at the placed
positions, which does not depend on the history through the placement. -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- Block positions `P i l` of a placed configuration of the incoming words. -/
abbrev PlacedBlocks (f src : Fin (r + 1) → ℕ) :=
  ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ

/-- The positions of the black endpoints of a placed configuration. -/
@[expose] def placedBlack (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (P : PlacedBlocks f src) : Fin q → ℝ × ℝ :=
  fun i => P (pick (.inl i)).1 (.inl (pick (.inl i)).2)

/-- The positions of the white endpoints of a placed configuration. -/
@[expose] def placedWhite (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (P : PlacedBlocks f src) : Fin q → ℝ × ℝ :=
  fun i => P (pick (.inr (.inl i))).1 (.inl (pick (.inr (.inl i))).2)

/-- The positions of the retained legs and of the retained sources of a placed configuration. -/
@[expose] def placedRetained (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (keepSource : Fin m → Σ i, Fin (src i)) (P : PlacedBlocks f src) :
    (Fin t ⊕ Fin m) → ℝ × ℝ :=
  Sum.elim (fun i => P (pick (.inr (.inr i))).1 (.inl (pick (.inr (.inr i))).2))
    (fun l => P (keepSource l).1 (.inr (keepSource l).2))

/-- The signed BBF density of one history at a placed configuration, with the plane covariance. -/
@[expose] noncomputable def planeHistoryDensityAt
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) : ℂ :=
  nativePositionHistoryDensity A
    (nativeSquarePlanarPlacementCovariance D g j χ ψ (placedBlack pick P) (placedWhite pick P)
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)) S H

/-- Translating all blocks does not change the density. -/
theorem planeHistoryDensityAt_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : Finset (ForestPair (Fin (r + 1)))) (H : ContractionHistory q S.toList.length)
    (P : PlacedBlocks f src) (c : ℝ × ℝ) :
    planeHistoryDensityAt D g j A pick χ ψ dirs S H (fun i l => P i l + c) =
      planeHistoryDensityAt D g j A pick χ ψ dirs S H P := by
  have hdiff (i k : Fin q) :
      placedWhite pick (fun i l => P i l + c) k - placedBlack pick (fun i l => P i l + c) i =
        placedWhite pick P k - placedBlack pick P i := by
    simp only [placedBlack, placedWhite, add_sub_add_right_eq_sub]
  have hC : nativeSquarePlanarPlacementCovariance D g j χ ψ
      (placedBlack pick (fun i l => P i l + c)) (placedWhite pick (fun i l => P i l + c))
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2) =
      nativeSquarePlanarPlacementCovariance D g j χ ψ (placedBlack pick P) (placedWhite pick P)
      (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
      (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2) := by
    ext i k
    simp only [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, hdiff]
  unfold planeHistoryDensityAt
  rw [hC]

/-- Measurability of the placed density and of the placed retained positions. -/
theorem planeHistory_measurable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (keepSource : Fin m → Σ i, Fin (src i)) :
    Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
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
    have hCov := (measurable_nativePositionPlaneCovariance D g j hz χ ψ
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

/-- Translating all blocks translates the retained positions, which the output pin removes. -/
theorem referenceUV_reanchor_placedRetained_translate
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (anchor : Fin t ⊕ Fin m) (P : PlacedBlocks f src) (c : ℝ × ℝ) :
    referenceUV_reanchor anchor (placedRetained pick keepSource (fun i l => P i l + c)) =
      referenceUV_reanchor anchor (placedRetained pick keepSource P) := by
  funext l
  have h (l : Fin t ⊕ Fin m) : placedRetained pick keepSource (fun i l => P i l + c) l =
      placedRetained pick keepSource P l + c := by
    cases l <;> rfl
  simp only [referenceUV_reanchor, h, add_sub_add_right_eq_sub]

/-- The plane history row is the pinned pushforward of its placed density. -/
theorem nativePositionPlacedHistoryRow_plane
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ) :
    nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H root χ ψ dirs
        keepSource anchor U factor =
      pinnedHistoryPushforward (referenceUV_coefficientProduct U)
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))
        (fun p => 1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        (fun p => referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
  rfl

/-- Readout of one plane history row by a bounded measurable test: an iterated integral over the
incoming coordinates and the translations of the non-root vertices.  The integrability of the
placed density against the incoming variation and the line displacements is the finite-mass input
of the plane budget; no estimate is used here. -/
theorem planeHistoryRow_readout_of_integrable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (factor : ℂ)
    (hint : Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
        (nativePositionHistoryPlacement A pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct U).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (T : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ℂ) (hT : Measurable T) (K : ℝ) (hK : ∀ z, ‖T z‖ ≤ K) :
    (∫ᵛ z, T z ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H root χ ψ dirs
        keepSource anchor U factor]) =
      ∫ᵛ y, (∫ Z, T (referenceUV_reanchor anchor
          (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
        (1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionVertexPlacement root y Z)))
          ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} => (volume : Measure (ℝ × ℝ))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U] := by
  have : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  obtain ⟨hDens, hRet⟩ := planeHistory_measurable D g j hz A pick χ ψ dirs H root keepSource
  have hKeep : Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      referenceUV_reanchor anchor
        (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
    (referenceUV_reanchor_measurable anchor).comp hRet
  rw [nativePositionPlacedHistoryRow_plane]
  have hspec := (pinnedHistoryPushforward_spec (referenceUV_coefficientProduct U)
    (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))
    (fun p => 1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
      (nativePositionHistoryPlacement A pick H root p.1 p.2)))
    (measurable_const.mul (measurable_const.mul hDens)) hint _ hKeep).2.2 T hT K hK
  rw [hspec]
  congr 1
  funext y
  have hF := integral_nativePositionHistoryPlacement A pick H root y
    (fun P => T (referenceUV_reanchor anchor (placedRetained pick keepSource P)) *
      (1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val P)))
    (fun c P => by
      simp only [referenceUV_reanchor_placedRetained_translate, planeHistoryDensityAt_translate])
  exact hF

end

end TiltedIsing.Impl.Reference.Packet7R1
