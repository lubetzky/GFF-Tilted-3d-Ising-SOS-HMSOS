-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneOrientation
public import TiltedIsing.Impl.Reference.PlaneFourierReadout
import Mathlib.Tactic

/-! # The Fourier readout of the plane history rows, in the orientation of the lattice family

Step (b4) of the plane readout, piece 5.  The plane histories of `NativePositionRetainedSubset`
contract the occurrences of colour `true` (role `fastBlack`) with those of colour `false`.  Under
the dictionary between plane colours and jet labels the former carry the white labels, so the
lattice occurrence family of the same datum has the two blocks exchanged.  We re-express the
readout of the summed plane history rows (`planeHistoryRowSum_fourier_readout_of_integrable`) as
the signed sum of routed readout terms of the exchanged family `exchangedFamily A`, with the slot
enumeration `exchangedPick pick`, and with the roles of the colours `χ`, `ψ` exchanged. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- Reading out the summed plane history rows against the Fourier test of the retained legs, in
the orientation of the lattice family: the lattice black block consists of the plane white
occurrences.  CONDITIONAL on the finite-mass input `hint`, as in
`planeHistoryRowSum_fourier_readout_of_integrable`. -/
theorem planeHistoryRowSum_fourier_readout_exchanged
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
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
        1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0) :
    (∫ᵛ z, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ z
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          planeHistoryRowSum D g j A pick root χ ψ dirs keepSource anchor U factor]) =
      factor * ((exchangedFamily A).wickSign * ∑ σ, planeRoutedReadoutTerm D g j
        (exchangedFamily A) (exchangedPick pick) root ψ χ dirs keepSource U κ σ) := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hs := planeHalf_pos D
  obtain ⟨hb', hw'⟩ := exchanged_compat A pick hb hw
  rw [planeHistoryRowSum_readout_of_integrable D g j hz A pick root χ ψ dirs keepSource anchor U
    factor hint (planeRetainedTest (packet7C3Parameters D) hs κ)
    (measurable_planeRetainedTest _ hs κ) 1 (fun z => (norm_planeRetainedTest _ hs κ z).le)]
  set μ := referenceUV_coefficientProduct U with hμ
  have hin : ∀ y : PlacedBlocks f src, (∫ Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ,
        planeRetainedTest (packet7C3Parameters D) hs κ
          (referenceUV_reanchor anchor
            (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
          (1 * (factor * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs
            (nativePositionVertexPlacement root y Z))))
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      (factor * (exchangedFamily A).wickSign) * ∑ σ, planeRetainedTest (packet7C3Parameters D) hs κ
          (placedRetained (exchangedPick pick) keepSource y) *
        planeMatchingCenterTerm D g j (exchangedFamily A) (exchangedPick pick) root ψ χ dirs
          keepSource κ σ y := by
    intro y
    have hW : ∀ Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ,
        A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs (nativePositionVertexPlacement root y Z) =
          (exchangedFamily A).wickSign * planeConnectedWickSum D g j (exchangedFamily A)
            (exchangedPick pick) ψ χ dirs (nativePositionVertexPlacement root y Z) :=
      fun Z => (wickSign_mul_planeConnectedWickSum_exchange D g j hz A pick χ ψ dirs _).symm
    simp_rw [hW, ← placedRetained_exchangedPick pick keepSource]
    rw [planeInner_eq D g j hz (exchangedFamily A) (exchangedPick pick) root hb' hw' ψ χ dirs
      keepSource anchor factor κ hκ y, ← Finset.mul_sum, mul_assoc]
  have hall := fun σ => planeMatchingCenterTerm_readout D g j hz (exchangedFamily A)
    (exchangedPick pick) root ψ χ dirs keepSource U κ σ
  rw [VectorMeasure.integral_congr_ae (ae_of_all _ hin)]
  have hmeas : Measurable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained (exchangedPick pick) keepSource y) *
        planeMatchingCenterTerm D g j (exchangedFamily A) (exchangedPick pick) root ψ χ dirs
          keepSource κ σ y) :=
    Finset.measurable_sum _ fun σ _ => (hall σ).1
  have hintg : μ.Integrable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained (exchangedPick pick) keepSource y) *
        planeMatchingCenterTerm D g j (exchangedFamily A) (exchangedPick pick) root ψ χ dirs
          keepSource κ σ y) :=
    VectorMeasure.Integrable.fun_finsetSum _ fun σ _ => (hall σ).2.1
  rw [vectorIntegral_const_mul μ _ _ hmeas hintg,
    VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ)
      (Finset.univ : Finset (Equiv.Perm (Fin q))) (fun σ _ => (hall σ).2.1)]
  rw [Finset.sum_congr rfl fun σ _ => (hall σ).2.2]
  ring

end

end TiltedIsing.Impl.Reference.Packet7R1
