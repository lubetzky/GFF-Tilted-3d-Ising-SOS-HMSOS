-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRoutedReadout
public import TiltedIsing.Impl.Reference.PlaneCenterTerms
public import TiltedIsing.Impl.Reference.PlaneWickReadout
import Mathlib.Tactic

/-! # The Fourier readout of the summed plane history rows

Step (b3) of the plane readout, piece 8.  Reading the summed plane history rows of an occurrence
family out against the Fourier test of the retained legs with plane momenta `κ` of total zero, the
result is `factor * wickSign` times the sum over the connected colour-matched matchings `σ` of
`sign σ * s^(2n)` times the integral over the independent loop momenta of the product of the routed
spectra of the lines and of the readouts `planeLeafReadout` of the incoming blocks at the slot
momenta `planeLegMomentum`.  The statement is conditional on the integrability `hint` of the placed
densities, which is a finite-mass input of the plane budget. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The routed readout term of one matching: zero unless `σ` is connected and colour-matched, and
otherwise `sign σ * s^(2n)` times the loop-momentum integral of the product of the routed spectra
of the lines and the readouts of the incoming blocks at the slot momenta. -/
@[expose] noncomputable def planeRoutedReadoutTerm
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q)) : ℂ :=
  if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
    if _ : ∀ e, χ (σ e) = ψ e then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ∫ k, (∏ e : Fin q, planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
              (planeWhiteDirs pick dirs e)
              ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                (retainedCharge (retainedVertex pick keepSource) κ) k e)) *
            ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
              (planeLegMomentum pick keepSource σ
                ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                  (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))
    else 0
  else 0

/-- The readout against the product of the incoming coefficient measures of the retained phase
times the center term of one matching is its routed readout term. -/
theorem planeMatchingCenterTerm_readout
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q)) :
    Measurable (fun y : PlacedBlocks f src =>
        planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
            (placedRetained pick keepSource y) *
          planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y) ∧
      (referenceUV_coefficientProduct U).Integrable (fun y : PlacedBlocks f src =>
        planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
            (placedRetained pick keepSource y) *
          planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y) ∧
      (∫ᵛ y, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
            (placedRetained pick keepSource y) *
          planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U]) =
        planeRoutedReadoutTerm D g j A pick root χ ψ dirs keepSource U κ σ := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hs := planeHalf_pos D
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  swap
  · have h0 : planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ = fun _ => 0 := by
      funext y
      unfold planeMatchingCenterTerm
      rw [dite_eq_right hc]
    have h1 : planeRoutedReadoutTerm D g j A pick root χ ψ dirs keepSource U κ σ = 0 := by
      unfold planeRoutedReadoutTerm
      rw [dite_eq_right hc]
    rw [h0, h1]
    simp only [mul_zero]
    exact ⟨measurable_const, integrable_zero _ _ _, VectorMeasure.integral_zero⟩
  by_cases hm : ∀ e, χ (σ e) = ψ e
  swap
  · have h0 : planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ = fun _ => 0 := by
      funext y
      unfold planeMatchingCenterTerm
      rw [dite_eq_left hc, dite_eq_right hm]
    have h1 : planeRoutedReadoutTerm D g j A pick root χ ψ dirs keepSource U κ σ = 0 := by
      unfold planeRoutedReadoutTerm
      rw [dite_eq_left hc, dite_eq_right hm]
    rw [h0, h1]
    simp only [mul_zero]
    exact ⟨measurable_const, integrable_zero _ _ _, VectorMeasure.integral_zero⟩
  -- the main case: a connected colour-matched matching
  have hspec_c : ∀ e : Fin q, Continuous (fun p => planeWickSpectrum D g j (χ (σ e))
      (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e) p) := fun e =>
    continuous_planeWickSpectrum D g j hz _ _ _
  have hspecInt := integrable_routed_prod
    (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
    (retainedCharge (retainedVertex pick keepSource) κ)
    (fun e p => planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
      (planeWhiteDirs pick dirs e) p)
    hspec_c (fun e => bounded_planeWickSpectrum D g j hz _ _ _)
    (fun e => integrable_planeWickSpectrum D g j hz _ _ _)
  obtain ⟨hint, hval⟩ := generic_readout (packet7C3Parameters D) hs pick keepSource U
    (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
    (retainedCharge (retainedVertex pick keepSource) κ) σ
    (fun e p => planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
      (planeWhiteDirs pick dirs e) p) hspec_c hspecInt κ
  have hgm := measurable_generic_joint (packet7C3Parameters D) hs pick keepSource
    (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
    (retainedCharge (retainedVertex pick keepSource) κ) σ
    (fun e p => planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
      (planeWhiteDirs pick dirs e) p) hspec_c κ
  have hinnerM := (hgm.stronglyMeasurable.integral_prod_right' (ν := (Measure.pi fun _ :
    {e : Fin q // e ∉ Set.range
      (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).parentLine} =>
    (volume : Measure ReferenceSamplingPlane)))).measurable
  set cσ : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root})
    with hcσ
  have hterm : ∀ y : PlacedBlocks f src,
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y =
      cσ * ∫ k, planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeGenericRouted (packet7C3Parameters D) hs pick
          (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
          (retainedCharge (retainedVertex pick keepSource) κ) σ
          (fun e p => planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
            (planeWhiteDirs pick dirs e) p) y k
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
    intro y
    unfold planeMatchingCenterTerm
    rw [dite_eq_left hc, dite_eq_left hm]
    rw [integral_const_mul]
    unfold planeRoutedIntegrand planeGenericRouted
    simp only [hcσ]
    ring
  have hfun : (fun y : PlacedBlocks f src =>
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y) =
      fun y => cσ * ∫ k, planeRetainedTest (packet7C3Parameters D) hs κ
        (placedRetained pick keepSource y) *
        planeGenericRouted (packet7C3Parameters D) hs pick
          (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
          (retainedCharge (retainedVertex pick keepSource) κ) σ
          (fun e p => planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
            (planeWhiteDirs pick dirs e) p) y k
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := funext hterm
  rw [hfun]
  refine ⟨measurable_const.mul hinnerM, hint.const_mul cσ, ?_⟩
  rw [vectorIntegral_const_mul _ cσ _ hinnerM hint, hval]
  unfold planeRoutedReadoutTerm
  rw [dite_eq_left hc, dite_eq_left hm]
  simp only [hcσ, mul_assoc]

/-- Reading out the summed plane history rows against the Fourier test of the retained legs: the
sum over the connected colour-matched matchings of their routed readout terms.  CONDITIONAL on the
integrability `hint` of the placed history densities against the incoming variation times the
line displacements (a finite-mass input of the plane budget, not a source premise). -/
theorem planeHistoryRowSum_fourier_readout_of_integrable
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
      factor * (A.wickSign * ∑ σ, planeRoutedReadoutTerm D g j A pick root χ ψ dirs keepSource U κ σ) := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hs := planeHalf_pos D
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
      (factor * A.wickSign) * ∑ σ, planeRetainedTest (packet7C3Parameters D) hs κ
          (placedRetained pick keepSource y) *
        planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y := by
    intro y
    rw [planeInner_eq D g j hz A pick root hb hw χ ψ dirs keepSource anchor factor κ hκ y,
      ← Finset.mul_sum, mul_assoc]
  have hall := fun σ => planeMatchingCenterTerm_readout D g j hz A pick root χ ψ dirs keepSource U κ σ
  rw [VectorMeasure.integral_congr_ae (ae_of_all _ hin)]
  have hmeas : Measurable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y) :=
    Finset.measurable_sum _ fun σ _ => (hall σ).1
  have hintg : μ.Integrable (fun y : PlacedBlocks f src => ∑ σ : Equiv.Perm (Fin q),
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y) :=
    VectorMeasure.Integrable.fun_finsetSum _ fun σ _ => (hall σ).2.1
  rw [vectorIntegral_const_mul μ _ _ hmeas hintg,
    VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ) (μ := μ)
      (Finset.univ : Finset (Equiv.Perm (Fin q))) (fun σ _ => (hall σ).2.1)]
  rw [Finset.sum_congr rfl fun σ _ => (hall σ).2.2]
  ring

end

end TiltedIsing.Impl.Reference.Packet7R1
