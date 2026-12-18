-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCenterRouting
import TiltedIsing.Impl.Reference.PlaneFourierReadout
public import TiltedIsing.Impl.Reference.PlaneOrientation
import Mathlib.Tactic

/-! # Summing and reading the signed plane matchings at the window ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The connected Wick graph sum of the plane covariance at a placed configuration. -/
@[expose] noncomputable def planeConnectedWickSumAtRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) : ℂ :=
  ∑ σ : Equiv.Perm (Fin q),
    if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
      gaussianMomentCoefficient
        (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ (placedBlack pick P) (placedWhite pick P)
          (fun i => dirs (pick (.inl i)).1 (pick (.inl i)).2)
          (fun i => dirs (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2)) σ
    else 0

/-- The vertex-translation integral of one matching at the incoming blocks `y`: zero unless `σ`
is connected and colour-matched. -/
@[expose] noncomputable def planeMatchingCenterTermAtRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (σ : Equiv.Perm (Fin q)) (y : PlacedBlocks f src) : ℂ :=
  if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
    if _ : ∀ e, χ (σ e) = ψ e then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ∫ k, planeGenericRouted (packet7C3Parameters D) (planeHalf_pos D) pick
              (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
              (retainedCharge (retainedVertex pick keepSource) κ) σ
              (fun e => planeWickSpectrumAtRatio D z j (χ (σ e))
                (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e)) y k
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))
    else 0
  else 0

/-- A matching with a colour mismatch has vanishing Wick coefficient. -/
private theorem gaussianMomentCoefficient_nativeSquare_atRatio_eq_zero
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (χ ψ : Fin q → Bool)
    (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) (σ : Equiv.Perm (Fin q))
    (hm : ¬ ∀ i, χ (σ i) = ψ i) :
    gaussianMomentCoefficient (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e) σ = 0 := by
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  unfold gaussianMomentCoefficient
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp
  · simp [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, hi]

/-- For fixed incoming blocks `y`, the integral over the vertex translations of the tested
connected Wick graph sum is `factor * wickSign` times the retained phase of `y` and the sum over
the matchings of their center terms. -/
theorem planeInner_eq_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m) (factor : ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ k, κ k = 0) (y : PlacedBlocks f src) :
    (∫ Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ,
        planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
          (referenceUV_reanchor anchor
            (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
          (1 * (factor * (A.wickSign * planeConnectedWickSumAtRatio D z j A pick χ ψ dirs
            (nativePositionVertexPlacement root y Z))))
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      factor * A.wickSign *
        (planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
            (placedRetained pick keepSource y) *
          ∑ σ, planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ y) := by
  have hs := planeHalf_pos D
  let a := retainedCharge (retainedVertex pick keepSource) κ
  let S (σ : Equiv.Perm (Fin q)) (Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ) : ℂ :=
    if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
      Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ
    else 0
  have hpt : ∀ Z, planeRetainedTest (packet7C3Parameters D) hs κ
          (referenceUV_reanchor anchor
            (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
          (1 * (factor * (A.wickSign * planeConnectedWickSumAtRatio D z j A pick χ ψ dirs
            (nativePositionVertexPlacement root y Z)))) =
      (factor * A.wickSign * planeRetainedTest (packet7C3Parameters D) hs κ
            (placedRetained pick keepSource y)) * ∑ σ, S σ Z := by
    intro Z
    rw [planeRetainedTest_reanchor _ hs κ hκ anchor,
      planeRetainedTest_placement _ hs pick keepSource κ root y Z]
    have hS : ∑ σ, S σ Z = Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
        (extendTranslation root Z u)) * planeConnectedWickSumAtRatio D z j A pick χ ψ dirs
          (nativePositionVertexPlacement root y Z) := by
      unfold planeConnectedWickSumAtRatio
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [S]
      split_ifs <;> first | rfl | simp
    rw [hS]
    ring
  have hSint : ∀ σ, Integrable (S σ) (Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} =>
      (volume : Measure (ℝ × ℝ)))) := by
    intro σ
    by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · by_cases hm : ∀ e, χ (σ e) = ψ e
      · have := planeWickTerm_integrand_integrable_atRatio D z j hz A pick root hb hw χ ψ dirs σ hc hm a y
        simpa only [S, ite_eq_left hc] using this
      · have h0 : ∀ Z, S σ Z = 0 := by
          intro Z
          simp only [S, ite_eq_left hc]
          rw [gaussianMomentCoefficient_nativeSquare_atRatio_eq_zero D z j χ ψ _ _ _ _ σ hm, mul_zero]
        rw [show S σ = fun _ => 0 from funext h0]
        exact integrable_zero _ _ _
    · have h0 : ∀ Z, S σ Z = 0 := by
        intro Z
        simp only [S, ite_eq_right hc]
      rw [show S σ = fun _ => 0 from funext h0]
      exact integrable_zero _ _ _
  have hSval : ∀ σ, (∫ Z, S σ Z ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} =>
      (volume : Measure (ℝ × ℝ)))) =
      planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ y := by
    intro σ
    unfold planeMatchingCenterTermAtRatio
    by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · by_cases hm : ∀ e, χ (σ e) = ψ e
      · rw [dite_eq_left hc, dite_eq_left hm]
        simp only [S, ite_eq_left hc]
        exact planeMatching_centerIntegral_atRatio D z j hz A pick root hb hw χ ψ dirs keepSource κ σ hc hm y
      · rw [dite_eq_left hc, dite_eq_right hm]
        have h0 : ∀ Z, S σ Z = 0 := by
          intro Z
          simp only [S, ite_eq_left hc]
          rw [gaussianMomentCoefficient_nativeSquare_atRatio_eq_zero D z j χ ψ _ _ _ _ σ hm, mul_zero]
        simp_rw [h0]
        simp
    · rw [dite_eq_right hc]
      have h0 : ∀ Z, S σ Z = 0 := by
        intro Z
        simp only [S, ite_eq_right hc]
      simp_rw [h0]
      simp
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
    integral_finsetSum _ (fun σ _ => hSint σ)]
  simp_rw [hSval]
  ring

/-- Integrating the retained test against the incoming measures gives the routed matching.
Both position integration and the routed spectra use the same incoming ratio. -/
theorem planeMatchingCenterTermAtRatio_readout
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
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
          planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ y) ∧
      (referenceUV_coefficientProduct U).Integrable (fun y : PlacedBlocks f src =>
        planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
            (placedRetained pick keepSource y) *
          planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ y) ∧
      (∫ᵛ y, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
            (placedRetained pick keepSource y) *
          planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U]) =
        planeRoutedReadoutTermAtRatio D z j A pick root χ ψ dirs keepSource U κ σ := by
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  have hs := planeHalf_pos D
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  swap
  · have h0 : planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ = fun _ => 0 := by
      funext y
      unfold planeMatchingCenterTermAtRatio
      rw [dite_eq_right hc]
    have h1 : planeRoutedReadoutTermAtRatio D z j A pick root χ ψ dirs keepSource U κ σ = 0 := by
      unfold planeRoutedReadoutTermAtRatio
      rw [dite_eq_right hc]
    rw [h0, h1]
    simp only [mul_zero]
    exact ⟨measurable_const, integrable_zero _ _ _, VectorMeasure.integral_zero⟩
  by_cases hm : ∀ e, χ (σ e) = ψ e
  swap
  · have h0 : planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ = fun _ => 0 := by
      funext y
      unfold planeMatchingCenterTermAtRatio
      rw [dite_eq_left hc, dite_eq_right hm]
    have h1 : planeRoutedReadoutTermAtRatio D z j A pick root χ ψ dirs keepSource U κ σ = 0 := by
      unfold planeRoutedReadoutTermAtRatio
      rw [dite_eq_left hc, dite_eq_right hm]
    rw [h0, h1]
    simp only [mul_zero]
    exact ⟨measurable_const, integrable_zero _ _ _, VectorMeasure.integral_zero⟩
  -- the main case: a connected colour-matched matching
  have hspec_c : ∀ e : Fin q, Continuous (fun p => planeWickSpectrumAtRatio D z j (χ (σ e))
      (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e) p) := fun e =>
    continuous_planeWickSpectrum_atRatio D z j hz _ _ _
  have hspecInt := integrable_routed_prod
    (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
    (retainedCharge (retainedVertex pick keepSource) κ)
    (fun e p => planeWickSpectrumAtRatio D z j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
      (planeWhiteDirs pick dirs e) p)
    hspec_c (fun e => (continuous_planeWickSpectrum_atRatio D z j hz _ _ _).bounded_above_of_compact_support
      (hasCompactSupport_planeWickSpectrum_atRatio D z j _ _ _))
    (fun e => (continuous_planeWickSpectrum_atRatio D z j hz _ _ _).integrable_of_hasCompactSupport
      (hasCompactSupport_planeWickSpectrum_atRatio D z j _ _ _))
  obtain ⟨hint, hval⟩ := generic_readout (packet7C3Parameters D) hs pick keepSource U
    (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
    (retainedCharge (retainedVertex pick keepSource) κ) σ
    (fun e p => planeWickSpectrumAtRatio D z j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
      (planeWhiteDirs pick dirs e) p) hspec_c hspecInt κ
  have hgm := measurable_generic_joint (packet7C3Parameters D) hs pick keepSource
    (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
    (retainedCharge (retainedVertex pick keepSource) κ) σ
    (fun e p => planeWickSpectrumAtRatio D z j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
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
        planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ y =
      cσ * ∫ k, planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeGenericRouted (packet7C3Parameters D) hs pick
          (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
          (retainedCharge (retainedVertex pick keepSource) κ) σ
          (fun e p => planeWickSpectrumAtRatio D z j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
            (planeWhiteDirs pick dirs e) p) y k
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
    intro y
    unfold planeMatchingCenterTermAtRatio
    rw [dite_eq_left hc, dite_eq_left hm]
    rw [integral_const_mul]
    simp only [hcσ]
    ring
  have hfun : (fun y : PlacedBlocks f src =>
      planeRetainedTest (packet7C3Parameters D) hs κ (placedRetained pick keepSource y) *
        planeMatchingCenterTermAtRatio D z j A pick root χ ψ dirs keepSource κ σ y) =
      fun y => cσ * ∫ k, planeRetainedTest (packet7C3Parameters D) hs κ
        (placedRetained pick keepSource y) *
        planeGenericRouted (packet7C3Parameters D) hs pick
          (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
          (retainedCharge (retainedVertex pick keepSource) κ) σ
          (fun e p => planeWickSpectrumAtRatio D z j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
            (planeWhiteDirs pick dirs e) p) y k
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := funext hterm
  rw [hfun]
  refine ⟨measurable_const.mul hinnerM, hint.const_mul cσ, ?_⟩
  rw [vectorIntegral_const_mul _ cσ _ hinnerM hint, hval]
  unfold planeRoutedReadoutTermAtRatio
  rw [dite_eq_left hc, dite_eq_left hm]
  simp only [hcσ, mul_assoc]

/-- The connected Wick sum of the exchanged family is `(-1)^q` times the original one. -/
private theorem planeConnectedWickSumAtRatio_exchange
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (hz : ‖z₀‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) :
    planeConnectedWickSumAtRatio D z₀ j (exchangedFamily A) (exchangedPick pick) ψ χ dirs P =
      (-1 : ℂ) ^ q * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P := by
  unfold planeConnectedWickSumAtRatio
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin q)))]
  simp only [Equiv.inv_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [diracWickContractionGraph_exchanged]
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · simp only [hc, ite_true]
    have e1 : (fun i => dirs ((exchangedPick pick) (Sum.inl i)).fst
        ((exchangedPick pick) (Sum.inl i)).snd) = planeWhiteDirs pick dirs :=
      planeBlackDirs_exchangedPick pick dirs
    have e2 : (fun i => dirs ((exchangedPick pick) (Sum.inr (Sum.inl i))).fst
        ((exchangedPick pick) (Sum.inr (Sum.inl i))).snd) = planeBlackDirs pick dirs :=
      planeWhiteDirs_exchangedPick pick dirs
    rw [placedBlack_exchangedPick, placedWhite_exchangedPick, e1, e2]
    exact gaussianMomentCoefficient_exchange _ _
      (fun i k => planeCovariance_exchange_atRatio D z₀ j hz χ ψ _ _ _ _ i k) σ
  · simp [hc]

/-- The signed connected Wick sum is unchanged under the exchange of black and white. -/
theorem wickSign_mul_planeConnectedWickSumAtRatio_exchange
    (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (hz : ‖z₀‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (P : PlacedBlocks f src) :
    (exchangedFamily A).wickSign * planeConnectedWickSumAtRatio D z₀ j (exchangedFamily A)
        (exchangedPick pick) ψ χ dirs P =
      A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P := by
  rw [exchangedFamily_wickSign, planeConnectedWickSumAtRatio_exchange D z₀ j hz]
  have hsq : ((-1 : ℂ) ^ q) * ((-1 : ℂ) ^ q) = 1 := by rw [← mul_pow]; simp
  linear_combination (A.wickSign * planeConnectedWickSumAtRatio D z₀ j A pick χ ψ dirs P) * hsq

end TiltedIsing.Impl.Reference.Packet7R1
