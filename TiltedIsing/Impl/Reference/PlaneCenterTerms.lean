-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRoutedTerm
public import TiltedIsing.Impl.Reference.PlaneWickReadout
import Mathlib.Tactic

/-! # The vertex-translation integral of the summed plane Wick graphs

Step (b3) of the plane readout, piece 6.  For fixed incoming blocks `y`, the integral over the
vertex translations of the tested connected Wick graph sum of the plane covariance is
`factor * wickSign * (retained phase of y)` times the sum over the matchings `σ` of
`planeMatchingCenterTerm`: zero unless `σ` is connected and colour-matched, in which case
`sign σ * s^(2n)` times the integral of the routed integrand over the loop momenta. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The vertex-translation integral of one matching at the incoming blocks `y`: zero unless `σ`
is connected and colour-matched. -/
@[expose] noncomputable def planeMatchingCenterTerm
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (σ : Equiv.Perm (Fin q)) (y : PlacedBlocks f src) : ℂ :=
  if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
    if _ : ∀ e, χ (σ e) = ψ e then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ∫ k, planeRoutedIntegrand D g j A pick root χ dirs keepSource κ σ hc y k
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))
    else 0
  else 0

/-- The center integral of one connected colour-matched matching is its routed term. -/
theorem planeMatching_centerIntegral
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hflav : ∀ e, χ (σ e) = ψ e) (y : PlacedBlocks f src) :
    (∫ Z : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ,
        Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
            (retainedCharge (retainedVertex pick keepSource) κ u) (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovariance D g j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ∫ k, planeRoutedIntegrand D g j A pick root χ dirs keepSource κ σ hc y k
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane))) := by
  have h := planeWickTerm_centerIntegral_eq_routed D g j hz A pick root hb hw χ ψ dirs σ hc hflav
    (retainedCharge (retainedVertex pick keepSource) κ) y
  refine h.trans ?_
  congr 3
  funext k
  unfold planeRoutedIntegrand
  have hsplit := prod_routed_split (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
    (retainedCharge (retainedVertex pick keepSource) κ)
    (fun e p => Complex.exp (planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) p
        (placedBlack pick y (σ e) - placedWhite pick y e)) *
      planeWickSpectrum D g j (χ (σ e)) (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e) p) k
  rw [Finset.prod_mul_distrib] at hsplit
  exact hsplit.symm

/-- A matching with a colour mismatch has vanishing Wick coefficient. -/
theorem gaussianMomentCoefficient_nativeSquare_eq_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (χ ψ : Fin q → Bool)
    (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2)) (σ : Equiv.Perm (Fin q))
    (hm : ¬ ∀ i, χ (σ i) = ψ i) :
    gaussianMomentCoefficient (nativeSquarePlanarPlacementCovariance D g j χ ψ u v d e) σ = 0 := by
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  unfold gaussianMomentCoefficient
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · simp
  · simp [nativeSquarePlanarPlacementCovariance, Matrix.of_apply, hi]

/-- For fixed incoming blocks `y`, the integral over the vertex translations of the tested
connected Wick graph sum is `factor * wickSign` times the retained phase of `y` and the sum over
the matchings of their center terms. -/
theorem planeInner_eq
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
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
          (1 * (factor * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs
            (nativePositionVertexPlacement root y Z))))
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      factor * A.wickSign *
        (planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) κ
            (placedRetained pick keepSource y) *
          ∑ σ, planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y) := by
  have hs := planeHalf_pos D
  let a := retainedCharge (retainedVertex pick keepSource) κ
  let S (σ : Equiv.Perm (Fin q)) (Z : {i : Fin (r + 1) // i ≠ root} → ℝ × ℝ) : ℂ :=
    if (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
      Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovariance D g j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ
    else 0
  have hpt : ∀ Z, planeRetainedTest (packet7C3Parameters D) hs κ
          (referenceUV_reanchor anchor
            (placedRetained pick keepSource (nativePositionVertexPlacement root y Z))) *
          (1 * (factor * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs
            (nativePositionVertexPlacement root y Z)))) =
      (factor * A.wickSign * planeRetainedTest (packet7C3Parameters D) hs κ
            (placedRetained pick keepSource y)) * ∑ σ, S σ Z := by
    intro Z
    rw [planeRetainedTest_reanchor _ hs κ hκ anchor,
      planeRetainedTest_placement _ hs pick keepSource κ root y Z]
    have hS : ∑ σ, S σ Z = Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
        (extendTranslation root Z u)) * planeConnectedWickSum D g j A pick χ ψ dirs
          (nativePositionVertexPlacement root y Z) := by
      unfold planeConnectedWickSum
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
      · have := planeWickTerm_integrand_integrable D g j hz A pick root hb hw χ ψ dirs σ hc hm a y
        simpa only [S, ite_eq_left hc] using this
      · have h0 : ∀ Z, S σ Z = 0 := by
          intro Z
          simp only [S, ite_eq_left hc]
          rw [gaussianMomentCoefficient_nativeSquare_eq_zero D g j χ ψ _ _ _ _ σ hm, mul_zero]
        rw [show S σ = fun _ => 0 from funext h0]
        exact integrable_zero _ _ _
    · have h0 : ∀ Z, S σ Z = 0 := by
        intro Z
        simp only [S, ite_eq_right hc]
      rw [show S σ = fun _ => 0 from funext h0]
      exact integrable_zero _ _ _
  have hSval : ∀ σ, (∫ Z, S σ Z ∂Measure.pi (fun _ : {i : Fin (r + 1) // i ≠ root} =>
      (volume : Measure (ℝ × ℝ)))) =
      planeMatchingCenterTerm D g j A pick root χ ψ dirs keepSource κ σ y := by
    intro σ
    unfold planeMatchingCenterTerm
    by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
    · by_cases hm : ∀ e, χ (σ e) = ψ e
      · rw [dite_eq_left hc, dite_eq_left hm]
        simp only [S, ite_eq_left hc]
        exact planeMatching_centerIntegral D g j hz A pick root hb hw χ ψ dirs keepSource κ σ hc hm y
      · rw [dite_eq_left hc, dite_eq_right hm]
        have h0 : ∀ Z, S σ Z = 0 := by
          intro Z
          simp only [S, ite_eq_left hc]
          rw [gaussianMomentCoefficient_nativeSquare_eq_zero D g j χ ψ _ _ _ _ σ hm, mul_zero]
        simp_rw [h0]
        simp
    · rw [dite_eq_right hc]
      have h0 : ∀ Z, S σ Z = 0 := by
        intro Z
        simp only [S, ite_eq_right hc]
      simp_rw [h0]
      simp
  rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
    integral_finset_sum _ (fun σ _ => hSint σ)]
  simp_rw [hSval]
  ring

end

end TiltedIsing.Impl.Reference.Packet7R1
