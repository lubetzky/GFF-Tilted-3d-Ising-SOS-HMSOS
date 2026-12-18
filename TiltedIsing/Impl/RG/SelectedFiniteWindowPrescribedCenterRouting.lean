-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPlaneRouting
public import TiltedIsing.Impl.Reference.PlanePrescribedDilation
public import TiltedIsing.Impl.Reference.PlaneRoutedReadout
import TiltedIsing.Impl.Reference.PlaneOrientation
import Mathlib.Tactic

/-! # Translation integrals of signed plane matchings at the window ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators ContDiff

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The reflected differentiated multiplier at the supplied incoming ratio. -/
private noncomputable def planeLineMultAtRatio (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (w : Bool) (a b : ℕ) (q : ℝ × ℝ) : ℂ :=
  infraredMomentumPower a b (-q) *
    (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j z
      (if w then 1 else -1) (-q)

private theorem contDiff_planeLineMultAtRatio (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (hz : ‖z‖ ≤ 1 / 2) (w : Bool) (a b : ℕ) :
    ContDiff ℝ ∞ (planeLineMultAtRatio D z j w a b) := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have h1 := (packet7C3Parameters D).contDiff_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j hz1 (if w then 1 else -1)
  have hneg : ContDiff ℝ ∞ (fun q : ℝ × ℝ => -q) := contDiff_id.neg
  exact ((infraredMomentumPower_contDiff a b).comp hneg).mul (h1.comp hneg)

private theorem hasCompactSupport_planeLineMultAtRatio (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (w : Bool) (a b : ℕ) : HasCompactSupport (planeLineMultAtRatio D z j w a b) := by
  have h1 := (packet7C3Parameters D).hasCompactSupport_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j z (if w then 1 else -1)
  have h2 := h1.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))
  exact h2.mul_left

/-- The entry of the plane covariance, with equal colours, in the reflected form. -/
private theorem nativeSquarePlanarPlacementCovarianceAtRatio_apply_of_eq
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ) (d e : Fin q → List (Fin 2))
    (i k : Fin q) (h : χ i = ψ k) :
    nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ u v d e i k =
      planeLineConst D (d i) (e k) *
        shellInverseFourierInterpolation
          (planeLineMultAtRatio D z j (χ i) ((d i).count 0 + (e k).count 0) ((d i).count 1 + (e k).count 1))
          ((packet7InitialRadius D / 2)⁻¹ • (u i - v k)) := by
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hm := (packet7C3Parameters D).contDiff_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j hz1 (if χ i then 1 else -1)
  have hmc := (packet7C3Parameters D).hasCompactSupport_shellMultiplier (packet7InitialRadius D)
    (packet7InitialRadius_pos D) j z (if χ i then 1 else -1)
  simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, ite_eq_left h, planeLineConst]
  rw [shellInverseFourierInterpolation_multiPartial hm hmc,
    shellInverseFourierInterpolation_comp_neg]
  have hx : -((packet7InitialRadius D / 2)⁻¹ • (v k - u i)) =
      (packet7InitialRadius D / 2)⁻¹ • (u i - v k) := by
    rw [← smul_neg, neg_sub]
  rw [hx]
  rfl

private theorem planeLineConst_mul_mult_eq_atRatio (D : AdaptedInfraredCutoffData) (z : ℂ)
    (j : ℕ) (w : Bool) (dl el : List (Fin 2)) (p : ReferenceSamplingPlane) :
    planeLineConst D dl el *
      planeLineMultAtRatio D z j w (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
        (planeSpectrumEquiv (packet7C3Parameters D) p) =
      planeWickSpectrumAtRatio D z j w dl el p := by
  have href : planeLineConst D dl el *
      planeLineMultAtRatio D z j w (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
        (planeSpectrumEquiv (packet7C3Parameters D) p) =
      (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) *
        ((((packet7InitialRadius D / 2 : ℝ) : ℂ)⁻¹) ^ (dl.length + el.length) *
          (-1 : ℂ) ^ el.length) *
        infraredMomentumPower (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
          (planeSpectrumEquiv (packet7C3Parameters D) p) *
        (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j z
          (if w then 1 else -1) (planeSpectrumEquiv (packet7C3Parameters D) p) := by
    have hab := list_count_fin_two dl
    have hab' := list_count_fin_two el
    have hpow : ∀ (a b : ℕ) (q : ℝ × ℝ), infraredMomentumPower a b (-q) =
        (-1 : ℂ) ^ (a + b) * infraredMomentumPower a b q := by
      intro a b q
      unfold infraredMomentumPower
      rw [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, Complex.ofReal_neg, mul_neg, mul_neg,
        neg_pow, neg_pow, pow_add]
      ring
    have hlen : (-1 : ℂ) ^ (dl.count 0 + el.count 0 + (dl.count 1 + el.count 1)) =
        (-1 : ℂ) ^ dl.length * (-1 : ℂ) ^ el.length := by
      rw [← pow_add]
      congr 1
      omega
    have hsq : ((-1 : ℂ) ^ dl.length) * ((-1 : ℂ) ^ dl.length) = 1 := by
      rw [← mul_pow]; simp
    unfold planeLineConst planeLineMultAtRatio
    rw [hpow, (packet7C3Parameters D).shellMultiplier_neg, hlen]
    calc _ = (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) *
            ((((packet7InitialRadius D / 2 : ℝ) : ℂ)⁻¹) ^ (dl.length + el.length)) *
            (((-1 : ℂ) ^ dl.length) * ((-1 : ℂ) ^ dl.length)) * (-1 : ℂ) ^ el.length *
            (infraredMomentumPower (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
              (planeSpectrumEquiv (packet7C3Parameters D) p) *
            (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j z
              (if w then 1 else -1) (planeSpectrumEquiv (packet7C3Parameters D) p)) := by ring
      _ = _ := by rw [hsq]; ring
  rw [href]
  unfold planeWickSpectrumAtRatio
  rw [planeDerivFactor_eq, planeDerivFactor_eq, map_neg]
  simp only [Prod.fst_neg, Prod.snd_neg]
  unfold infraredMomentumPower
  have e1 : dl.length = dl.count 0 + dl.count 1 := (list_count_fin_two dl).symm
  have e2 : el.length = el.count 0 + el.count 1 := (list_count_fin_two el).symm
  rw [e1, e2]
  generalize (planeSpectrumEquiv (packet7C3Parameters D) p).1 = a
  generalize (planeSpectrumEquiv (packet7C3Parameters D) p).2 = b
  generalize packet7InitialRadius D / 2 = s
  generalize dl.count 0 = x0
  generalize dl.count 1 = x1
  generalize el.count 0 = y0
  generalize el.count 1 = y1
  have hneg : ∀ (z : ℂ) (n : ℕ), (-z) ^ n = (-1) ^ n * z ^ n := fun z n => by
    rw [← neg_one_mul z, mul_pow]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, mul_neg]
  rw [hneg, hneg]
  simp only [mul_pow, pow_add]
  ring

/-- The routed spectrum is continuous throughout the guarded ratio disc. -/
theorem continuous_planeWickSpectrum_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1/2)
    (w : Bool) (dl el : List (Fin 2)) :
    Continuous (planeWickSpectrumAtRatio D z j w dl el) := by
  rw [← show (fun p => planeLineConst D dl el *
      planeLineMultAtRatio D z j w (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
        (planeSpectrumEquiv (packet7C3Parameters D) p)) = planeWickSpectrumAtRatio D z j w dl el from
    funext (planeLineConst_mul_mult_eq_atRatio D z j w dl el)]
  exact continuous_const.mul
    ((contDiff_planeLineMultAtRatio D z j hz w _ _).continuous.comp
      (planeSpectrumEquiv _).continuous)

/-- Differentiating and routing the lines preserves their compact momentum support. -/
theorem hasCompactSupport_planeWickSpectrum_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ)
    (w : Bool) (dl el : List (Fin 2)) :
    HasCompactSupport (planeWickSpectrumAtRatio D z j w dl el) := by
  rw [← show (fun p => planeLineConst D dl el *
      planeLineMultAtRatio D z j w (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)
        (planeSpectrumEquiv (packet7C3Parameters D) p)) = planeWickSpectrumAtRatio D z j w dl el from
    funext (planeLineConst_mul_mult_eq_atRatio D z j w dl el)]
  exact ((hasCompactSupport_planeLineMultAtRatio D z j w
    (dl.count 0 + el.count 0) (dl.count 1 + el.count 1)).comp_homeomorph
    (planeSpectrumEquiv (packet7C3Parameters D)).toHomeomorph).mul_left

private theorem planeLineMultAtRatio_neg (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ) (w : Bool) (a b : ℕ)
    (q : ℝ × ℝ) :
    planeLineMultAtRatio D z₀ j w a b (-q) = (-1 : ℂ) ^ (a + b + 1) * planeLineMultAtRatio D z₀ j w a b q := by
  have hpow : infraredMomentumPower a b (-q) = (-1 : ℂ) ^ (a + b) * infraredMomentumPower a b q := by
    unfold infraredMomentumPower
    rw [Prod.fst_neg, Prod.snd_neg, Complex.ofReal_neg, Complex.ofReal_neg, mul_neg, mul_neg,
      neg_pow, neg_pow, pow_add]
    ring
  unfold planeLineMultAtRatio
  simp only [neg_neg]
  rw [hpow, (packet7C3Parameters D).shellMultiplier_neg, pow_succ]
  have hs : ((-1 : ℂ) ^ (a + b)) * ((-1 : ℂ) ^ (a + b)) = 1 := by
    rw [← mul_pow]; simp
  linear_combination (-(infraredMomentumPower a b q *
    (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j (z₀)
      (if w = true then 1 else -1) q)) * hs

private theorem shellInverseFourierInterpolation_planeLineMultAtRatio_neg (D : AdaptedInfraredCutoffData) (z₀ : ℂ)
    (j : ℕ) (w : Bool) (a b : ℕ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation (planeLineMultAtRatio D z₀ j w a b) (-x) =
      (-1 : ℂ) ^ (a + b + 1) * shellInverseFourierInterpolation (planeLineMultAtRatio D z₀ j w a b) x := by
  have h := shellInverseFourierInterpolation_comp_neg (planeLineMultAtRatio D z₀ j w a b) (-x)
  rw [neg_neg] at h
  rw [h]
  have : (fun q => planeLineMultAtRatio D z₀ j w a b (-q)) =
      fun q => (-1 : ℂ) ^ (a + b + 1) * planeLineMultAtRatio D z₀ j w a b q := funext (planeLineMultAtRatio_neg D z₀ j w a b)
  rw [this, shellInverseFourierInterpolation_const_mul]

/-- Exchanging the roles of black and white transposes the covariance up to sign. -/
theorem planeCovariance_exchange_atRatio (D : AdaptedInfraredCutoffData) (z₀ : ℂ) (j : ℕ)
    (hz : ‖z₀‖ ≤ 1 / 2) {q : ℕ} (χ ψ : Fin q → Bool) (u v : Fin q → ℝ × ℝ)
    (d e : Fin q → List (Fin 2)) (i k : Fin q) :
    nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j ψ χ v u e d i k =
      -nativeSquarePlanarPlacementCovarianceAtRatio D z₀ j χ ψ u v d e k i := by
  by_cases h : ψ i = χ k
  · rw [nativeSquarePlanarPlacementCovarianceAtRatio_apply_of_eq D z₀ j hz ψ χ v u e d i k h,
      nativeSquarePlanarPlacementCovarianceAtRatio_apply_of_eq D z₀ j hz χ ψ u v d e k i h.symm]
    have hx : (packet7InitialRadius D / 2)⁻¹ • (u k - v i) =
        -((packet7InitialRadius D / 2)⁻¹ • (v i - u k)) := by
      rw [← smul_neg, neg_sub]
    rw [hx, ← h, shellInverseFourierInterpolation_planeLineMultAtRatio_neg]
    have hab := list_count_fin_two (d k)
    have hab' := list_count_fin_two (e i)
    have h0 : (d k).count 0 + (e i).count 0 = (e i).count 0 + (d k).count 0 := add_comm _ _
    have h1 : (d k).count 1 + (e i).count 1 = (e i).count 1 + (d k).count 1 := add_comm _ _
    rw [h0, h1]
    unfold planeLineConst
    have hlen : (-1 : ℂ) ^ ((e i).count 0 + (d k).count 0 + ((e i).count 1 + (d k).count 1) + 1) =
        -((-1 : ℂ) ^ (e i).length * (-1 : ℂ) ^ (d k).length) := by
      rw [show (e i).count 0 + (d k).count 0 + ((e i).count 1 + (d k).count 1) + 1 =
        ((e i).count 0 + (e i).count 1) + ((d k).count 0 + (d k).count 1) + 1 by ring, hab, hab',
        pow_succ, pow_add]
      ring
    rw [hlen]
    have hsq : ((-1 : ℂ) ^ (d k).length) * ((-1 : ℂ) ^ (d k).length) = 1 := by
      rw [← mul_pow]; simp
    rw [add_comm (e i).length (d k).length]
    generalize ((((packet7InitialRadius D / 2 : ℝ) : ℂ)⁻¹) ^ ((d k).length + (e i).length)) = s1
    generalize (-((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) = s2
    generalize shellInverseFourierInterpolation
      (planeLineMultAtRatio D z₀ j (ψ i) ((e i).count 0 + (d k).count 0) ((e i).count 1 + (d k).count 1))
      ((packet7InitialRadius D / 2)⁻¹ • (v i - u k)) = S
    linear_combination (-(s2 * s1 * (-1 : ℂ) ^ (e i).length * S)) * hsq
  · have h' : ¬ χ k = ψ i := fun h2 => h h2.symm
    simp only [nativeSquarePlanarPlacementCovarianceAtRatio, Matrix.of_apply, h, h',
      neg_zero, ite_false]

section Matchings

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The centered matching integrand factors into the oriented differentiated lines. -/
private theorem planeWickTerm_integrand_eq_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hflav : ∀ e, χ (σ e) = ψ e)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (y : PlacedBlocks f src)
    (Z : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ) :
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hconn
    let b (e : Fin q) := placedBlack pick y (σ e) - placedWhite pick y e
    Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ =
      (Equiv.Perm.sign σ : ℤ) *
        (Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (a u)
              (extendTranslation G.root Z u)) *
          ∏ e, (planeLineConst D (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e) *
            shellInverseFourierInterpolation
              (planeLineMultAtRatio D z j (χ (σ e))
                ((planeBlackDirs pick dirs (σ e)).count 0 + (planeWhiteDirs pick dirs e).count 0)
                ((planeBlackDirs pick dirs (σ e)).count 1 + (planeWhiteDirs pick dirs e).count 1))
              ((packet7InitialRadius D / 2)⁻¹ •
                (extendTranslation G.root Z (G.source e) - extendTranslation G.root Z (G.target e) +
                  b e)))) := by
  intro G b
  have hs := planeHalf_pos D
  unfold gaussianMomentCoefficient
  have hprod : (∏ e, nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
        (placedBlack pick (nativePositionVertexPlacement root y Z))
        (placedWhite pick (nativePositionVertexPlacement root y Z))
        (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs) (σ e) e) =
      ∏ e, (planeLineConst D (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e) *
        shellInverseFourierInterpolation
          (planeLineMultAtRatio D z j (χ (σ e))
            ((planeBlackDirs pick dirs (σ e)).count 0 + (planeWhiteDirs pick dirs e).count 0)
            ((planeBlackDirs pick dirs (σ e)).count 1 + (planeWhiteDirs pick dirs e).count 1))
          ((packet7InitialRadius D / 2)⁻¹ •
            (extendTranslation G.root Z (G.source e) - extendTranslation G.root Z (G.target e) +
              b e))) := by
    apply Finset.prod_congr rfl
    intro e _
    rw [nativeSquarePlanarPlacementCovarianceAtRatio_apply_of_eq D z j hz χ ψ _ _ (planeBlackDirs pick dirs)
      (planeWhiteDirs pick dirs) (σ e) e (hflav e)]
    congr 2
    have h1 : extendTranslation root Z (pick (.inl (σ e))).1 =
        extendTranslation root Z (G.source e) := by
      rw [hb (σ e)]; rfl
    have h2 : extendTranslation root Z (pick (.inr (.inl e))).1 =
        extendTranslation root Z (G.target e) := by
      rw [hw e]; rfl
    have h3 : placedBlack pick (nativePositionVertexPlacement root y Z) (σ e) =
        placedBlack pick y (σ e) + extendTranslation root Z (pick (.inl (σ e))).1 := rfl
    have h4 : placedWhite pick (nativePositionVertexPlacement root y Z) e =
        placedWhite pick y e + extendTranslation root Z (pick (.inr (.inl e))).1 := rfl
    rw [h3, h4, h1, h2]
    congr 1
    show (placedBlack pick y (σ e) + extendTranslation root Z (G.source e)) -
        (placedWhite pick y e + extendTranslation root Z (G.target e)) =
      extendTranslation root Z (G.source e) - extendTranslation root Z (G.target e) +
        (placedBlack pick y (σ e) - placedWhite pick y e)
    abel
  have hexp : (∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
        (extendTranslation root Z u)) = ∑ u, planeLinePairing (packet7C3Parameters D) hs (a u)
        (extendTranslation G.root Z u) := rfl
  rw [hprod, hexp]
  ring

/-- The integrand of the vertex translations of one connected colour-matched term is integrable. -/
theorem planeWickTerm_integrand_integrable_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (σ : Equiv.Perm (Fin q))
    (hconn : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hflav : ∀ e, χ (σ e) = ψ e)
    (a : Fin (r + 1) → ReferenceSamplingPlane) (y : PlacedBlocks f src) :
    Integrable (fun Z : {v : Fin (r + 1) // v ≠ root} → ℝ × ℝ =>
      Complex.exp (∑ u, planeLinePairing (packet7C3Parameters D) (planeHalf_pos D) (a u)
            (extendTranslation root Z u)) *
          gaussianMomentCoefficient
            (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ)
      (Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) := by
  have hs := planeHalf_pos D
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hconn
  let b (e : Fin q) := placedBlack pick y (σ e) - placedWhite pick y e
  let c : Fin q → ℂ := fun e =>
    planeLineConst D (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e)
  let M : Fin q → ℝ × ℝ → ℂ := fun e => planeLineMultAtRatio D z j (χ (σ e))
    ((planeBlackDirs pick dirs (σ e)).count 0 + (planeWhiteDirs pick dirs e).count 0)
    ((planeBlackDirs pick dirs (σ e)).count 1 + (planeWhiteDirs pick dirs e).count 1)
  have hM : ∀ e, ContDiff ℝ ∞ (M e) := fun e => contDiff_planeLineMultAtRatio D z j hz _ _ _
  have hMc : ∀ e, HasCompactSupport (M e) := fun e => hasCompactSupport_planeLineMultAtRatio D z j _ _ _
  have hint := planeCenterIntegrand_integrable (X := ReferenceSamplingPlane) G
    (planeLinePairing (packet7C3Parameters D) hs)
    (measurable_planeLinePairing' (packet7C3Parameters D) hs)
    (norm_exp_planeLinePairing (packet7C3Parameters D) hs) a b
    (fun e y => c e * shellInverseFourierInterpolation (M e) ((packet7InitialRadius D / 2)⁻¹ • y))
    (fun e => measurable_const.mul
      (continuous_planeLine (packet7C3Parameters D) hs (hM e) (hMc e)).measurable)
    (fun e => by
      obtain ⟨C, hC⟩ := planeLine_bounded (packet7C3Parameters D) hs (hM e) (hMc e)
      exact ⟨‖c e‖ * C, fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)⟩)
    (fun v => (integrable_planeLine (packet7C3Parameters D) hs (hM _) (hMc _)).const_mul _)
  refine (hint.const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr (ae_of_all _ fun Z => ?_)
  exact (planeWickTerm_integrand_eq_atRatio D z j hz A pick root hb hw χ ψ dirs σ hconn hflav a y Z).symm

/-- Integration over the relative vertex translations gives the signed routed
matching at the same incoming ratio, including the translation-area power. -/
theorem planeMatching_centerIntegral_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (hz : ‖z‖ ≤ 1 / 2)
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
            (nativeSquarePlanarPlacementCovarianceAtRatio D z j χ ψ
              (placedBlack pick (nativePositionVertexPlacement root y Z))
              (placedWhite pick (nativePositionVertexPlacement root y Z))
              (planeBlackDirs pick dirs) (planeWhiteDirs pick dirs)) σ
        ∂Measure.pi (fun _ => (volume : Measure (ℝ × ℝ)))) =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ∫ k, planeGenericRouted (packet7C3Parameters D) (planeHalf_pos D) pick
            (diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc)
            (retainedCharge (retainedVertex pick keepSource) κ) σ
            (fun e => planeWickSpectrumAtRatio D z j (χ (σ e))
              (planeBlackDirs pick dirs (σ e)) (planeWhiteDirs pick dirs e)) y k
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane))) := by
  let P := packet7C3Parameters D
  let hs := planeHalf_pos D
  let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
  let a := retainedCharge (retainedVertex pick keepSource) κ
  let b (e : Fin q) := placedBlack pick y (σ e) - placedWhite pick y e
  let dB (e : Fin q) := planeBlackDirs pick dirs (σ e)
  let dW (e : Fin q) := planeWhiteDirs pick dirs e
  let c (e : Fin q) := planeLineConst D (dB e) (dW e)
  let M (e : Fin q) := planeLineMultAtRatio D z j (χ (σ e))
    ((dB e).count 0 + (dW e).count 0) ((dB e).count 1 + (dW e).count 1)
  have h := planeLineCenterIntegral_eq_routed P hs G a b c M
    (fun e => contDiff_planeLineMultAtRatio D z j hz _ _ _)
    (fun e => hasCompactSupport_planeLineMultAtRatio D z j _ _ _)
  rw [integral_congr_ae (ae_of_all _ fun Z =>
    planeWickTerm_integrand_eq_atRatio D z j hz A pick root hb hw χ ψ dirs σ hc hflav a y Z),
    integral_const_mul]
  refine (congrArg (fun x : ℂ => ((Equiv.Perm.sign σ : ℤ) : ℂ) * x) h).trans ?_
  congr 3
  funext k
  let spec (e : Fin q) (p : ReferenceSamplingPlane) :=
    planeWickSpectrumAtRatio D z j (χ (σ e)) (dB e) (dW e) p
  have hsplit := prod_routed_split G a
    (fun e p => Complex.exp (planeLinePairing P hs p (b e)) * spec e p) k
  rw [Finset.prod_mul_distrib] at hsplit
  refine Eq.trans ?_ hsplit.symm
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [show c e.val * M e.val (planeSpectrumEquiv P (k e)) = spec e.val (k e) from
      planeLineConst_mul_mult_eq_atRatio D z j _ _ _ _]
  · refine Finset.prod_congr rfl fun v _ => ?_
    dsimp only
    rw [show c (G.parentLine v) * M (G.parentLine v)
        (planeSpectrumEquiv P (G.routeMomenta a k (G.parentLine v))) =
        spec (G.parentLine v) (G.routeMomenta a k (G.parentLine v)) from
      planeLineConst_mul_mult_eq_atRatio D z j _ _ _ _]

end Matchings

end TiltedIsing.Impl.Reference.Packet7R1
