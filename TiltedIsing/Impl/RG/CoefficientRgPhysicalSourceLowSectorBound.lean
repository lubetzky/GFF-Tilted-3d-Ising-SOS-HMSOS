-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLowPairing
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import TiltedIsing.Impl.RG.JetKernelLowFormFourier
import Mathlib.Tactic

/-! # The retained Fourier bound on a low-field label sector -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- Within one retained label sector the test measures are common across all
internal labels and derivatives. A bound on the sum of weighted Fourier
coefficients at each momentum therefore bounds the actual sector pairing.
Only the undifferentiated spectral masses of the low fields enter the
estimate (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedLowSector_norm_le_of_fourierBound
    {X I : Type*} [Countable X] [Fintype I] {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R n) (label : Fin n → Fin 4)
    (order : I → Fin n → JetMultiIndex) (y : X → Fin n → ℤ × ℤ)
    (F : I → X → ℂ) (hF : ∀ l, Summable fun x => ‖F l x‖) {B : ℝ}
    (hB : ∀ q : Fin n → ℂ, (∀ i, ‖q i‖ ≤ R) →
      (∑ l, R ^ jetWordOrder (fun i => (label i, order l i)) *
        ‖∑' x, F l x * Complex.exp (Complex.I *
          (sourceRGRetainedTestAngle (fun i => ((label i, order l i), y x i)) q : ℂ))‖) ≤ B) :
    ‖∑ l, ∑' x, F l x * ∏ i, φ.jetValue i (label i, order l i) (y x i)‖ ≤
      B * ∏ i, ∫ q, ‖(φ i (label i)).density q‖ ∂(φ i (label i)).spectralMeasure := by
  classical
  let μi (i : Fin n) := (φ i (label i)).spectralMeasure
  let (i : Fin n) : IsFiniteMeasure (μi i) := (φ i (label i)).finite
  let μ := Measure.pi μi
  let a (l : I) (i : Fin n) : JetLeg := (label i, order l i)
  let D (q : Fin n → ℂ) := ∏ i, (φ i (label i)).density (q i)
  let J (l : I) (q : Fin n → ℂ) :=
    ∏ i, jetLegMultiplier (label i) (order l i) ((q i).re, (q i).im)
  let P (l : I) (x : X) (q : Fin n → ℂ) :=
    Complex.exp (Complex.I * (sourceRGRetainedTestAngle (fun i => (a l i, y x i)) q : ℂ))
  let A (l : I) (q : Fin n → ℂ) := ∑' x, F l x * P l x q
  let G (l : I) (q : Fin n → ℂ) := A l q * (J l q * D q)
  have hD : Integrable D μ := Integrable.fintype_prod
    (fun i => (φ i (label i)).density_integrable)
  have hdmass : (∫ q, ‖D q‖ ∂μ) =
      ∏ i, ∫ q, ‖(φ i (label i)).density q‖ ∂μi i := by
    simp only [D, norm_prod]
    exact integral_fintype_prod_eq_prod (μ := μi) (fun i q => ‖(φ i (label i)).density q‖)
  have hs : ∀ᵐ q ∂μ, ∀ i : Fin n, ‖q i‖ ≤ R := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval μi i).ae (φ i (label i)).support
  have hJ (l : I) (q : Fin n → ℂ) (hq : ∀ i, ‖q i‖ ≤ R) :
      ‖J l q‖ ≤ R ^ jetWordOrder (a l) := by
    unfold J jetWordOrder
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    apply jetLegMultiplier_norm_le_of_coordinates
    intro j
    fin_cases j
    · exact (Complex.abs_re_le_norm (q i)).trans (hq i)
    · exact (Complex.abs_im_le_norm (q i)).trans (hq i)
  have hG (l : I) : Integrable (G l) μ := by
    let E (q : Fin n → ℂ) := ∏ i, ((φ i (label i)).jet (order l i)).density (q i)
    have hE : Integrable E μ := by
      apply Integrable.fintype_prod
        (f := fun i : Fin n => ((φ i (label i)).jet (order l i)).density)
      intro i
      have h := ((φ i (label i)).jet (order l i)).density_integrable
      rwa [JetLowFunction.jet_spectralMeasure] at h
    have h : Integrable (fun q => ∑' x, F l x * (P l x q * E q)) μ := by
      refine jetKernel_relative_integrable (F l) (hF l) μ _ ?_ _ hE.norm ?_
      · intro x
        have hp : Continuous (P l x) := by
          unfold P sourceRGRetainedTestAngle
          fun_prop
        exact hp.aestronglyMeasurable.mul hE.aestronglyMeasurable
      · intro x
        exact Filter.Eventually.of_forall fun q => by
          simp [P, Complex.norm_exp_I_mul_ofReal]
    convert h using 1
    funext q
    have he : E q = J l q * D q := by
      simp only [E, J, D, JetLowFunction.jet_density, Finset.prod_mul_distrib]
    simp only [← mul_assoc, tsum_mul_right, he, G, A]
  have hEq (l : I) :
      (∑' x, F l x * ∏ i, φ.jetValue i (a l i) (y x i)) = ∫ q, G l q ∂μ := by
    rw [sourceRGRetainedLowPairing_eq_integral_of_summable φ (a l) y (F l) (hF l)]
    apply integral_congr_ae
    filter_upwards with q
    simp only [G, J, D, A, P, a, JetLowFunction.jet_density, Finset.prod_mul_distrib]
  change ‖∑ l, ∑' x, F l x * ∏ i, φ.jetValue i (a l i) (y x i)‖ ≤ _
  simp_rw [hEq]
  have hsum : (∫ q, ∑ l, G l q ∂μ) = ∑ l, ∫ q, G l q ∂μ :=
    integral_finsetSum _ (fun l _ => hG l)
  rw [← hsum, ← hdmass, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hD.norm.const_mul B)
  filter_upwards [hs] with q hq
  calc
    ‖∑ l, G l q‖ ≤ ∑ l, ‖G l q‖ := norm_sum_le _ _
    _ ≤ ∑ l, (R ^ jetWordOrder (a l) * ‖A l q‖) * ‖D q‖ := by
      apply Finset.sum_le_sum
      intro l _
      simp only [G, norm_mul]
      calc
        _ ≤ ‖A l q‖ * (R ^ jetWordOrder (a l) * ‖D q‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hJ l q hq) (norm_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
    _ ≤ B * ‖D q‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hB q hq) (norm_nonneg _)

/-- The physical jet weights use the shell scale even when the Euclidean
Fourier test radius is larger. The radius conversion costs at most
`L ^ (2 * n)`, since each retained jet has order at most two
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRetainedLowSector_norm_le_of_scaledFourierBound
    {X I : Type*} [Countable X] [Fintype I] {R s L : ℝ} {n : ℕ}
    (hs : 0 ≤ s) (hL : 1 ≤ L) (hR : R ≤ L * s)
    (φ : JetLowFamily R n) (label : Fin n → Fin 4)
    (order : I → Fin n → JetMultiIndex) (y : X → Fin n → ℤ × ℤ)
    (F : I → X → ℂ) (hF : ∀ l, Summable fun x => ‖F l x‖) {B : ℝ}
    (hB : ∀ q : Fin n → ℂ, (∀ i, ‖q i‖ ≤ R) →
      (∑ l, s ^ jetWordOrder (fun i => (label i, order l i)) *
        ‖∑' x, F l x * Complex.exp (Complex.I *
          (sourceRGRetainedTestAngle (fun i => ((label i, order l i), y x i)) q : ℂ))‖) ≤ B) :
    ‖∑ l, ∑' x, F l x * ∏ i, φ.jetValue i (label i, order l i) (y x i)‖ ≤
      (L ^ (2 * n) * B) *
        ∏ i, ∫ q, ‖(φ i (label i)).density q‖ ∂(φ i (label i)).spectralMeasure := by
  apply sourceRGRetainedLowSector_norm_le_of_fourierBound φ label order y F hF
  intro q hq
  let a (l : I) (i : Fin n) : JetLeg := (label i, order l i)
  let A (l : I) := ‖∑' x, F l x * Complex.exp (Complex.I *
    (sourceRGRetainedTestAngle (fun i => (a l i, y x i)) q : ℂ))‖
  change ∑ l, R ^ jetWordOrder (a l) * A l ≤ _
  have hterm (l : I) : R ^ jetWordOrder (a l) ≤ L ^ (2 * n) * s ^ jetWordOrder (a l) := by
    by_cases hn : n = 0
    · subst n
      simp [jetWordOrder]
    have hpos : 0 ≤ R :=
      (norm_nonneg (q ⟨0, Nat.pos_of_ne_zero hn⟩)).trans (hq ⟨0, Nat.pos_of_ne_zero hn⟩)
    have ho : jetWordOrder (a l) ≤ 2 * n := by
      unfold jetWordOrder
      calc
        _ ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun i _ => (order l i).property
        _ = 2 * n := by simp [Nat.mul_comm]
    calc
      _ ≤ (L * s) ^ jetWordOrder (a l) := pow_le_pow_left₀ hpos hR _
      _ = L ^ jetWordOrder (a l) * s ^ jetWordOrder (a l) := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL ho) (pow_nonneg hs _)
  calc
    _ ≤ ∑ l, (L ^ (2 * n) * s ^ jetWordOrder (a l)) * A l :=
      Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hterm l) (norm_nonneg _)
    _ = L ^ (2 * n) * ∑ l, s ^ jetWordOrder (a l) * A l := by
      simp only [Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hB q hq) (pow_nonneg (zero_le_one.trans hL) _)

end TiltedIsing.Impl.RG
