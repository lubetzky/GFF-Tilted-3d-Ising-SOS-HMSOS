-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MultiscaleRecursion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Single-kernel localization estimates

The scalar Fourier estimates of §5.4.1 [`sec:infrared-scales`] are proved directly, without
published localization inputs or assumptions about later scales. The ordered
kernel and its Fourier transform are the carriers in `MultiscaleRecursion`.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The first-order phase gain, valid for every real phase (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredPhase_sub_one_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ≤ |u| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one]
  have h := Real.abs_sin_le_abs (x := u / 2)
  simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at *
  linarith

/-- Subtracting the actual linear Fourier jet gives the quadratic gain.
The absolute constant one suffices for the source's `C` (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredPhase_sub_one_sub_linear_le (u : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)‖ ≤ u ^ 2 := by
  let f : ℝ → ℂ := fun t =>
    Complex.exp (Complex.I * ((u * t : ℝ) : ℂ)) - 1 -
      Complex.I * ((u * t : ℝ) : ℂ)
  let f' : ℝ → ℂ := fun t =>
    (Complex.exp (Complex.I * ((u * t : ℝ) : ℂ)) - 1) *
      (Complex.I * (u : ℂ))
  have hd (t : ℝ) : HasDerivAt f (f' t) t := by
    have h := ((hasDerivAt_id t).const_mul u).ofReal_comp.const_mul Complex.I
    convert (h.cexp.sub_const 1).sub h using 1 <;>
      (try funext z) <;> simp [f, f', Pi.sub_apply] <;> ring
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) : ‖f' t‖ ≤ u ^ 2 := by
    have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2.le
    calc
      ‖f' t‖ = ‖Complex.exp (Complex.I * ((u * t : ℝ) : ℂ)) - 1‖ * |u| := by
        simp [f', norm_mul]
      _ ≤ |u * t| * |u| := mul_le_mul_of_nonneg_right
        (infraredPhase_sub_one_le _) (abs_nonneg _)
      _ ≤ |u| * |u| := by rw [abs_mul]; nlinarith [abs_nonneg u]
      _ = u ^ 2 := by rw [← sq_abs]; ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simpa [f] using h

/-- Cauchy–Schwarz in the manuscript's Euclidean momentum norm. -/
theorem infraredMomentumDot_abs_le (q u : ℝ × ℝ) :
    |sourceMomentumDot q u| ≤ momentumNorm q * momentumNorm u := by
  have hq : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := by
    unfold momentumNorm
    rw [Real.sq_sqrt (by positivity)]
  have hu : momentumNorm u ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
    unfold momentumNorm
    rw [Real.sq_sqrt (by positivity)]
  have hsq : sourceMomentumDot q u ^ 2 ≤
      momentumNorm q ^ 2 * momentumNorm u ^ 2 := by
    rw [hq, hu]
    dsimp [sourceMomentumDot]
    nlinarith [sq_nonneg (q.1 * u.2 - q.2 * u.1)]
  have hp := mul_nonneg (momentumNorm_nonneg q) (momentumNorm_nonneg u)
  have hp2 : (momentumNorm q * momentumNorm u) ^ 2 =
      momentumNorm q ^ 2 * momentumNorm u ^ 2 := by ring
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg
    (sourceMomentumDot q u + momentumNorm q * momentumNorm u),
    sq_nonneg (sourceMomentumDot q u - momentumNorm q * momentumNorm u)]

/-- Small external momenta control the total relative-position phase.
The anchored root contributes zero (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredOrderedPhase_abs_le {k : ℕ}
    (x : RGAnchoredPositionTuple k) (q : Fin (k + 1) → ℝ × ℝ)
    {s : ℝ} (hq : ∀ i, momentumNorm (q i) ≤ s) :
    |∑ i, sourceMomentumDot (q i) (rgIntegerDisplacement (x.1 i))| ≤
      s * rgAnchoredTupleLength x := by
  calc
    _ ≤ ∑ i, |sourceMomentumDot (q i) (rgIntegerDisplacement (x.1 i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, s * momentumNorm (rgIntegerDisplacement (x.1 i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact (infraredMomentumDot_abs_le _ _).trans
        (mul_le_mul_of_nonneg_right (hq i) (momentumNorm_nonneg _))
    _ = s * rgAnchoredTupleLength x := by
      simp [rgAnchoredTupleLength, rgIntegerDisplacement, Finset.mul_sum]

/-- The coefficientwise Fourier linear term. This is a proof ingredient,
not a replacement localization operator (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def infraredOrderedLinearTerm {k : ℕ}
    (q : Fin (k + 1) → ℝ × ℝ) (x : RGAnchoredPositionTuple k) : ℂ :=
  Complex.I * ((∑ i, sourceMomentumDot (q i)
    (rgIntegerDisplacement (x.1 i)) : ℝ) : ℂ)

/-- The source's quartic phase gain holds for every ordered tuple,
before any summation over coefficients or labels. -/
theorem infraredOrderedPhase_sub_one_le {k : ℕ}
    (x : RGAnchoredPositionTuple k) (q : Fin (k + 1) → ℝ × ℝ)
    {s : ℝ} (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖rgOrderedKernelFourierPhase q x - 1‖ ≤ s * rgAnchoredTupleLength x := by
  have h := infraredPhase_sub_one_le
    (∑ i, sourceMomentumDot (q i) (rgIntegerDisplacement (x.1 i)))
  have heq : rgOrderedKernelFourierPhase q x =
      Complex.exp (infraredOrderedLinearTerm q x) := by
    simp [rgOrderedKernelFourierPhase, infraredOrderedLinearTerm,
      rgIntegerDisplacement, Complex.ofReal_sum]
  rw [heq]
  exact h.trans (infraredOrderedPhase_abs_le x q hq)

/-- The source's quadratic phase gain holds for every ordered tuple,
subtracting the actual Taylor term `i ∑ qᵢ·xᵢ`. -/
theorem infraredOrderedPhase_sub_one_sub_linear_le {k : ℕ}
    (x : RGAnchoredPositionTuple k) (q : Fin (k + 1) → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x‖ ≤
      s ^ 2 * rgAnchoredTupleLength x ^ 2 := by
  have hlen : 0 ≤ rgAnchoredTupleLength x :=
    Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
  have hb := infraredOrderedPhase_abs_le x q hq
  have heq : rgOrderedKernelFourierPhase q x =
      Complex.exp (infraredOrderedLinearTerm q x) := by
    simp [rgOrderedKernelFourierPhase, infraredOrderedLinearTerm,
      rgIntegerDisplacement, Complex.ofReal_sum]
  rw [heq]
  exact (infraredPhase_sub_one_sub_linear_le _).trans (by
    simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hb 2)

/-- Absolute convergence and a first-order Fourier gain for a fixed ordered
kernel. This is the summation step in §5.4.1 [`sec:infrared-scales`]; it works in every
degree, in particular in degree four. -/
theorem infraredOrderedKernel_firstGain
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q i) ≤ s) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      W.coefficient (k + 1) α x.1 * (rgOrderedKernelFourierPhase q x - 1)) ∧
    ‖∑' x : RGAnchoredPositionTuple k,
      W.coefficient (k + 1) α x.1 * (rgOrderedKernelFourierPhase q x - 1)‖ ≤
      (∑' x : RGAnchoredPositionTuple k,
        ‖W.coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x)) * s := by
  let b := fun x : RGAnchoredPositionTuple k =>
    ‖W.coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) * s
  have hb : Summable b := by
    simpa [b, pow_one] using (W.moment_summable k α 1).mul_right s
  have hbound (x : RGAnchoredPositionTuple k) :
      ‖W.coefficient (k + 1) α x.1 * (rgOrderedKernelFourierPhase q x - 1)‖ ≤ b x := by
    rw [norm_mul]
    have hp := infraredOrderedPhase_sub_one_le x q hq
    have hlen : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
    calc
      _ ≤ ‖W.coefficient (k + 1) α x.1‖ * (s * rgAnchoredTupleLength x) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ ‖W.coefficient (k + 1) α x.1‖ * (s * (1 + rgAnchoredTupleLength x)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) hs) (norm_nonneg _)
      _ = b x := by dsimp [b]; ring
  have hn := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine ⟨hn.of_norm, ?_⟩
  calc
    _ ≤ ∑' x : RGAnchoredPositionTuple k,
        ‖W.coefficient (k + 1) α x.1 * (rgOrderedKernelFourierPhase q x - 1)‖ :=
      norm_tsum_le_tsum_norm hn
    _ ≤ ∑' x, b x := hn.tsum_le_tsum hbound hb
    _ = _ := by simp [b, tsum_mul_right]

/-- Absolute convergence and the second-order Fourier gain for a fixed
ordered kernel, after subtracting its actual constant and linear terms
(§5.4.1 [`sec:infrared-scales`]). No uniform later-scale moment estimate is assumed. -/
theorem infraredOrderedKernel_secondGain
    (W : RGTranslationInvariantOrderedKernel) (k : ℕ)
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q i) ≤ s) :
    Summable (fun x : RGAnchoredPositionTuple k =>
      W.coefficient (k + 1) α x.1 *
        (rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x)) ∧
    ‖∑' x : RGAnchoredPositionTuple k,
      W.coefficient (k + 1) α x.1 *
        (rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x)‖ ≤
      (∑' x : RGAnchoredPositionTuple k,
        ‖W.coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ 2) * s ^ 2 := by
  let b := fun x : RGAnchoredPositionTuple k =>
    ‖W.coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ 2 * s ^ 2
  have hb : Summable b := (W.moment_summable k α 2).mul_right (s ^ 2)
  have hbound (x : RGAnchoredPositionTuple k) :
      ‖W.coefficient (k + 1) α x.1 *
        (rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x)‖ ≤ b x := by
    rw [norm_mul]
    have hp := infraredOrderedPhase_sub_one_sub_linear_le x q hs hq
    have hlen : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
    have hl : rgAnchoredTupleLength x ^ 2 ≤ (1 + rgAnchoredTupleLength x) ^ 2 := by
      nlinarith
    calc
      _ ≤ ‖W.coefficient (k + 1) α x.1‖ * (s ^ 2 * rgAnchoredTupleLength x ^ 2) :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
      _ ≤ ‖W.coefficient (k + 1) α x.1‖ *
          (s ^ 2 * (1 + rgAnchoredTupleLength x) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hl (sq_nonneg s)) (norm_nonneg _)
      _ = b x := by dsimp [b]; ring
  have hn := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  refine ⟨hn.of_norm, ?_⟩
  calc
    _ ≤ ∑' x : RGAnchoredPositionTuple k,
        ‖W.coefficient (k + 1) α x.1 *
          (rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x)‖ :=
      norm_tsum_le_tsum_norm hn
    _ ≤ ∑' x, b x := hn.tsum_le_tsum hbound hb
    _ = _ := by simp [b, tsum_mul_right]

/-- A fixed label's moment is bounded by the source moment including the
finite sum over all color/flavor labels. -/
theorem infraredOrderedKernel_labelMoment_le
    (W : RGTranslationInvariantOrderedKernel) (k r : ℕ)
    (α : Fin (k + 1) → Fin 4) :
    (∑' x : RGAnchoredPositionTuple k,
      ‖W.coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) ^ r) ≤
      rgOrderedKernelSpatialMoment W k r := by
  unfold rgOrderedKernelSpatialMoment
  rw [tsum_fintype (f := fun β : Fin (k + 1) → Fin 4 =>
    ∑' x : RGAnchoredPositionTuple k,
      ‖W.coefficient (k + 1) β x.1‖ * (1 + rgAnchoredTupleLength x) ^ r)]
  apply Finset.single_le_sum _ (Finset.mem_univ α)
  intro β _
  exact tsum_nonneg fun x => by
    have hlen : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
    positivity

/-- The full source moment controls the quartic Fourier remainder. The
constant is absolute and independent of all later-scale moment estimates.
This is the quartic estimate of §5.4.1 [`sec:infrared-scales`]. -/
theorem infraredOrderedKernel_quarticGain
    (W : RGTranslationInvariantOrderedKernel)
    (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖rgOrderedKernelFourier W 3 α q -
      rgOrderedKernelFourier W 3 α (fun _ => (0, 0))‖ ≤
      rgOrderedKernelSpatialMoment W 3 1 * s := by
  have hc : Summable (fun x : RGAnchoredPositionTuple 3 => W.coefficient 4 α x.1) := by
    simpa [rgOrderedKernelFourierPhase, sourceMomentumDot] using
      rgOrderedKernelFourier_summable W 3 α (fun _ => (0, 0))
  have heq : rgOrderedKernelFourier W 3 α q -
      rgOrderedKernelFourier W 3 α (fun _ => (0, 0)) =
      ∑' x : RGAnchoredPositionTuple 3,
        W.coefficient 4 α x.1 * (rgOrderedKernelFourierPhase q x - 1) := by
    rw [rgOrderedKernelFourier_at_Fermi_eq_tsum, rgOrderedKernelFourier,
      ← (rgOrderedKernelFourier_summable W 3 α q).tsum_sub hc]
    apply tsum_congr
    intro x
    ring
  rw [heq]
  exact (infraredOrderedKernel_firstGain W 3 α q hs hq).2.trans
    (mul_le_mul_of_nonneg_right
      (by simpa using infraredOrderedKernel_labelMoment_le W 3 1 α) hs)

/-- The full source moment controls the quadratic Taylor-subtracted
amplitude, with the absolute constant one (§5.4.1 [`sec:infrared-scales`]). The full-momentum identification with the corrected multiplier is
`infraredLocalization_quadraticRemainder_eq` in `InfraredLocalizationOperator`. -/
theorem infraredOrderedKernel_quadraticGain
    (W : RGTranslationInvariantOrderedKernel)
    (α : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hq : ∀ i, momentumNorm (q i) ≤ s) :
    ‖∑' x : RGAnchoredPositionTuple 1,
      W.coefficient 2 α x.1 *
        (rgOrderedKernelFourierPhase q x - 1 - infraredOrderedLinearTerm q x)‖ ≤
      rgOrderedKernelSpatialMoment W 1 2 * s ^ 2 := by
  exact (infraredOrderedKernel_secondGain W 1 α q hs hq).2.trans
    (mul_le_mul_of_nonneg_right
      (infraredOrderedKernel_labelMoment_le W 1 2 α) (sq_nonneg s))

end TiltedIsing.Impl.RG
