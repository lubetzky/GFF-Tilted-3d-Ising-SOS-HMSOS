-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAnalytic

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Infrared covariance kernels

The source statement is Lemma 5.18 [`lem:infrared-covariance`]. Its derivatives are those
of the continuous Fourier interpolation, while the covariance itself is sampled on `ℤ²`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped InnerProductSpace FourierTransform ContDiff

/-- The Euclidean momentum pairing used in the continuous Fourier interpolation. -/
def momentumPairing (q x : ℝ × ℝ) : ℝ := q.1 * x.1 + q.2 * x.2

/-- Continuous inverse Fourier interpolation with the source normalization and positive phase
(§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def shellInverseFourierInterpolation (m : ℝ × ℝ → ℂ)
    (x : ℝ × ℝ) : ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • ∫ q : ℝ × ℝ,
    m q * Complex.exp (Complex.I * ((momentumPairing q x : ℝ) : ℂ))
    ∂(volume.prod volume)

/-- Odd multipliers have odd inverse Fourier interpolation. This is the change of variables
`q ↦ -q` in the Fourier integral. -/
theorem shellInverseFourierInterpolation_odd_of_odd
    (m : ℝ × ℝ → ℂ)
    (hm : ∀ q, m (-q) = -m q)
    (x : ℝ × ℝ) :
    shellInverseFourierInterpolation m (-x) =
      -shellInverseFourierInterpolation m x := by
  unfold shellInverseFourierInterpolation
  have hchange :
      ∫ q : ℝ × ℝ,
          m q * Complex.exp (Complex.I * ((momentumPairing q (-x) : ℝ) : ℂ))
          ∂(volume.prod volume) =
        ∫ q : ℝ × ℝ,
          m (-q) * Complex.exp (Complex.I * ((momentumPairing (-q) (-x) : ℝ) : ℂ))
          ∂(volume.prod volume) := by
    simpa [momentumPairing] using
    (Measure.measurePreserving_neg (volume.prod volume)).integral_comp
      measurableEmbedding_neg
      (fun q : ℝ × ℝ => m (-q) *
        Complex.exp (Complex.I * ((momentumPairing (-q) (-x) : ℝ) : ℂ)))
  have hphase (q : ℝ × ℝ) : momentumPairing (-q) (-x) = momentumPairing q x := by
    simp [momentumPairing]
  calc
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ q : ℝ × ℝ,
          m q * Complex.exp (Complex.I * ((momentumPairing q (-x) : ℝ) : ℂ))
          ∂(volume.prod volume) =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ q : ℝ × ℝ,
          m (-q) * Complex.exp (Complex.I * ((momentumPairing (-q) (-x) : ℝ) : ℂ))
          ∂(volume.prod volume) := by
            rw [hchange]
    _ = -((((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ q : ℝ × ℝ,
          m q * Complex.exp (Complex.I * ((momentumPairing q x : ℝ) : ℂ))
          ∂(volume.prod volume)) := by
            simp_rw [hm, hphase]
            simp only [neg_mul]
            rw [integral_neg]
            simp only [smul_neg]

/-- The continuous bilinear Euclidean pairing on the product coordinates. The product norm in
Mathlib is the maximum norm, so the pairing has operator norm at most two. -/
noncomputable def momentumPairingCLM :
    (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ := by
  let f : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun v w => momentumPairing v w
  let B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ f
      (by intro x y z; simp [f, momentumPairing]; ring)
      (by intro c x y; simp [f, momentumPairing, smul_eq_mul]; ring)
      (by intro x y z; simp [f, momentumPairing]; ring)
      (by intro c x y; simp [f, momentumPairing, smul_eq_mul]; ring)
  refine B.mkContinuous₂ 2 ?_
  intro v w
  have hv₁ : |v.1| ≤ ‖v‖ := by
    calc
      |v.1| = ‖(ContinuousLinearMap.fst ℝ ℝ ℝ) v‖ := by rfl
      _ ≤ ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  have hv₂ : |v.2| ≤ ‖v‖ := by
    calc
      |v.2| = ‖(ContinuousLinearMap.snd ℝ ℝ ℝ) v‖ := by rfl
      _ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _)
      _ = ‖v‖ := one_mul _
  have hw₁ : |w.1| ≤ ‖w‖ := by
    calc
      |w.1| = ‖(ContinuousLinearMap.fst ℝ ℝ ℝ) w‖ := by rfl
      _ ≤ ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _)
      _ = ‖w‖ := one_mul _
  have hw₂ : |w.2| ≤ ‖w‖ := by
    calc
      |w.2| = ‖(ContinuousLinearMap.snd ℝ ℝ ℝ) w‖ := by rfl
      _ ≤ ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ) (norm_nonneg _)
      _ = ‖w‖ := one_mul _
  calc
    |f v w| ≤ |v.1 * w.1| + |v.2 * w.2| := by
      simp only [f, momentumPairing]
      exact abs_add_le _ _
    _ ≤ ‖v‖ * ‖w‖ + ‖v‖ * ‖w‖ := by
      apply add_le_add
      · calc
          |v.1 * w.1| = |v.1| * |w.1| := abs_mul _ _
          _ ≤ ‖v‖ * ‖w‖ := mul_le_mul hv₁ hw₁ (abs_nonneg _) (norm_nonneg _)
      · calc
          |v.2 * w.2| = |v.2| * |w.2| := abs_mul _ _
          _ ≤ ‖v‖ * ‖w‖ := mul_le_mul hv₂ hw₂ (abs_nonneg _) (norm_nonneg _)
    _ = 2 * ‖v‖ * ‖w‖ := by ring

/-- Directional repeated integration by parts for a smooth compactly supported Fourier symbol. -/
theorem fourierIteratedIntegrationByPartsBound
    (m : (ℝ × ℝ) → ℂ)
    (n : ℕ)
    (hm : ContDiff ℝ ∞ m)
    (hderiv : ∀ k : ℕ, Integrable (fun q => ‖iteratedFDeriv ℝ k m q‖)
      (volume : Measure (ℝ × ℝ)))
    (v w : ℝ × ℝ) :
    |(momentumPairingCLM v) w| ^ n *
        ‖iteratedFDeriv ℝ 0
          (VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
            (momentumPairingCLM).toLinearMap₁₂ m) w‖ ≤
      ‖v‖ ^ n * (2 * Real.pi * ‖momentumPairingCLM‖) ^ 0 * (2 * 0 + 2) ^ n *
        ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
          ∫ q : ℝ × ℝ,
            ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖ ∂(volume : Measure (ℝ × ℝ)) := by
  have hweighted : ∀ (k p : ℕ), (k : ℕ∞) ≤ 0 → (p : ℕ∞) ≤ ⊤ →
      Integrable (fun q : ℝ × ℝ => ‖q‖ ^ k * ‖iteratedFDeriv ℝ p m q‖)
        (volume : Measure (ℝ × ℝ)) := by
    intro k p hk _
    have hkn : k ≤ 0 := by exact_mod_cast hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkn
    subst k
    simpa using hderiv p
  simpa only [Nat.cast_zero] using
    (VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le
    (L := momentumPairingCLM) (μ := (volume : Measure (ℝ × ℝ)))
    (K := (0 : ℕ∞)) (N := ⊤) hm hweighted
    (le_rfl) (show (n : ℕ∞) ≤ ⊤ by exact le_top) v w)

/-- Optimize factorial-square moment bounds by choosing the number of integrations proportional
to the square root of distance. This is the scalar optimization step in the Gevrey-2 Fourier
decay estimate (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem gevreyTwo_moment_bound_decay
    (f : ℝ → ℂ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hmoment : ∀ x n, |x| ^ n * ‖f x‖ ≤
      A * B ^ n * (Nat.factorial n : ℝ) ^ 2) :
    ∀ x, ‖f x‖ ≤ 4 * A *
      Real.exp (-(Real.log 4 / 4) * Real.sqrt (|x| / B)) := by
  let c : ℝ := Real.log 4 / 4
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hexpLog : Real.exp (-Real.log 4) = (1 / 4 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hgeom : ∀ n : ℕ, (1 / 4 : ℝ) ^ n =
      Real.exp (-((n : ℝ) * Real.log 4)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, ← hexpLog, ← Real.exp_add, Nat.cast_succ]
      congr 1
      ring
  intro x
  let t : ℝ := |x| / B
  have ht_nonneg : 0 ≤ t := by
    dsimp [t]
    positivity
  by_cases hlarge : 16 ≤ t
  · let n : ℕ := ⌊Real.sqrt t / 2⌋₊
    have hsqrt4 : 4 ≤ Real.sqrt t := by
      exact (Real.le_sqrt (by norm_num) ht_nonneg).2 (by linarith)
    have hfloorlo : Real.sqrt t / 2 < (n : ℝ) + 1 := by
      dsimp [n]
      exact Nat.lt_floor_add_one _
    have hfloorhi : (n : ℝ) ≤ Real.sqrt t / 2 := by
      dsimp [n]
      exact Nat.floor_le (by positivity)
    have hnlo : Real.sqrt t / 4 ≤ (n : ℝ) := by
      nlinarith
    have hnhi : (n : ℝ) ≤ Real.sqrt t / 2 := hfloorhi
    have hnpos : 0 < (n : ℝ) := by
      linarith [hsqrt4]
    have hroot : (Real.sqrt t) ^ 2 = t := Real.sq_sqrt ht_nonneg
    have hx : 0 < |x| := by
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) hlarge
      dsimp [t] at htpos
      exact (div_pos_iff_of_pos_right hB).mp htpos
    have hnSq : (n : ℝ) ^ 2 ≤ t / 4 := by
      nlinarith [sq_nonneg ((n : ℝ) - Real.sqrt t / 2), hroot]
    have htarget : B * (n : ℝ) ^ 2 ≤ |x| / 4 := by
      have hmul := mul_le_mul_of_nonneg_left hnSq (le_of_lt hB)
      dsimp [t] at hmul
      field_simp [ne_of_gt hB] at hmul ⊢
      nlinarith
    have hratio : B * (n : ℝ) ^ 2 / |x| ≤ 1 / 4 := by
      rw [div_le_iff₀ hx]
      nlinarith [htarget]
    have hfac : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n := by
      exact_mod_cast Nat.factorial_le_pow n
    have hfac2 : (Nat.factorial n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * n) := by
      calc
        (Nat.factorial n : ℝ) ^ 2 ≤ ((n : ℝ) ^ n) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hfac 2
        _ = (n : ℝ) ^ (2 * n) := by rw [← pow_mul]; congr 1 <;> omega
    have hxpow : 0 < |x| ^ n := pow_pos hx n
    have hm := hmoment x n
    have hbound : ‖f x‖ ≤ A * B ^ n * (n : ℝ) ^ (2 * n) / |x| ^ n := by
      apply (le_div_iff₀ hxpow).2
      calc
        ‖f x‖ * |x| ^ n ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
          simpa [mul_comm] using hm
        _ ≤ A * B ^ n * (n : ℝ) ^ (2 * n) := by
          gcongr
    have hratioPow :
        A * B ^ n * (n : ℝ) ^ (2 * n) / |x| ^ n ≤ A * (1 / 4 : ℝ) ^ n := by
      have halgebra : A * B ^ n * (n : ℝ) ^ (2 * n) / |x| ^ n =
          A * (B * (n : ℝ) ^ 2 / |x|) ^ n := by
        calc
          A * B ^ n * (n : ℝ) ^ (2 * n) / |x| ^ n =
              A * B ^ n * ((n : ℝ) ^ 2) ^ n / |x| ^ n := by
                rw [pow_mul]
          _ = A * (B ^ n * ((n : ℝ) ^ 2) ^ n) / |x| ^ n := by ring
          _ = A * (B * (n : ℝ) ^ 2) ^ n / |x| ^ n := by
                rw [mul_pow]
          _ = A * ((B * (n : ℝ) ^ 2) ^ n / |x| ^ n) := by ring
          _ = A * (B * (n : ℝ) ^ 2 / |x|) ^ n := by rw [div_pow]
      rw [halgebra]
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ B * (n : ℝ) ^ 2 / |x|)
        hratio n
      exact mul_le_mul_of_nonneg_left hpow (le_of_lt hA)
    have hdecay : (1 / 4 : ℝ) ^ n ≤
        Real.exp (-c * Real.sqrt t) := by
      rw [hgeom]
      apply Real.exp_le_exp.mpr
      dsimp [c]
      have hmul := mul_le_mul_of_nonneg_right hnlo hlog.le
      nlinarith
    calc
      ‖f x‖ ≤ A * B ^ n * (n : ℝ) ^ (2 * n) / |x| ^ n := hbound
      _ ≤ A * (1 / 4 : ℝ) ^ n := hratioPow
      _ ≤ A * Real.exp (-c * Real.sqrt t) := by
        exact mul_le_mul_of_nonneg_left hdecay (le_of_lt hA)
      _ ≤ 4 * A * Real.exp (-c * Real.sqrt (|x| / B)) := by
        have hprod := mul_nonneg (le_of_lt hA) (Real.exp_pos (-c * Real.sqrt t)).le
        have hmul := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 4) hprod
        calc
          A * Real.exp (-c * Real.sqrt t) = 1 *
              (A * Real.exp (-c * Real.sqrt t)) := by ring
          _ ≤ 4 * (A * Real.exp (-c * Real.sqrt t)) := hmul
          _ = 4 * A * Real.exp (-c * Real.sqrt t) := by ring
          _ = 4 * A * Real.exp (-c * Real.sqrt (|x| / B)) := by
            simp only [t]
  · have hsmall : t < 16 := lt_of_not_ge hlarge
    have hzero := hmoment x 0
    have hnorm : ‖f x‖ ≤ A := by simpa using hzero
    have hsqrt4 : Real.sqrt t ≤ 4 :=
      (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
    have hexp : (1 / 4 : ℝ) ≤ Real.exp (-c * Real.sqrt t) := by
      rw [← hexpLog]
      apply Real.exp_le_exp.mpr
      dsimp [c]
      have hmul := mul_le_mul_of_nonneg_left hsqrt4 hlog.le
      nlinarith
    calc
      ‖f x‖ ≤ A := hnorm
      _ ≤ 4 * A * Real.exp (-c * Real.sqrt t) := by
        have hfactor : 1 ≤ 4 * Real.exp (-c * Real.sqrt t) := by
          nlinarith [hexp]
        calc
          A = 1 * A := by ring
          _ ≤ (4 * Real.exp (-c * Real.sqrt t)) * A :=
            mul_le_mul_of_nonneg_right hfactor (le_of_lt hA)
          _ = 4 * A * Real.exp (-c * Real.sqrt t) := by ring
      _ = 4 * A * Real.exp (-c * Real.sqrt (|x| / B)) := by
        simp only [t]

private theorem infrared_nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    calc
      n + 1 + 1 ≤ 2 * (n + 1) := by omega
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by rw [pow_succ]; ring

/-- Gevrey-2 bounds are closed under multiplication; the binomial Leibniz sum costs at most
four to the derivative order after `i! (n-i)! ≤ n!`. -/
theorem isGevreyTwo_mul {f g : ℝ × ℝ → ℂ}
    (hf : IsGevreyTwo f) (hg : IsGevreyTwo g) :
    IsGevreyTwo (fun q => f q * g q) := by
  rcases hf with ⟨hfSmooth, ⟨Cf, Rf, hCf, hRf, hfderiv⟩⟩
  rcases hg with ⟨hgSmooth, ⟨Cg, Rg, hCg, hRg, hgderiv⟩⟩
  let M : ℝ := max Rf Rg
  have hMpos : 0 < M := by
    dsimp [M]
    exact hRf.trans_le (le_max_left Rf Rg)
  let C : ℝ := Cf * Cg
  let R : ℝ := 4 * M
  have hC : 0 < C := mul_pos hCf hCg
  have hR : 0 < R := by dsimp [R]; positivity
  refine ⟨hfSmooth.mul hgSmooth, ⟨C, R, hC, hR, ?_⟩⟩
  intro n q
  have hLeibniz :
      ‖iteratedFDeriv ℝ n (fun y => f y * g y) q‖ ≤
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
            ‖iteratedFDeriv ℝ (n - i) g q‖ := by
    have hfN : ContDiff ℝ (n : ℕ∞ω) f := hfSmooth.of_le (by simp)
    have hgN : ContDiff ℝ (n : ℕ∞ω) g := hgSmooth.of_le (by simp)
    exact norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (f := f) (g := g)
      (N := (n : ℕ∞ω)) hfN hgN q (by simp)
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
        ‖iteratedFDeriv ℝ (n - i) g q‖ ≤
          C * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    intro i hi
    have hin : i ≤ n := by
      have := Finset.mem_range.mp hi
      omega
    have hfi := hfderiv i q
    have hgi := hgderiv (n - i) q
    have hRfi : Rf ^ i ≤ M ^ i :=
      pow_le_pow_left₀ hRf.le (le_max_left Rf Rg) i
    have hRgi : Rg ^ (n - i) ≤ M ^ (n - i) :=
      pow_le_pow_left₀ hRg.le (le_max_right Rf Rg) (n - i)
    have hfacNat : Nat.factorial i * Nat.factorial (n - i) ≤ Nat.factorial n := by
      have hdiv := Nat.factorial_mul_factorial_dvd_factorial_add i (n - i)
      rw [Nat.add_sub_of_le hin] at hdiv
      exact Nat.le_of_dvd (Nat.factorial_pos n) hdiv
    have hfacReal : (Nat.factorial i : ℝ) *
        (Nat.factorial (n - i) : ℝ) ≤ (Nat.factorial n : ℝ) := by
      exact_mod_cast hfacNat
    have hfacSq : (Nat.factorial i : ℝ) ^ 2 *
        (Nat.factorial (n - i) : ℝ) ^ 2 ≤ (Nat.factorial n : ℝ) ^ 2 := by
      calc
        (Nat.factorial i : ℝ) ^ 2 * (Nat.factorial (n - i) : ℝ) ^ 2 =
            ((Nat.factorial i : ℝ) * (Nat.factorial (n - i) : ℝ)) ^ 2 := by ring
        _ ≤ (Nat.factorial n : ℝ) ^ 2 := by
          exact pow_le_pow_left₀ (by positivity) hfacReal 2
    have hMpow : M ^ i * M ^ (n - i) = M ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hin]
    have hnormProd :
        ‖iteratedFDeriv ℝ i f q‖ * ‖iteratedFDeriv ℝ (n - i) g q‖ ≤
          Cf * Cg * M ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      calc
        _ ≤ (Cf * Rf ^ i * (Nat.factorial i : ℝ) ^ 2) *
              (Cg * Rg ^ (n - i) * (Nat.factorial (n - i) : ℝ) ^ 2) :=
          mul_le_mul hfi hgi (norm_nonneg _) (by positivity)
        _ ≤ (Cf * M ^ i * (Nat.factorial i : ℝ) ^ 2) *
              (Cg * M ^ (n - i) * (Nat.factorial (n - i) : ℝ) ^ 2) := by
          exact mul_le_mul
            (by gcongr)
            (by gcongr)
            (by positivity) (by positivity)
        _ = Cf * Cg * M ^ n *
              ((Nat.factorial i : ℝ) ^ 2 *
                (Nat.factorial (n - i) : ℝ) ^ 2) := by
          calc
            _ = Cf * Cg * (M ^ i * M ^ (n - i)) *
                  ((Nat.factorial i : ℝ) ^ 2 *
                    (Nat.factorial (n - i) : ℝ) ^ 2) := by ring
            _ = _ := by rw [hMpow]
        _ ≤ Cf * Cg * M ^ n * (Nat.factorial n : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_left hfacSq (by positivity)
    have hchoose : (n.choose i : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.choose_le_two_pow n i
    calc
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
          ‖iteratedFDeriv ℝ (n - i) g q‖ =
        (n.choose i : ℝ) *
          (‖iteratedFDeriv ℝ i f q‖ * ‖iteratedFDeriv ℝ (n - i) g q‖) := by ring
      _ ≤ (2 : ℝ) ^ n * (Cf * Cg * M ^ n * (Nat.factorial n : ℝ) ^ 2) :=
          mul_le_mul hchoose hnormProd (by positivity) (by positivity)
      _ = C * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
          dsimp [C]
          rw [mul_pow]
          ring
  have hsum := Finset.sum_le_sum hterm
  have hcount : ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast infrared_nat_succ_le_two_pow n
  have hfinal :
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f q‖ *
          ‖iteratedFDeriv ℝ (n - i) g q‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    calc
      _ ≤ ((n + 1 : ℕ) : ℝ) *
          (C * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) := by
            calc
              _ ≤ ∑ i ∈ Finset.range (n + 1),
                  C * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := hsum
              _ = _ := by simp [Finset.sum_const_zero]
      _ ≤ (2 : ℝ) ^ n * (C * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
            dsimp [R]
            have hpow : (2 : ℝ) ^ n * (2 * M) ^ n = (4 * M) ^ n := by
              calc
                (2 : ℝ) ^ n * (2 * M) ^ n = (2 * (2 * M)) ^ n := by
                  rw [← mul_pow]
                _ = (4 * M) ^ n := by congr 1 <;> ring
            calc
              (2 : ℝ) ^ n * (C * (2 * M) ^ n * (Nat.factorial n : ℝ) ^ 2) =
                  C * ((2 : ℝ) ^ n * (2 * M) ^ n) *
                    (Nat.factorial n : ℝ) ^ 2 := by ring
              _ = C * (4 * M) ^ n * (Nat.factorial n : ℝ) ^ 2 := by rw [hpow]
  exact hLeibniz.trans hfinal

/-- Gevrey-2 regularity is preserved by translations and a positive scalar dilation of the
momentum variables. -/
theorem isGevreyTwo_translate_scale {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (hf : IsGevreyTwo f) (p : ℝ × ℝ) (s : ℝ) (hs : 0 < s) :
    IsGevreyTwo (fun q => f (p + s • q)) := by
  rcases hf with ⟨hfSmooth, ⟨C, R, hC, hR, hbound⟩⟩
  let H : ℝ × ℝ → F := fun q => f (p + q)
  let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := s • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hshiftMap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => p + q) := by
    exact contDiff_const.add contDiff_id
  have hH : ContDiff ℝ ∞ H := by
    dsimp [H]
    exact hfSmooth.comp hshiftMap
  have hLnorm : ‖L‖ = s := by
    dsimp [L]
    rw [norm_smul]
    simp [abs_of_pos hs]
  let C' : ℝ := C
  let R' : ℝ := R * s
  have hC' : 0 < C' := hC
  have hR' : 0 < R' := by dsimp [R']; exact mul_pos hR hs
  refine ⟨?_, ⟨C', R', hC', hR', ?_⟩⟩
  · exact ContDiff.comp_continuousLinearMap (f := H) (g := L) hH
  · intro n q
    have hHn : ContDiff ℝ (n : ℕ∞ω) H := hH.of_le (by simp)
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right
      (f := H) (i := n) L hHn q (show (n : ℕ∞ω) ≤ (n : ℕ∞ω) by rfl)
    have hnormComp :
        ‖iteratedFDeriv ℝ n (H ∘ L) q‖ ≤
          ‖iteratedFDeriv ℝ n H (L q)‖ * ‖L‖ ^ n := by
      rw [hcomp]
      calc
        _ ≤ ‖iteratedFDeriv ℝ n H (L q)‖ *
            ∏ _i : Fin n, ‖L‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ = _ := by simp
    have hshift : iteratedFDeriv ℝ n H (L q) =
        iteratedFDeriv ℝ n f (p + L q) := by
      exact iteratedFDeriv_comp_add_left n p (L q)
    have hraw : ‖iteratedFDeriv ℝ n H (L q)‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      rw [hshift]
      exact hbound n (p + L q)
    have hnormD : ‖iteratedFDeriv ℝ n (H ∘ L) q‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2 * s ^ n := by
      calc
        _ ≤ ‖iteratedFDeriv ℝ n H (L q)‖ * ‖L‖ ^ n := hnormComp
        _ ≤ (C * R ^ n * (Nat.factorial n : ℝ) ^ 2) * ‖L‖ ^ n :=
          mul_le_mul_of_nonneg_right hraw (by positivity)
        _ = C * R ^ n * (Nat.factorial n : ℝ) ^ 2 * s ^ n := by rw [hLnorm]
    have hcompfun : H ∘ L = fun x => f (p + s • x) := by
      funext x
      simp [H, L]
    have hbound' : ‖iteratedFDeriv ℝ n (fun x => f (p + s • x)) q‖ ≤
        C * R ^ n * (Nat.factorial n : ℝ) ^ 2 * s ^ n := by
      rw [← hcompfun]
      exact hnormD
    calc
      ‖iteratedFDeriv ℝ n (fun x => f (p + s • x)) q‖ ≤
          C * R ^ n * (Nat.factorial n : ℝ) ^ 2 * s ^ n := hbound'
      _ = C' * R' ^ n * (Nat.factorial n : ℝ) ^ 2 := by
          dsimp [C', R']
          rw [mul_pow]
          ring

/-- The Gevrey-2 bounds are closed under addition, with the larger derivative radius. -/
theorem isGevreyTwo_add {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} (hf : IsGevreyTwo f) (hg : IsGevreyTwo g) :
    IsGevreyTwo (f + g) := by
  rcases hf with ⟨hfSmooth, ⟨Cf, Rf, hCf, hRf, hfderiv⟩⟩
  rcases hg with ⟨hgSmooth, ⟨Cg, Rg, hCg, hRg, hgderiv⟩⟩
  let R : ℝ := max Rf Rg
  let C : ℝ := Cf + Cg
  have hR : 0 < R := lt_of_lt_of_le hRf (le_max_left _ _)
  have hC : 0 < C := add_pos hCf hCg
  refine ⟨hfSmooth.add hgSmooth, ⟨C, R, hC, hR, ?_⟩⟩
  intro n q
  have hfN : ContDiff ℝ (n : ℕ∞ω) f := hfSmooth.of_le (by simp)
  have hgN : ContDiff ℝ (n : ℕ∞ω) g := hgSmooth.of_le (by simp)
  have hRfPow : Rf ^ n ≤ R ^ n := by
    dsimp [R]
    exact pow_le_pow_left₀ hRf.le (le_max_left Rf Rg) n
  have hRgPow : Rg ^ n ≤ R ^ n := by
    dsimp [R]
    exact pow_le_pow_left₀ hRg.le (le_max_right Rf Rg) n
  rw [iteratedFDeriv_add hfN hgN]
  calc
    ‖iteratedFDeriv ℝ n f q + iteratedFDeriv ℝ n g q‖ ≤
        ‖iteratedFDeriv ℝ n f q‖ + ‖iteratedFDeriv ℝ n g q‖ := norm_add_le _ _
    _ ≤ Cf * R ^ n * (Nat.factorial n : ℝ) ^ 2 +
          Cg * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        apply add_le_add
        · calc
            _ ≤ Cf * Rf ^ n * (Nat.factorial n : ℝ) ^ 2 := hfderiv n q
            _ ≤ Cf * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hRfPow hCf.le) (sq_nonneg _)
        · calc
            _ ≤ Cg * Rg ^ n * (Nat.factorial n : ℝ) ^ 2 := hgderiv n q
            _ ≤ Cg * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hRgPow hCg.le) (sq_nonneg _)
    _ = C * R ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        simp [C]
        ring

/-- Negation preserves the Gevrey-2 derivative bounds. -/
theorem isGevreyTwo_neg {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (hf : IsGevreyTwo f) : IsGevreyTwo (-f) := by
  rcases hf with ⟨hfSmooth, hdata⟩
  rcases hdata with ⟨C, R, hC, hR, hbound⟩
  refine ⟨hfSmooth.neg, ⟨C, R, hC, hR, ?_⟩⟩
  intro n q
  rw [iteratedFDeriv_neg_apply]
  simpa using hbound n q

/-- Subtraction follows from addition and negation. -/
theorem isGevreyTwo_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : ℝ × ℝ → F} (hf : IsGevreyTwo f) (hg : IsGevreyTwo g) :
    IsGevreyTwo (f - g) := by
  simpa [sub_eq_add_neg] using isGevreyTwo_add hf (isGevreyTwo_neg hg)

/-- A compactly supported Gevrey-2 symbol whose iterated derivatives have uniform `L¹`
factorial-square bounds has stretched-exponential Fourier decay. The support and fixed-ball
hypotheses are used when establishing `hderivL1`; the transform estimate itself only needs those
integrated derivative bounds (the proof of Lemma 5.18 [`lem:infrared-covariance`]). -/
theorem fourierIntegral_gevreyTwo_decay_of_integrated_derivatives
    (m : ℝ × ℝ → ℂ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hB1 : 1 ≤ B)
    (hm : ContDiff ℝ ∞ m)
    (hderiv : ∀ k : ℕ, Integrable (fun q => ‖iteratedFDeriv ℝ k m q‖)
      (volume : Measure (ℝ × ℝ)))
    (hderivL1 : ∀ k : ℕ,
      ∫ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k m q‖ ∂(volume : Measure (ℝ × ℝ)) ≤
        A * B ^ k * (Nat.factorial k : ℝ) ^ 2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ w : ℝ × ℝ,
        ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ m w‖ ≤
            C * A * Real.exp (-c * Real.sqrt (‖w‖ / (4 * B))) := by
  let F : (ℝ × ℝ) → ℂ :=
    VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂ m
  have hline : ∀ u : ℝ × ℝ, ‖u‖ = 1 →
      ∀ t n, |t| ^ n * ‖F (t • u)‖ ≤
        A * (4 * B) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
    intro u hu t n
    have hmax : max |u.1| |u.2| = 1 := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hu
    have hu₁ : |u.1| = 1 ∨ |u.2| = 1 := by
      by_cases h₁ : |u.1| = 1
      · exact Or.inl h₁
      · have h₁le : |u.1| ≤ |u.2| := by
          by_contra h
          have hlt : |u.2| < |u.1| := lt_of_not_ge h
          rw [max_eq_left_of_lt hlt] at hmax
          exact h₁ hmax
        right
        rw [max_eq_right h₁le] at hmax
        exact hmax
    let v : ℝ × ℝ := if |u.1| = 1 then (1, 0) else (0, 1)
    have hvnorm : ‖v‖ = 1 := by
      by_cases h₁ : |u.1| = 1 <;>
        simp [v, h₁, Prod.norm_def, Real.norm_eq_abs]
    have hpair : |momentumPairing v (t • u)| = |t| := by
      by_cases h₁ : |u.1| = 1
      · simp [v, h₁, momentumPairing, smul_eq_mul, abs_mul]
      · have h₂ : |u.2| = 1 := by
          rcases hu₁ with h | h
          · exact (h₁ h).elim
          · exact h
        simp [v, h₁, h₂, momentumPairing, smul_eq_mul, abs_mul]
    have hsum :
        ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
          ∫ q : ℝ × ℝ,
            ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
              ∂(volume : Measure (ℝ × ℝ)) ≤
          (2 ^ n : ℝ) * A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
      let S := Finset.range (0 + 1) ×ˢ Finset.range (n + 1)
      have hsum0 :
          ∑ p ∈ S,
            ∫ q : ℝ × ℝ,
              ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
                ∂(volume : Measure (ℝ × ℝ)) ≤
            ((n + 1 : ℕ) : ℝ) * A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        calc
          _ ≤ ∑ p ∈ S, A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro p hp
            rcases Finset.mem_product.mp hp with ⟨hp₁, hp₂⟩
            have hp₁ : p.1 = 0 := by simpa using hp₁
            have hp₂ : p.2 ≤ n := by
              have := Finset.mem_range.mp hp₂
              omega
            calc
              ∫ q : ℝ × ℝ, ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
                  ∂(volume : Measure (ℝ × ℝ)) =
                ∫ q : ℝ × ℝ, ‖iteratedFDeriv ℝ p.2 m q‖
                  ∂(volume : Measure (ℝ × ℝ)) := by simp [hp₁]
              _ ≤
                A * B ^ p.2 * (Nat.factorial p.2 : ℝ) ^ 2 := hderivL1 p.2
              _ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
                have hpow : B ^ p.2 ≤ B ^ n := by
                  exact pow_le_pow_right₀ hB1 hp₂
                have hfacNat : Nat.factorial p.2 ≤ Nat.factorial n :=
                  Nat.factorial_le hp₂
                have hfac : (Nat.factorial p.2 : ℝ) ^ 2 ≤
                    (Nat.factorial n : ℝ) ^ 2 := by
                  exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hfacNat 2)
                calc
                  A * B ^ p.2 * (Nat.factorial p.2 : ℝ) ^ 2 ≤
                      A * B ^ n * (Nat.factorial p.2 : ℝ) ^ 2 := by
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hpow (le_of_lt hA)) (sq_nonneg _)
                  _ ≤ A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
                    exact mul_le_mul_of_nonneg_left hfac
                      (mul_nonneg hA.le (pow_nonneg hB.le _))
          _ = S.card * (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) := by
            simp
          _ = ((n + 1 : ℕ) : ℝ) * A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
            simp [S]
            ring
      have hcount : ((n + 1 : ℕ) : ℝ) ≤ (2 ^ n : ℝ) := by
        exact_mod_cast infrared_nat_succ_le_two_pow n
      calc
        _ = ∑ p ∈ S,
              ∫ q : ℝ × ℝ,
                ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
                  ∂(volume : Measure (ℝ × ℝ)) := by rfl
        _ ≤ ((n + 1 : ℕ) : ℝ) * A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := hsum0
        _ ≤ (2 ^ n : ℝ) * A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
          calc
            _ = ((n + 1 : ℕ) : ℝ) *
                (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) := by ring
            _ ≤ (2 ^ n : ℝ) *
                (A * B ^ n * (Nat.factorial n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hcount (by positivity)
            _ = _ := by ring
    have hIBP := fourierIteratedIntegrationByPartsBound m n hm hderiv v (t • u)
    have hCLM : momentumPairingCLM v (t • u) = momentumPairing v (t • u) := rfl
    rw [hCLM, hpair] at hIBP
    have hIBP' : |t| ^ n * ‖F (t • u)‖ ≤
        ‖v‖ ^ n * (2 * Real.pi * ‖momentumPairingCLM‖) ^ 0 *
          (2 * 0 + 2) ^ n *
            ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
              ∫ q : ℝ × ℝ,
                ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
                  ∂(volume : Measure (ℝ × ℝ)) := by
      simpa [F] using hIBP
    have hscaled : |t| ^ n * ‖F (t • u)‖ ≤ 2 ^ n *
        (∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
          ∫ q : ℝ × ℝ,
            ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
              ∂(volume : Measure (ℝ × ℝ))) := by
      calc
        _ ≤ ‖v‖ ^ n * (2 * Real.pi * ‖momentumPairingCLM‖) ^ 0 *
            (2 * 0 + 2) ^ n *
              ∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
                ∫ q : ℝ × ℝ,
                  ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
            ∂(volume : Measure (ℝ × ℝ)) := hIBP'
        _ = 2 ^ n *
            (∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
              ∫ q : ℝ × ℝ,
                ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
                  ∂(volume : Measure (ℝ × ℝ)) : ℝ) := by
              simp [hvnorm]
    calc
      |t| ^ n * ‖F (t • u)‖ ≤ 2 ^ n *
          (∑ p ∈ Finset.range (0 + 1) ×ˢ Finset.range (n + 1),
            ∫ q : ℝ × ℝ,
              ‖q‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 m q‖
                ∂(volume : Measure (ℝ × ℝ)) : ℝ) := hscaled
      _ ≤ 2 ^ n * ((2 ^ n : ℝ) * A * B ^ n * (Nat.factorial n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = A * (4 * B) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
        have hprod : (2 : ℝ) ^ n * (2 : ℝ) ^ n * B ^ n = (4 * B) ^ n := by
          calc
            (2 : ℝ) ^ n * (2 : ℝ) ^ n * B ^ n =
                ((2 : ℝ) ^ n * (2 : ℝ) ^ n) * B ^ n := by ring
            _ = (2 * 2) ^ n * B ^ n := by rw [← mul_pow]
            _ = (2 * 2 * B) ^ n := by rw [← mul_pow]
            _ = (4 * B) ^ n := by norm_num
        calc
          2 ^ n * (2 ^ n * A * B ^ n * (Nat.factorial n : ℝ) ^ 2) =
              A * ((2 : ℝ) ^ n * (2 : ℝ) ^ n * B ^ n) *
                (Nat.factorial n : ℝ) ^ 2 := by ring
          _ = A * (4 * B) ^ n * (Nat.factorial n : ℝ) ^ 2 := by rw [hprod]
  let C : ℝ := 4
  let c : ℝ := Real.log 4 / 4
  have hC : 0 < C := by norm_num [C]
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  refine ⟨C, c, hC, hc, ?_⟩
  intro w
  let r : ℝ := ‖w‖
  have hr : 0 ≤ r := by positivity
  let u : ℝ × ℝ := if r = 0 then (1, 0) else (r⁻¹ • w)
  have hu : ‖u‖ = 1 := by
    by_cases hr0 : r = 0
    · simp [u, hr0, Prod.norm_def, Real.norm_eq_abs]
    · have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
      simp [u, hr0, r, norm_smul, abs_inv, abs_of_pos hrpos, hrpos]
  have hw : w = r • u := by
    by_cases hr0 : r = 0
    · have hw0 : w = 0 := norm_eq_zero.mp (by simpa [r, hr0] using hr0)
      simp [u, r, hr0, hw0]
    · simp [u, r, hr0, smul_smul, inv_mul_cancel₀ hr0]
  have hscalar := gevreyTwo_moment_bound_decay (fun t => F (t • u)) A (4 * B)
    hA (mul_pos (by norm_num) hB) (hline u hu)
  have hpoint := hscalar r
  have hFpoint : F w = F (r • u) := by rw [hw]
  have hnormpoint : ‖F w‖ ≤ C * A * Real.exp (-c * Real.sqrt (r / (4 * B))) := by
    simpa [C, c, hFpoint, abs_of_nonneg hr] using hpoint
  simpa [F, r] using hnormpoint

/-- The Fourier decay estimate follows directly from compact support and a Gevrey-2 supremum
bound. -/
theorem fourierIntegral_gevreyTwo_decay_of_compact_support
    (m : ℝ × ℝ → ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hsupport : ∀ q, m q ≠ 0 → ‖q‖ ≤ R) (hm : IsGevreyTwo m) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ w : ℝ × ℝ,
        ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ m w‖ ≤
            C * Real.exp (-c * Real.sqrt ‖w‖) := by
  rcases hm with ⟨hmSmooth, ⟨A, B, hA, hB, hderiv⟩⟩
  let K : Set (ℝ × ℝ) := tsupport m
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hScompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSclosed : IsClosed S := by
    dsimp [S]
    exact isClosed_Icc.prod isClosed_Icc
  have hsupportS : Function.support m ⊆ S := by
    intro q hq
    have hnorm := hsupport q (Function.mem_support.mp hq)
    have hmax : max |q.1| |q.2| ≤ R := by
      simpa [Prod.norm_def, Real.norm_eq_abs] using hnorm
    change q.1 ∈ Set.Icc (-R) R ∧ q.2 ∈ Set.Icc (-R) R
    have h1 := abs_le.mp ((le_max_left |q.1| |q.2|).trans hmax)
    have h2 := abs_le.mp ((le_max_right |q.1| |q.2|).trans hmax)
    exact ⟨h1, h2⟩
  have hKsubset : K ⊆ S := by
    dsimp [K, S]
    exact closure_minimal hsupportS hSclosed
  have hKcompact : IsCompact K := hScompact.of_isClosed_subset (isClosed_tsupport m) hKsubset
  have hKmeas : MeasurableSet K := hKcompact.isClosed.measurableSet
  have hKfinite : volume K < (⊤ : ENNReal) := hKcompact.measure_lt_top
  let V : ℝ := (volume K).toReal
  have hVnonneg : 0 ≤ V := by dsimp [V]; positivity
  let A' : ℝ := A * (V + 1)
  have hA' : 0 < A' := by dsimp [A']; positivity
  have hB' : 0 < B := hB
  have hB1 : 1 ≤ max B 1 := le_max_right _ _
  let B' : ℝ := max B 1
  have hBpos : 0 < B' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hB1
  have hderivInt : ∀ k : ℕ,
      Integrable (fun q => ‖iteratedFDeriv ℝ k m q‖)
        (volume : Measure (ℝ × ℝ)) := by
    intro k
    have hmk : ContDiff ℝ (k : ℕ∞) m := hmSmooth.of_le (by simp)
    have hc : Continuous fun q : ℝ × ℝ => iteratedFDeriv ℝ k m q :=
      hmk.continuous_iteratedFDeriv'
    have hsupp : Function.support
        (fun q : ℝ × ℝ => iteratedFDeriv ℝ k m q) ⊆ S := by
      calc
        Function.support (fun q : ℝ × ℝ => iteratedFDeriv ℝ k m q) ⊆ tsupport m :=
          support_iteratedFDeriv_subset (𝕜 := ℝ) k
        _ = K := rfl
        _ ⊆ S := hKsubset
    have hcs : HasCompactSupport fun q : ℝ × ℝ => iteratedFDeriv ℝ k m q :=
      HasCompactSupport.of_support_subset_isCompact hScompact hsupp
    exact (hc.norm).integrable_of_hasCompactSupport hcs.norm
  have hderivL1 : ∀ k : ℕ,
      ∫ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k m q‖
        ∂(volume : Measure (ℝ × ℝ)) ≤
          A' * B' ^ k * (Nat.factorial k : ℝ) ^ 2 := by
    intro k
    let G : ℝ × ℝ → ℝ := fun q => ‖iteratedFDeriv ℝ k m q‖
    let H : ℝ × ℝ → ℝ := K.indicator (fun _ => A * B ^ k *
      (Nat.factorial k : ℝ) ^ 2)
    have hGint : Integrable G (volume : Measure (ℝ × ℝ)) := hderivInt k
    have hHint : Integrable H (volume : Measure (ℝ × ℝ)) := by
      have hconst : IntegrableOn (fun _ : ℝ × ℝ =>
          A * B ^ k * (Nat.factorial k : ℝ) ^ 2) K volume :=
        integrableOn_const (lt_top_iff_ne_top.mp hKfinite)
      exact hconst.integrable_indicator hKmeas
    have hGH : G ≤ᵐ[volume] H := by
      filter_upwards with q
      by_cases hq : q ∈ K
      · change ‖iteratedFDeriv ℝ k m q‖ ≤
          K.indicator (fun _ => A * B ^ k * (Nat.factorial k : ℝ) ^ 2) q
        rw [Set.indicator_of_mem hq]
        exact hderiv k q
      · have hz : iteratedFDeriv ℝ k m q = 0 := by
          by_contra hn
          have hdmem : q ∈ tsupport m :=
            (support_iteratedFDeriv_subset (𝕜 := ℝ) k) (Function.mem_support.mpr hn)
          apply hq
          simpa [K] using hdmem
        simp [G, H, Set.indicator_of_notMem hq, hz]
    have hmono := integral_mono_ae hGint hHint hGH
    have hI : (∫ q, H q ∂(volume : Measure (ℝ × ℝ))) =
        (A * B ^ k * (Nat.factorial k : ℝ) ^ 2) * V := by
      rw [show H = K.indicator (fun _ =>
          A * B ^ k * (Nat.factorial k : ℝ) ^ 2) by rfl]
      rw [integral_indicator_const _ hKmeas]
      change (volume K).toReal *
          (A * B ^ k * (Nat.factorial k : ℝ) ^ 2) = _
      simp [V]
      ring
    rw [hI] at hmono
    have hVle : V ≤ V + 1 := by linarith
    have hAB : (A * B ^ k * (Nat.factorial k : ℝ) ^ 2) * V ≤
        A' * B' ^ k * (Nat.factorial k : ℝ) ^ 2 := by
      dsimp [A', B']
      have hpow : B ^ k ≤ (max B 1) ^ k := by
        exact pow_le_pow_left₀ hB.le (le_max_left _ _) k
      have hbase : A * B ^ k ≤ A * (max B 1) ^ k :=
        mul_le_mul_of_nonneg_left hpow hA.le
      have hfact : 0 ≤ (Nat.factorial k : ℝ) ^ 2 := sq_nonneg _
      have hpowpos : 0 ≤ (max B 1) ^ k := by positivity
      calc
        (A * B ^ k * (Nat.factorial k : ℝ) ^ 2) * V ≤
            (A * (max B 1) ^ k * (Nat.factorial k : ℝ) ^ 2) * V :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbase hfact) hVnonneg
        _ ≤ (A * (max B 1) ^ k * (Nat.factorial k : ℝ) ^ 2) * (V + 1) :=
          mul_le_mul_of_nonneg_left hVle
            (mul_nonneg (mul_nonneg hA.le hpowpos) hfact)
        _ = A' * B' ^ k * (Nat.factorial k : ℝ) ^ 2 := by
          simp [A', B']
          ring
    calc
      ∫ q : ℝ × ℝ, ‖iteratedFDeriv ℝ k m q‖ ∂(volume : Measure (ℝ × ℝ))
          ≤ (A * B ^ k * (Nat.factorial k : ℝ) ^ 2) * V := hmono
      _ ≤ A' * B' ^ k * (Nat.factorial k : ℝ) ^ 2 := hAB
  obtain ⟨C₀, c₀, hC₀, hc₀, hdecay⟩ :=
    fourierIntegral_gevreyTwo_decay_of_integrated_derivatives
      m A' B' hA' hBpos hB1 hmSmooth hderivInt hderivL1
  refine ⟨C₀ * A', c₀ / Real.sqrt (4 * B'), mul_pos hC₀ hA', ?_, ?_⟩
  · exact div_pos hc₀ (Real.sqrt_pos.2 (by positivity))
  · intro w
    have h := hdecay w
    have hsqrt : Real.sqrt (‖w‖ / (4 * B')) =
        Real.sqrt ‖w‖ / Real.sqrt (4 * B') := by
      rw [Real.sqrt_div (by positivity)]
    rw [hsqrt] at h
    convert h using 1 <;> field_simp <;> ring

/-- Evaluation of the continuous coordinate pairing. -/
theorem momentumPairingCLM_apply (v w : ℝ × ℝ) :
    momentumPairingCLM v w = momentumPairing v w := by
  rfl

/-- The source's positive-phase inverse transform is the standard Fourier integral evaluated at
(-x/(2pi)), with the source normalization (§5.4.1 [`sec:infrared-scales`]). -/
theorem shellInverseFourierInterpolation_eq_scaledFourierIntegral
    (m : ℝ × ℝ → ℂ) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation m x =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
          momentumPairingCLM.toLinearMap₁₂ m
          (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) := by
  let w : ℝ × ℝ := (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))
  have hphase (q : ℝ × ℝ) :
      𝐞 (-((momentumPairingCLM q) w)) =
        Complex.exp (Complex.I * ((momentumPairing q x : ℝ) : ℂ)) := by
    rw [momentumPairingCLM_apply, Real.fourierChar_apply]
    congr 1
    have harg :
        2 * Real.pi * (-(momentumPairing q w)) = momentumPairing q x := by
      dsimp [w]
      simp [momentumPairing]
      field_simp [Real.pi_ne_zero]
      ring
    have hargC :
        ((2 * Real.pi * (-(momentumPairing q w)) : ℝ) : ℂ) =
          (momentumPairing q x : ℝ) := by
      exact_mod_cast harg
    rw [hargC]
    ring
  unfold shellInverseFourierInterpolation
  change (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ q : ℝ × ℝ,
        m q * Complex.exp (Complex.I * ((momentumPairing q x : ℝ) : ℂ))
          ∂(volume.prod volume) =
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂ m w
  apply congrArg (fun z : ℂ => (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • z)
  rw [VectorFourier.fourierIntegral]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Circle.smul_def, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]
  rw [hphase q]
  ring

end TiltedIsing.Impl.RG

