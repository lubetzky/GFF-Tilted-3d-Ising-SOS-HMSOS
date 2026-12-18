-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovariancePointwiseZero
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Uniform lattice sums of stretched exponentials

These estimates supply the two-dimensional counting factor `s⁻²` in
the proof of Lemma 5.18 [`lem:infrared-covariance`]. The source radius is Euclidean.
-/

public section
open MeasureTheory Set
namespace TiltedIsing.Impl.RG

/-- The one-dimensional stretched exponential is integrable on a half-line. -/
theorem infrared_exp_sqrt_integrable (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * Real.sqrt t)) (Ioi 0) := by
  simpa only [Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := 0)
      (by norm_num) (by norm_num) ha)

/-- Uniform one-dimensional sum at all positive scales bounded above by `S`. -/
theorem infrared_exp_sqrt_nat_sum (a S : ℝ) (ha : 0 < a) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ S →
      Summable (fun n : ℕ => Real.exp (-a * Real.sqrt (s * n))) ∧
      (∑' n : ℕ, Real.exp (-a * Real.sqrt (s * n))) ≤ C / s := by
  let I := ∫ t in Ioi (0 : ℝ), Real.exp (-a * Real.sqrt t)
  have hI : 0 ≤ I := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨S + I, by positivity, ?_⟩
  intro s hs hsS
  let f := fun t : ℝ => Real.exp (-a * Real.sqrt (s * t))
  have hanti : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    apply Real.exp_le_exp.mpr
    have := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hxy hs.le)
    nlinarith
  have hint : IntegrableOn f (Ioi 0) := by
    have h := (infrared_exp_sqrt_integrable a ha)
    rwa [show (0 : ℝ) = s * 0 by ring,
      ← integrableOn_Ioi_comp_mul_left_iff _ _ hs] at h
  have hnon : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t := fun _ _ => (Real.exp_pos _).le
  have he : (∫ t in Ioi (0 : ℝ), f t) = s⁻¹ * I := by
    simpa [f, I] using integral_comp_mul_left_Ioi
      (fun t => Real.exp (-a * Real.sqrt t)) 0 hs
  refine ⟨hanti.summable_of_integrableOn_Ioi_zero hint hnon, ?_⟩
  have h := hanti.tsum_le_integral hint hnon
  rw [he] at h
  have hz : f 0 = 1 := by simp [f]
  rw [hz] at h
  change (∑' n : ℕ, f n) ≤ _
  calc
    _ ≤ 1 + s⁻¹ * I := h
    _ ≤ (S + I) / s := by rw [le_div_iff₀ hs]; field_simp; nlinarith

/-- Absolute values convert the one-sided integral test into a lattice bound. -/
theorem infrared_exp_sqrt_int_sum (a S : ℝ) (ha : 0 < a) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ S →
      Summable (fun n : ℤ => Real.exp (-a * Real.sqrt (s * |(n : ℝ)|))) ∧
      (∑' n : ℤ, Real.exp (-a * Real.sqrt (s * |(n : ℝ)|))) ≤ C / s := by
  obtain ⟨C, hC, hb⟩ := infrared_exp_sqrt_nat_sum a S ha hS
  refine ⟨2 * C, by positivity, ?_⟩
  intro s hs hsS
  obtain ⟨hsum, hbound⟩ := hb s hs hsS
  let f := fun n : ℤ => Real.exp (-a * Real.sqrt (s * |(n : ℝ)|))
  have hi : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨by simpa [f] using hsum, by simpa [f] using hsum⟩
  have hfn (n : ℕ) : f n = Real.exp (-a * Real.sqrt (s * (n : ℝ))) := by
    simp only [f, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hfneg (n : ℕ) : f (-(n + 1 : ℤ)) =
      Real.exp (-a * Real.sqrt (s * ((n : ℝ) + 1))) := by
    simp only [f, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  have hsucc : Summable (fun n : ℕ => f (-(n + 1 : ℤ))) := by
    simp_rw [hfneg]
    exact_mod_cast (summable_nat_add_iff 1).mpr hsum
  have hnatSum : Summable (fun n : ℕ => f n) := by simpa only [hfn] using hsum
  refine ⟨hi, ?_⟩
  have hn : (∑' n : ℕ, f (-(n + 1 : ℤ))) ≤ ∑' n : ℕ, f n := by
    apply hsucc.tsum_le_tsum _ hnatSum
    intro n
    rw [hfneg, hfn]
    apply Real.exp_le_exp.mpr
    have := Real.sqrt_le_sqrt (show s * (n : ℝ) ≤ s * (n + 1) by nlinarith)
    nlinarith
  rw [tsum_of_nat_of_neg_add_one hnatSum hsucc]
  have hnat : (∑' n : ℕ, f n) ≤ C / s := by simpa [f] using hbound
  change _ ≤ (2 * C) / s
  rw [mul_div_assoc]
  linarith

/-- The two-dimensional lattice counting factor for Euclidean stretched
exponential decay, uniformly down to arbitrarily small positive scales. -/
theorem infrared_exp_sqrt_lattice_sum (a S : ℝ) (ha : 0 < a) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ S →
      Summable (fun x : ℤ × ℤ => Real.exp
        (-a * Real.sqrt (s * momentumNorm (x.1, x.2)))) ∧
      (∑' x : ℤ × ℤ, Real.exp
        (-a * Real.sqrt (s * momentumNorm (x.1, x.2)))) ≤ C / s ^ 2 := by
  obtain ⟨C, hC, hb⟩ := infrared_exp_sqrt_int_sum (a / 2) S (by positivity) hS
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro s hs hsS
  obtain ⟨hsum, hbound⟩ := hb s hs hsS
  let f := fun n : ℤ => Real.exp (-(a / 2) * Real.sqrt (s * |(n : ℝ)|))
  have hprod : Summable (fun x : ℤ × ℤ => f x.1 * f x.2) :=
    hsum.mul_of_nonneg hsum (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hdom (x : ℤ × ℤ) : Real.exp
      (-a * Real.sqrt (s * momentumNorm (x.1, x.2))) ≤ f x.1 * f x.2 := by
    let q : ℝ × ℝ := (x.1, x.2)
    have hx : |(x.1 : ℝ)| ≤ momentumNorm q := by
      exact (show ‖q.1‖ ≤ ‖q‖ from norm_fst_le q).trans (momentumProductNorm_le q)
    have hy : |(x.2 : ℝ)| ≤ momentumNorm q := by
      exact (show ‖q.2‖ ≤ ‖q‖ from norm_snd_le q).trans (momentumProductNorm_le q)
    have hx' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx hs.le)
    have hy' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hy hs.le)
    dsimp [f]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    change -a * Real.sqrt (s * momentumNorm q) ≤ _
    nlinarith
  have ht := hprod.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hdom
  refine ⟨ht, ?_⟩
  calc
    _ ≤ ∑' x : ℤ × ℤ, f x.1 * f x.2 := ht.tsum_le_tsum hdom hprod
    _ = (∑' n, f n) ^ 2 := by rw [← hsum.tsum_mul_tsum hsum hprod, pow_two]
    _ ≤ (C / s) ^ 2 := by gcongr
    _ = C ^ 2 / s ^ 2 := by rw [div_pow]

/-- A pointwise decay estimate yields an absolutely summable weighted
kernel with the exact two-dimensional counting factor. -/
theorem infraredWeightedL1_le_of_decay (c S : ℝ) (hc : 0 < c) (hS : 0 < S) :
    ∃ K : ℝ, 0 < K ∧ ∀ s A : ℝ, 0 < s → s ≤ S → 0 ≤ A →
      ∀ f : ℤ × ℤ → ℂ,
      (∀ x, ‖f x‖ ≤ A * Real.exp
        (-c * Real.sqrt (s * momentumNorm (x.1, x.2)))) →
      Summable (fun x : ℤ × ℤ => Real.exp
        ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖f x‖) ∧
      infraredWeightedL1 s c f ≤ K * A / s ^ 2 := by
  obtain ⟨K, hK, hsum⟩ := infrared_exp_sqrt_lattice_sum (c / 2) S (by positivity) hS
  refine ⟨K, hK, ?_⟩
  intro s A hs hsS hA f hb
  obtain ⟨he, hbound⟩ := hsum s hs hsS
  have hmajor := he.mul_left A
  have hdom (x : ℤ × ℤ) : Real.exp
      ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) * ‖f x‖ ≤
      A * Real.exp (-(c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) := by
    calc
      _ ≤ Real.exp ((c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) *
          (A * Real.exp (-c * Real.sqrt (s * momentumNorm (x.1, x.2)))) := by gcongr; exact hb x
      _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hweighted := hmajor.of_nonneg_of_le (fun _ => by positivity) hdom
  refine ⟨hweighted, ?_⟩
  calc
    _ ≤ ∑' x : ℤ × ℤ, A * Real.exp
        (-(c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) :=
      hweighted.tsum_le_tsum hdom hmajor
    _ = A * ∑' x : ℤ × ℤ, Real.exp
        (-(c / 2) * Real.sqrt (s * momentumNorm (x.1, x.2))) := tsum_mul_left
    _ ≤ A * (K / s ^ 2) := mul_le_mul_of_nonneg_left hbound hA
    _ = K * A / s ^ 2 := by ring

/-- The source weighted ℓ¹ bound for the actual nonlinear shell at order
zero, including absolute summability of the defining series. -/
theorem shellCovariance_uniform_weightedL1_zero (D : InfraredShellData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor,
      Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) * ‖shellCovariance D j flavor x‖) ∧
      infraredWeightedL1 (infraredScale D j) c (shellCovariance D j flavor) ≤
        C / infraredScale D j := by
  obtain ⟨A, c, hA, hc, hb⟩ := shellCovarianceInterpolation_uniform_bound_zero D
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c D.dStar.1 hc D.dStar.property
  refine ⟨K * A, c, mul_pos hK hA, hc, ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have h := hw (infraredScale D j) (A * infraredScale D j) hs
    (infraredScale_le_dStar D j) (mul_nonneg hA.le hs.le) (shellCovariance D j flavor)
    (fun x => by simpa only [shellCovarianceInterpolation_at_lattice] using hb j flavor (x.1, x.2))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp

end TiltedIsing.Impl.RG
