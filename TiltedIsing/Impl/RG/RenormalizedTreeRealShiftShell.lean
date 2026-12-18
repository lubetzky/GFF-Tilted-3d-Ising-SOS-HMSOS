-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusGeometry
public import TiltedIsing.Impl.RG.RenormalizedTreeAnchorCoordinates
public import TiltedIsing.Impl.RG.ShortMemorySpatialInfiniteVertex
public import TiltedIsing.Impl.RG.ShortMemorySpatialMoments
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialDecay
import Mathlib.Tactic

/-!
# Real-offset shell sums for the coupled Taylor paths

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Localization differentiates the entire coupled spatial
block, so propagator arguments on a Taylor path need not be lattice
points. The estimates here sum the actual continuous interpolation over
any translated lattice. Constants precede every real translation, scale
and flavor; coordinate derivative orders are fixed before the constant.
The integer part of a translation is removed by a lattice bijection and
the fractional part is controlled by stretched-exponential decay. No
bound for a contracted vertex or tree amplitude is assumed here.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

private theorem realShift_momentum_add (x y : ℝ × ℝ) :
    momentumNorm (x + y) ≤ momentumNorm x + momentumNorm y := by
  have he (q : ℝ × ℝ) : momentumNorm q = ‖(⟨q.1, q.2⟩ : ℂ)‖ := by
    simp [momentumNorm, Complex.norm_def, Complex.normSq_apply, pow_two]
  rw [he, he, he]
  exact norm_add_le (⟨x.1, x.2⟩ : ℂ) (⟨y.1, y.2⟩ : ℂ)

private theorem realShift_fraction_norm (v : ℝ × ℝ) :
    momentumNorm (-(v - ((⌊v.1⌋ : ℝ), (⌊v.2⌋ : ℝ)))) ≤ 2 := by
  have hx := Int.floor_le v.1
  have hx' := Int.lt_floor_add_one v.1
  have hy := Int.floor_le v.2
  have hy' := Int.lt_floor_add_one v.2
  apply Real.sqrt_le_iff.mpr
  constructor
  · norm_num
  · change (- (v.1 - (⌊v.1⌋ : ℝ))) ^ 2 +
      (- (v.2 - (⌊v.2⌋ : ℝ))) ^ 2 ≤ (2 : ℝ) ^ 2
    nlinarith [sq_nonneg (v.1 - (⌊v.1⌋ : ℝ)),
      sq_nonneg (v.2 - (⌊v.2⌋ : ℝ))]

/-- Stretched-exponential lattice counting is uniform over arbitrary REAL
translations, including those depending on continuous Taylor parameters.
The exact two-dimensional factor is s⁻² (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedRealShift_decay_sum (c S : ℝ) (hc : 0 < c) (hS : 0 < S) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ), 0 < s → s ≤ S → ∀ v : ℝ × ℝ,
      Summable (fun x : ℤ × ℤ => Real.exp
        (-c * Real.sqrt (s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))) ∧
      (∑' x : ℤ × ℤ, Real.exp
        (-c * Real.sqrt (s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)))) ≤ C / s ^ 2 := by
  obtain ⟨K, hK, hsum⟩ := infrared_exp_sqrt_lattice_sum c S hc hS
  let A := Real.exp (c * Real.sqrt (2 * S))
  have hA : 0 < A := Real.exp_pos _
  refine ⟨A * K, mul_pos hA hK, ?_⟩
  intro s hs hsS v
  let z : ℤ × ℤ := (⌊v.1⌋, ⌊v.2⌋)
  let w : ℝ × ℝ := v - ((z.1 : ℝ), (z.2 : ℝ))
  let f := fun x : ℤ × ℤ => Real.exp
    (-c * Real.sqrt (s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + w)))
  have hpoint (x : ℤ × ℤ) : f x ≤ A * Real.exp
      (-c * Real.sqrt (s * momentumNorm ((x.1 : ℝ), (x.2 : ℝ)))) := by
    have ht : momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) ≤
        momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + w) + 2 := by
      have h := realShift_momentum_add (((x.1 : ℝ), (x.2 : ℝ)) + w) (-w)
      rw [add_neg_cancel_right] at h
      exact h.trans (add_le_add_right (realShift_fraction_norm v) _)
    have hroot : Real.sqrt (s * momentumNorm ((x.1 : ℝ), (x.2 : ℝ))) ≤
        Real.sqrt (s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + w)) +
          Real.sqrt (2 * S) := by
      calc
        _ ≤ Real.sqrt (s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + w) + 2 * S) :=
          Real.sqrt_le_sqrt (by nlinarith)
        _ ≤ _ := by
          have ht0 := mul_nonneg hs.le
            (momentumNorm_nonneg (((x.1 : ℝ), (x.2 : ℝ)) + w))
          have hS0 : 0 ≤ 2 * S := by positivity
          have h1 := Real.sq_sqrt ht0
          have h2 := Real.sq_sqrt hS0
          have h3 := Real.sq_sqrt (add_nonneg ht0 hS0)
          nlinarith [Real.sqrt_nonneg (s * momentumNorm
            (((x.1 : ℝ), (x.2 : ℝ)) + w)), Real.sqrt_nonneg (2 * S),
            Real.sqrt_nonneg (s * momentumNorm
              (((x.1 : ℝ), (x.2 : ℝ)) + w) + 2 * S)]
    dsimp only [f, A]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmajor := ((hsum s hs hsS).1).mul_left A
  have hf := hmajor.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hpoint
  have hb : (∑' x, f x) ≤ A * K / s ^ 2 := by
    calc
      _ ≤ ∑' x : ℤ × ℤ, A * Real.exp
          (-c * Real.sqrt (s * momentumNorm ((x.1 : ℝ), (x.2 : ℝ)))) :=
        hf.tsum_le_tsum hpoint hmajor
      _ = A * ∑' x : ℤ × ℤ, Real.exp
          (-c * Real.sqrt (s * momentumNorm ((x.1 : ℝ), (x.2 : ℝ)))) := tsum_mul_left
      _ ≤ A * (K / s ^ 2) := mul_le_mul_of_nonneg_left (hsum s hs hsS).2 hA.le
      _ = _ := by ring
  let e := Equiv.addRight z
  have heq (x : ℤ × ℤ) : f (e x) = Real.exp
      (-c * Real.sqrt (s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v))) := by
    have he : (((e x).1 : ℝ), ((e x).2 : ℝ)) + w =
        ((x.1 : ℝ), (x.2 : ℝ)) + v := by
      ext <;> simp [e, w]
    dsimp only [f]
    rw [he]
  refine ⟨?_, ?_⟩
  · have hh : Summable (fun x => f (e x)) := e.summable_iff.mpr hf
    simpa only [heq] using hh
  · simpa only [heq] using ((e.tsum_eq f).trans_le hb)

/-- A pointwise continuous decay bound gives uniformly translated lattice
moments for both localization orders. This is an individual propagator
estimate, before forest or field-selection summation (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedRealShift_moments_of_decay
    (c S : ℝ) (hc : 0 < c) (hS : 0 < S) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s A : ℝ), 0 < s → s ≤ S → 0 ≤ A →
      ∀ f : ℝ × ℝ → ℂ,
      (∀ y, ‖f y‖ ≤ A * Real.exp (-c * Real.sqrt (s * momentumNorm y))) →
      ∀ (v : ℝ × ℝ) (r : ℕ), r ≤ 2 →
      Summable (fun x : ℤ × ℤ =>
        ‖f (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
          (1 + s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)) ^ r) ∧
      (∑' x : ℤ × ℤ, ‖f (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
        (1 + s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)) ^ r) ≤ K * A / s ^ 2 := by
  obtain ⟨C, hC, hsums⟩ := renormalizedRealShift_decay_sum (c / 2) S (by positivity) hS
  obtain ⟨B, hB, hpoly⟩ := shortMemory_polynomial_le_stretched_exp (c / 2) (by positivity)
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  intro s A hs hsS hA f hf v r hr
  let row := fun x : ℤ × ℤ => ‖f (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
    (1 + s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)) ^ r
  have hp (x : ℤ × ℤ) : row x ≤ (B * A) * Real.exp
      (-(c / 2) * Real.sqrt (s * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v))) := by
    let y : ℝ × ℝ := ((x.1 : ℝ), (x.2 : ℝ)) + v
    have ht : 0 ≤ s * momentumNorm y := mul_nonneg hs.le (momentumNorm_nonneg _)
    have hw := (pow_le_pow_right₀ (by linarith : 1 ≤ 1 + s * momentumNorm y) hr).trans
      (hpoly _ ht)
    calc
      row x ≤ (A * Real.exp (-c * Real.sqrt (s * momentumNorm y))) *
          (B * Real.exp ((c / 2) * Real.sqrt (s * momentumNorm y))) :=
        mul_le_mul (hf y) hw (by positivity) (by positivity)
      _ = _ := by
        rw [mul_mul_mul_comm, ← Real.exp_add, mul_comm A B]
        congr 1
        congr 1
        ring
  have hmajor := ((hsums s hs hsS v).1).mul_left (B * A)
  have habs : Summable row := hmajor.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (pow_nonneg
    (by linarith [mul_nonneg hs.le (momentumNorm_nonneg
      (((x.1 : ℝ), (x.2 : ℝ)) + v))]) _)) hp
  refine ⟨habs, (habs.tsum_le_tsum hp hmajor).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ (B * A) * (C / s ^ 2) :=
      mul_le_mul_of_nonneg_left (hsums s hs hsS v).2 (mul_nonneg hB.le hA)
    _ = _ := by ring

/-- Every fixed spatial derivative of the ACTUAL shell has uniform ℓ¹
localization moments on every real translate of ℤ². The loss s⁻¹ and the
s^(a+b) derivative gain are explicit. In particular this bound applies on
all continuous Taylor paths in nested localization (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem renormalizedRealShift_shell_moments (D : InfraredShellData) (a b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j flavor (v : ℝ × ℝ) (r : ℕ), r ≤ 2 →
      Summable (fun x : ℤ × ℤ =>
        ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
          (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
        (1 + infraredScale D j * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)) ^ r) ∧
      (∑' x : ℤ × ℤ,
        ‖shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b)
          (((x.1 : ℝ), (x.2 : ℝ)) + v)‖ *
        (1 + infraredScale D j * momentumNorm (((x.1 : ℝ), (x.2 : ℝ)) + v)) ^ r) ≤
          C * infraredScale D j ^ (a + b) / infraredScale D j := by
  obtain ⟨A, c, hA, hc, hb⟩ := shellCovarianceInterpolation_uniform_bound_multiPartial D a b
  obtain ⟨K, hK, hsum⟩ := renormalizedRealShift_moments_of_decay c D.dStar.1 hc D.dStar.property
  refine ⟨K * A, mul_pos hK hA, ?_⟩
  intro j flavor v r hr
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have h := hsum (infraredScale D j) (A * infraredScale D j ^ (1 + (a + b))) hs
    (infraredScale_le_dStar D j) (by positivity)
    (shellMultiPartial (shellCovarianceInterpolation D j flavor) (a, b))
    (hb j flavor) v r hr
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [pow_add, pow_one]
  field_simp

end TiltedIsing.Impl.RG
