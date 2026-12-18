-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceSmallTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceCoefficientLimit
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic

/-! # Cauchy estimates for constant-source coefficients -/

public section

namespace TiltedIsing.Impl.RG

/-- Iterated analytic derivatives of a polynomial at zero recover its
coefficients with the usual factorial normalization. -/
theorem referenceLattice_polynomial_iteratedDeriv_zero (p : Polynomial ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) 0 = (n.factorial : ℂ) * p.coeff n := by
  have h (n : ℕ) : iteratedDeriv n (fun z => p.eval z) =
      fun z => ((Polynomial.derivative^[n]) p).eval z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact Polynomial.deriv _
  rw [h]
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self, nsmul_eq_mul, Nat.cast_ofNat]

/-- Cauchy's coefficient estimate for a complex polynomial. -/
theorem referenceLattice_polynomial_coeff_cauchy (p : Polynomial ℂ) (n : ℕ)
    (R M : ℝ) (hR : 0 < R) (hM : ∀ z : ℂ, ‖z‖ = R → ‖p.eval z‖ ≤ M) :
    ‖p.coeff n‖ ≤ M / R ^ n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) n hR
    p.differentiable.diffContOnCl (fun z hz => hM z (by simpa [Metric.mem_sphere] using hz))
  rw [referenceLattice_polynomial_iteratedDeriv_zero, norm_mul, Complex.norm_natCast] at h
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have : (n.factorial : ℝ) * ‖p.coeff n‖ ≤ (n.factorial : ℝ) * (M / R ^ n) := by
    simpa [mul_div_assoc] using h
  exact le_of_mul_le_mul_left this hf

/-- Cauchy's bound for every coefficient, uniformly over a compact family of
unit-volume shapes and over ultraviolet cutoffs. -/
theorem referenceLatticeConstantSourcePolynomial_compact_coeff_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (n : ℕ) (R : ℝ), 0 < R →
      ‖(referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff n‖ ≤
        Real.exp (C * R ^ 2) / R ^ n := by
  obtain ⟨C, hC, hc⟩ := referenceLatticeConstantSourceFactor_compact_gaussian_bound χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N ω n R hR
  apply referenceLattice_polynomial_coeff_cauchy _ n R _ hR
  intro z hz
  rw [referenceLatticeConstantSourcePolynomial_eval,
    referenceLatticeCarrierChiralPartition_constantSource]
  simpa [hz] using hc B hBK hB N ω z

/-- The factorial-weighted product of the two chiral coefficients has a
uniform geometric bound. -/
theorem referenceLatticeConstantSourcePolynomial_compact_factorial_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N n : ℕ),
      (n.factorial : ℝ) *
        ‖(referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) true).coeff n‖ *
        ‖(referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) false).coeff n‖ ≤ D ^ n := by
  obtain ⟨C, hC, hc⟩ := referenceLatticeConstantSourcePolynomial_compact_coeff_bound χ K hK hdet hvol
  refine ⟨Real.exp (2 * C), Real.exp_pos _, ?_⟩
  intro B hBK hB N n
  by_cases hn : n = 0
  · subst n
    have h1 := hc B hBK hB N true 0 1 (by norm_num)
    have h2 := hc B hBK hB N false 0 1 (by norm_num)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at *
    have hzero : ∀ ω, (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff 0 = 1 := by
      intro ω
      simp [referenceLatticeConstantSourcePolynomial, Polynomial.coeff_zero_prod]
    simp [hzero]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let R : ℝ := Real.sqrt n
  have hR : 0 < R := Real.sqrt_pos.2 hnpos
  have hR2 : R ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have ha := hc B hBK hB N true n R hR
  have hb := hc B hBK hB N false n R hR
  have hx : 0 ≤ Real.exp (C * R ^ 2) / R ^ n := by positivity
  have hab := mul_le_mul ha hb (norm_nonneg _) hx
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hden : (R ^ n) ^ 2 = (n : ℝ) ^ n := by rw [← pow_mul, mul_comm n 2, pow_mul, hR2]
  have hdenpos : 0 < (n : ℝ) ^ n := pow_pos hnpos _
  calc
    _ ≤ (n.factorial : ℝ) * ((Real.exp (C * R ^ 2) / R ^ n) ^ 2) := by
      nlinarith [show (0 : ℝ) ≤ n.factorial by positivity]
    _ ≤ ((n : ℝ) ^ n) * ((Real.exp (C * R ^ 2) / R ^ n) ^ 2) :=
      mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
    _ = Real.exp (2 * C) ^ n := by
      rw [div_pow, hden, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      field_simp
      congr 1
      rw [hR2]
      ring

/-- The factorial bound survives ultraviolet removal, with the same constant
for every shape in the compact family. -/
theorem referenceLatticeConstantSourceLimit_compact_factorial_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0)
      (a : Bool → ℕ → ℂ),
      (∀ ω n, Filter.Tendsto (fun N : ℕ =>
        (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff n)
        Filter.atTop (nhds (a ω n))) → ∀ n,
      (n.factorial : ℝ) * ‖a true n‖ * ‖a false n‖ ≤ D ^ n := by
  obtain ⟨D, hD, hd⟩ := referenceLatticeConstantSourcePolynomial_compact_factorial_bound χ K hK hdet hvol
  refine ⟨D, hD, ?_⟩
  intro B hBK hB a ha n
  apply le_of_tendsto (((ha true n).norm.const_mul (n.factorial : ℝ)).mul (ha false n).norm)
  exact Filter.Eventually.of_forall (fun N => hd B hBK hB N n)

/-- The limiting harmonic series at unit scale has uniformly bounded
coefficients on a compact family of shapes. -/
theorem referenceLatticeHarmonicLimitSeries_compact_coeff_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0)
      (a : Bool → ℕ → ℂ),
      (∀ ω n, Filter.Tendsto (fun N : ℕ =>
        (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff n)
        Filter.atTop (nhds (a ω n))) → ∀ n,
      ‖PowerSeries.coeff n (referenceLatticeHarmonicLimitSeries a 1)‖ ≤ D ^ n := by
  obtain ⟨D, hD, hd⟩ := referenceLatticeConstantSourceLimit_compact_factorial_bound χ K hK hdet hvol
  refine ⟨D, hD, ?_⟩
  intro B hBK hB a ha n
  simpa [referenceLatticeHarmonicLimitSeries, norm_mul, Complex.norm_natCast] using
    hd B hBK hB a ha n

end TiltedIsing.Impl.RG
