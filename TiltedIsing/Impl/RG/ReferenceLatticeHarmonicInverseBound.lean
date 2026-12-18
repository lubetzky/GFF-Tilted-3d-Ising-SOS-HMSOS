-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceCauchy
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceCoefficientLimit
import Mathlib.Tactic

/-! # Geometric bounds for normalized harmonic series inverses -/

public section

open Classical
namespace TiltedIsing.Impl.RG

/-- A normalized power series with geometric coefficient bounds has an inverse
with a uniform geometric coefficient bound. -/
theorem referenceLattice_normalizedSeries_inv_coeff_bound
    (F : PowerSeries ℂ) (D : ℝ) (hD : 0 ≤ D)
    (h0 : PowerSeries.constantCoeff F = 1)
    (hF : ∀ n, ‖PowerSeries.coeff n F‖ ≤ D ^ n) (n : ℕ) :
    ‖PowerSeries.coeff n F⁻¹‖ ≤ (2 * D) ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h0]
    · rw [PowerSeries.coeff_inv, if_neg hn, h0]
      simp only [inv_one, neg_mul, one_mul, norm_neg]
      calc
        _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            if x.2 < n then D ^ x.1 * (2 * D) ^ x.2 else 0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
          intro x hx
          split_ifs with hlt
          · exact (norm_mul _ _).le.trans (mul_le_mul (hF _) (ih _ hlt)
              (norm_nonneg _) (pow_nonneg hD _))
          · simp
        _ = D ^ n * ∑ j ∈ Finset.range n, (2 : ℝ) ^ j := by
          rw [← Finset.Nat.sum_antidiagonal_swap]
          rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          rw [Finset.sum_range_succ]
          simp only [Prod.swap_prod_mk, Prod.fst, Prod.snd, lt_self_iff_false, if_false, add_zero]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hjn : j < n := Finset.mem_range.mp hj
          simp only [hjn, if_true, mul_pow]
          calc
            _ = (D ^ (n - j) * D ^ j) * 2 ^ j := by ring
            _ = D ^ n * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjn)]
        _ ≤ (2 * D) ^ n := by
          have hs : (∑ j ∈ Finset.range n, (2 : ℝ) ^ j) ≤ 2 ^ n := by
            have hg := geom_sum_mul (2 : ℝ) n
            norm_num at hg
            linarith
          calc
            _ ≤ D ^ n * 2 ^ n := mul_le_mul_of_nonneg_left hs (pow_nonneg hD _)
            _ = (2 * D) ^ n := by rw [mul_pow]; ring

/-- The logarithmic derivative inherits a geometric coefficient bound. -/
theorem referenceLattice_normalizedSeries_logDerivative_coeff_bound
    (F : PowerSeries ℂ) (D : ℝ) (hD : 0 ≤ D)
    (h0 : PowerSeries.constantCoeff F = 1)
    (hF : ∀ n, ‖PowerSeries.coeff n F‖ ≤ D ^ n) (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.derivative (R := ℂ) F * F⁻¹)‖ ≤
      D * (4 * D) ^ n := by
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, D * (2 * D) ^ n := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro x hx
      have hxsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hi : ((x.1 : ℝ) + 1) ≤ 2 ^ x.1 := by
        exact_mod_cast Nat.succ_le_of_lt x.1.lt_two_pow_self
      rw [PowerSeries.coeff_derivative, norm_mul, norm_mul]
      have hnorm : ‖((x.1 : ℂ) + 1)‖ = (x.1 : ℝ) + 1 := by
        rw [← Nat.cast_one, ← Nat.cast_add, Complex.norm_natCast]
        push_cast
        rfl
      rw [hnorm]
      calc
        _ ≤ (D ^ (x.1 + 1) * 2 ^ x.1) * (2 * D) ^ x.2 := by
          gcongr
          · exact hF _
          · exact referenceLattice_normalizedSeries_inv_coeff_bound F D hD h0 hF _
        _ = D * (2 * D) ^ n := by
          rw [pow_succ, mul_pow, mul_pow]
          calc
            _ = D * ((2 ^ x.1 * D ^ x.1) * (2 ^ x.2 * D ^ x.2)) := by ring
            _ = D * ((2 * D) ^ x.1 * (2 * D) ^ x.2) := by rw [mul_pow, mul_pow]
            _ = D * (2 * D) ^ n := by rw [← pow_add, hxsum, mul_pow]
          simp only [mul_pow]
    _ = (n + 1 : ℝ) * (D * (2 * D) ^ n) := by simp
    _ ≤ 2 ^ n * (D * (2 * D) ^ n) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hD (pow_nonneg (by positivity) _))
      exact_mod_cast Nat.succ_le_of_lt n.lt_two_pow_self
    _ = D * (4 * D) ^ n := by
      have hfour : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      simp only [mul_pow, hfour]
      ring

/-- The logarithmic derivative of the limiting unit-shape harmonic series
has a common geometric bound on a compact admissible family. -/
theorem referenceLatticeHarmonicLimitSeries_compact_logDerivative_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0)
      (a : Bool → ℕ → ℂ),
      (∀ ω n, Filter.Tendsto (fun N : ℕ =>
        (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ B hB N) ω).coeff n)
        Filter.atTop (nhds (a ω n))) → ∀ n,
      ‖PowerSeries.coeff n (PowerSeries.derivative (R := ℂ)
        (referenceLatticeHarmonicLimitSeries a 1) *
          (referenceLatticeHarmonicLimitSeries a 1)⁻¹)‖ ≤ C * c ^ n := by
  obtain ⟨D, hD, hb⟩ :=
    referenceLatticeHarmonicLimitSeries_compact_coeff_bound χ K hK hdet hvol
  refine ⟨D, 4 * D, hD, by positivity, ?_⟩
  intro B hBK hB a ha n
  have hzero : PowerSeries.constantCoeff (referenceLatticeHarmonicLimitSeries a 1) = 1 := by
    have ht := referenceLatticeHarmonicSeries_coeff_tendsto_of_chiral
      (fun N => referenceLatticeDatum χ B hB N) a 1 0 (fun ω => ha ω 0)
    have hone : Filter.Tendsto (fun N : ℕ => PowerSeries.coeff 0
        (referenceLatticeHarmonicSeries (referenceLatticeDatum χ B hB N) 1))
        Filter.atTop (nhds (1 : ℂ)) := by
      simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        referenceLatticeHarmonicSeries_constantCoeff] using
        (Filter.tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (1 : ℂ))
          Filter.atTop (nhds 1))
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      tendsto_nhds_unique ht hone
  exact referenceLattice_normalizedSeries_logDerivative_coeff_bound _ D hD.le hzero
    (hb B hBK hB a ha) n

/-- Scaling both chiral coefficients by the linear size cancels the area
in the factorial-paired harmonic series. -/
theorem referenceLatticeHarmonicLimitSeries_dilation
    (a : Bool → ℕ → ℂ) (s : ℂ) (hs : s ≠ 0) :
    referenceLatticeHarmonicLimitSeries (fun ω n => s ^ n * a ω n) (s ^ 2) =
      referenceLatticeHarmonicLimitSeries a 1 := by
  apply PowerSeries.ext
  intro n
  simp only [referenceLatticeHarmonicLimitSeries, PowerSeries.coeff_mk, one_pow, div_one]
  rw [show (s ^ 2) ^ n = s ^ n * s ^ n by simp [pow_two, mul_pow]]
  have hn : s ^ n ≠ 0 := pow_ne_zero _ hs
  field_simp

/-- At unit area, the zero-transfer limits have geometric bounds with
constants common to the compact shape family. -/
theorem referenceLatticePolarizedZeroTransfer_unitShape_uniform
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ S ∈ K, ∀ (hS : S.det ≠ 0)
      (v : (ℤ × ℤ) → ℂ), Summable (fun p => ‖v p‖) → v 0 = 1 →
      ∃ b : Bool → ℕ → ℂ, (∀ ω r, Filter.Tendsto (fun N =>
        referenceLatticePolarizedZeroTransfer (referenceLatticeDatum χ S hS N) v ω r)
          Filter.atTop (nhds (b ω r))) ∧ ∀ ω r, ‖b ω r‖ ≤ C * c ^ r := by
  obtain ⟨C, c, hC, hc, hb⟩ :=
    referenceLatticeHarmonicLimitSeries_compact_logDerivative_bound χ K hK hdet hvol
  refine ⟨C, c, hC, hc, ?_⟩
  intro S hSK hS v hv hv0
  have h : ∀ ω n, ∃ z : ℂ, Filter.Tendsto (fun N =>
      (referenceLatticeConstantSourcePolynomial (referenceLatticeDatum χ S hS N) ω).coeff n)
      Filter.atTop (nhds z) := fun ω n =>
    referenceLatticeConstantSourcePolynomial_coeff_tendsto χ S hS ω n
  choose A hA using h
  let b : Bool → ℕ → ℂ := fun _ r => PowerSeries.coeff r
    (PowerSeries.derivative (R := ℂ) (referenceLatticeHarmonicLimitSeries A 1) *
      (referenceLatticeHarmonicLimitSeries A 1)⁻¹)
  refine ⟨b, ?_, ?_⟩
  · intro ω r
    have ht := referenceLatticePolarizedZeroTransfer_tendsto_of_chiral χ K hK hdet hvol
      S hSK 1 (by norm_num) (by simpa using hS) ω r v hv hv0 A (by simpa using hA)
    simpa [b, hvol S hSK] using ht
  · intro ω r
    exact hb S hSK hS A hA r

end TiltedIsing.Impl.RG
