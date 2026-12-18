-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeHigherNumeratorTaylor
import TiltedIsing.Impl.RG.ReferenceLatticeWardRouteXAnalysis
import TiltedIsing.Impl.RG.SharpTwoEdgeWardZeroFree
import Mathlib.Tactic

/-! # Taylor passage for finite-cutoff connected quotients -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology PowerSeries
open scoped Polynomial

private theorem polynomial_absConv_hasSum (p : ℂ[X]) (z : ℂ) :
    PowerSeriesEval.AbsConv (p : ℂ⟦X⟧) z ∧
      HasSum (fun n => coeff n (p : ℂ⟦X⟧) * z ^ n) (p.eval z) := by
  have hdegree (n : ℕ) (hn : p.natDegree + 1 ≤ n) : coeff n (p : ℂ⟦X⟧) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have ha := PowerSeriesEval.absConv_of_coeff_eq_zero z _ hdegree
  refine ⟨ha, ?_⟩
  have htail (n : ℕ) (hn : n ∉ Finset.range (p.natDegree + 1)) :
      coeff n (p : ℂ⟦X⟧) * z ^ n = 0 := by
    rw [hdegree n (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)), zero_mul]
  have heval : (∑' n : ℕ, coeff n (p : ℂ⟦X⟧) * z ^ n) =
      ∑ n ∈ Finset.range (p.natDegree + 1), coeff n (p : ℂ⟦X⟧) * z ^ n :=
    tsum_eq_sum htail
  rw [p.eval_eq_sum_range, ← show (∑ n ∈ Finset.range (p.natDegree + 1), coeff n (p : ℂ⟦X⟧) * z ^ n) =
    ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n * z ^ n by simp only [Polynomial.coeff_coe],
    ← heval]
  exact ha.of_norm.hasSum

/-- Polynomial cutoff numerators and zero-free vacuum denominators can be
evaluated after taking the coefficientwise limit of the *connected* quotient.
A bound on a fixed circle and a lower bound on the vacuum suffice. -/
theorem referenceLatticePolynomialQuotient_tendsto_of_coeff
    (F W : ℕ → ℂ[X]) (b : ℕ → ℂ) {s R M δ : ℝ}
    (hs : 0 < s) (hsR : s < R) (hδ : 0 < δ)
    (hW0 : ∀ N, (W N).coeff 0 = 1)
    (hF : ∀ N z, ‖z‖ = s → ‖(F N).eval z‖ ≤ M)
    (hW : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ < R → δ ≤ ‖(W N).eval z‖)
    (hb : ∀ n, Tendsto (fun N => coeff n ((F N : ℂ⟦X⟧) * (W N : ℂ⟦X⟧)⁻¹))
      atTop (𝓝 (b n))) (g : ℂ) (hg : ‖g‖ < s) :
    Tendsto (fun N => (F N).eval g / (W N).eval g) atTop
      (𝓝 (∑' n, b n * g ^ n)) := by
  let c N : ℂ⟦X⟧ := (F N : ℂ⟦X⟧) * (W N : ℂ⟦X⟧)⁻¹
  obtain ⟨t, hst, htR⟩ := exists_between hsR
  have ht : 0 < t := hs.trans hst
  have hread : ∀ᶠ N in atTop, ∀ z : ℂ, ‖z‖ < R →
      PowerSeriesEval.AbsConv (c N) z ∧
      HasSum (fun n => coeff n (c N) * z ^ n) ((F N).eval z / (W N).eval z) := by
    filter_upwards [hW] with N hN z hz
    let p : ℂ⟦X⟧ := W N
    have h0 : constantCoeff p = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, show p = (W N : ℂ⟦X⟧) from rfl,
        Polynomial.coeff_coe, hW0]
    have hfin (n : ℕ) (hn : (W N).natDegree + 1 ≤ n) : coeff n p = 0 := by
      rw [show p = (W N : ℂ⟦X⟧) from rfl, Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hi : PowerSeriesEval.AbsConv p⁻¹ z := by
      refine PowerSeriesEval.absConv_inv_of_polynomial_of_zeroFree h0 _ hfin R
        (fun a ha => ?_) z hz
      have he : (∑ n ∈ Finset.range ((W N).natDegree + 1), coeff n p * a ^ n) =
          (W N).eval a := by
        rw [(W N).eval_eq_sum_range]
        simp only [p, Polynomial.coeff_coe]
      rw [he]
      exact norm_pos_iff.mp (hδ.trans_le (hN a ha))
    have hFz := polynomial_absConv_hasSum (F N) z
    have hWz := polynomial_absConv_hasSum (W N) z
    have hI := ReferenceLatticePowerSeriesEval.tsum_inv_mul_tsum_eq_one
      (f := p) (by simp [h0]) hWz.1 hi
    rw [hWz.2.tsum_eq] at hI
    have hInv := hi.of_norm.hasSum
    rw [eq_inv_of_mul_eq_one_left hI] at hInv
    simpa only [c, p, div_eq_mul_inv] using PowerSeriesEval.hasSum_mul hFz.1 hi hFz.2 hInv
  have hc : ∀ᶠ N in atTop, ∀ n, ‖coeff n (c N)‖ * s ^ n ≤ M / δ := by
    filter_upwards [hW, hread] with N hN hreadN n
    have hfa := (hreadN (t : ℂ) (by
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] using htR)).1
    refine ReferenceLatticePowerSeriesEval.norm_coeff_mul_pow_le_of_sphere
      (c N) hs hst hfa (fun z hz => ?_) n
    rw [(hreadN z (hz ▸ hsR)).2.tsum_eq, norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hF N z hz)) (hF N z hz) hδ (hN z (hz ▸ hsR))
  let q := ‖g‖ / s
  have hq₀ : 0 ≤ q := div_nonneg (norm_nonneg _) hs.le
  have hq : q < 1 := (div_lt_one hs).mpr hg
  have hlim := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one hq₀ hq).mul_left (M / δ))
    (fun n => (hb n).mul_const (g ^ n)) (by
      filter_upwards [hc] with N hN n
      rw [norm_mul, norm_pow, show q ^ n = ‖g‖ ^ n / s ^ n from div_pow _ _ _]
      calc
        _ = (‖coeff n (c N)‖ * s ^ n) * (‖g‖ ^ n / s ^ n) := by field_simp; ring
        _ ≤ (M / δ) * (‖g‖ ^ n / s ^ n) :=
          mul_le_mul_of_nonneg_right (hN n) (by positivity))
  refine hlim.congr' ?_
  filter_upwards [hread] with N hN
  exact (hN g (hg.trans hsR)).2.tsum_eq

end TiltedIsing.Impl.RG
