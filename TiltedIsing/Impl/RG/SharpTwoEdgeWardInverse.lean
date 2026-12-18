-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardAssembly
import Mathlib.Tactic

/-! # The reciprocal partition series at fixed volume and cutoff

GMT20 (4.9) at fixed `L, N`. The partition series `W_{L,N}` of the Ward model is a
polynomial in the bare coupling with constant term `1` (finite Grassmann algebra,
normalized Gaussian). The Taylor coefficients of `1/W_{L,N}` therefore grow at most
geometrically, and the reciprocal series converges absolutely on a disc whose radius
depends on `(L, N)` (`gmt20WardPartitionSeries_inv_absConv_of_small`). This discharges
`hInv` at fixed `(L, N)`.

The consumer `referenceMixedDensityCutoffTransfer_tendsto_ward` needs `hInv` eventually in
`N` at the fixed coupling, i.e. a radius that does not shrink with `N`. That is the analytic
input `GMT20WardUniformInverseRadius` (named, not proved here).
-/

@[expose] public section

open Classical Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG

namespace PowerSeriesEval

/-- **Geometric growth of the reciprocal of a polynomial with constant term one.** -/
theorem inv_coeff_le_pow_of_polynomial {f : PowerSeries ℂ} (h0 : constantCoeff f = 1) (M : ℕ)
    (hf : ∀ n, M ≤ n → PowerSeries.coeff n f = 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n, ‖PowerSeries.coeff n f⁻¹‖ ≤ K ^ n := by
  have hsum : Summable fun n => ‖PowerSeries.coeff n f‖ := by
    apply summable_of_ne_finset_zero (s := Finset.range M)
    intro n hn
    rw [hf n (by simpa using hn), norm_zero]
  set S := ∑' n, ‖PowerSeries.coeff n f‖
  have hS : 0 ≤ S := tsum_nonneg fun n => norm_nonneg _
  refine ⟨1 + S, by linarith, ?_⟩
  have hK : 1 ≤ 1 + S := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_inv, ite_eq_left (rfl : 0 = 0), h0, inv_one, norm_one, pow_zero]
    · rw [PowerSeries.coeff_inv, ite_eq_right hn.ne', h0, inv_one, neg_one_mul, norm_neg]
      calc ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            if x.2 < n then PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f⁻¹ else 0‖
          ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ‖PowerSeries.coeff x.1 f‖ * (1 + S) ^ (n - 1) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
            split_ifs with hx2
            · rw [norm_mul]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              exact (ih x.2 hx2).trans (pow_le_pow_right₀ hK (by omega))
            · rw [norm_zero]
              positivity
        _ = (∑ i ∈ Finset.range (n + 1), ‖PowerSeries.coeff i f‖) * (1 + S) ^ (n - 1) := by
            rw [← Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        _ ≤ (1 + S) * (1 + S) ^ (n - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := hsum.sum_le_tsum (Finset.range (n + 1)) fun i _ => norm_nonneg _
            linarith
        _ = (1 + S) ^ n := by
            rw [← pow_succ']
            congr 1
            omega

/-- **The reciprocal of a polynomial with constant term one has a positive radius of
absolute convergence.** -/
theorem absConv_inv_of_polynomial {f : PowerSeries ℂ} (h0 : constantCoeff f = 1) (M : ℕ)
    (hf : ∀ n, M ≤ n → PowerSeries.coeff n f = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ < ε → AbsConv f⁻¹ z := by
  obtain ⟨K, hK, hc⟩ := inv_coeff_le_pow_of_polynomial h0 M hf
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  refine ⟨K⁻¹, inv_pos.mpr hK0, fun z hz => ?_⟩
  have hr : K * ‖z‖ < 1 := by
    calc K * ‖z‖ < K * K⁻¹ := mul_lt_mul_of_pos_left hz hK0
      _ = 1 := mul_inv_cancel₀ hK0.ne'
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (by positivity) hr)
  rw [norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (hc n) (by positivity)

end PowerSeriesEval

/-- The Ward partition series has constant term `1` (normalized Gaussian). -/
theorem gmt20WardPartitionSeries_constantCoeff (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) : constantCoeff (gmt20WardPartitionSeries P L hL N) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [gmt20WardPartitionSeries, gmt20WardTwoSourceSeries, LinkedCluster.momentSeries,
    twoSourceEvenMoment, gaussianExpectationLinearMap_apply, Grassmann.gaussianExpectation_one]

/-- **`hInv` at fixed volume and cutoff.** For every `(L, N)` there is `ε > 0` such that the
Taylor series of `1/W_{L,N}` converges absolutely at every coupling `|g| < ε`. -/
theorem gmt20WardPartitionSeries_inv_absConv_of_small (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℂ, ‖g‖ < ε →
      PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ g :=
  PowerSeriesEval.absConv_inv_of_polynomial (gmt20WardPartitionSeries_constantCoeff P L hL N)
    (gmt20WardExpDegree L hL N) (gmt20WardTwoSourceSeries_hasSum P L hL N (fun _ => ∅) ∅).1

/-- `hCut` at fixed volume and cutoff for small coupling: below an `(L, N)`-dependent
threshold, the transfer is the sum of its Taylor series. -/
theorem referenceMixedDensityCutoffTransfer_hasSum_of_small (P : GMT20WardTorusParameters)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ (|P.bareQuartic| < ε → ∀ (k : ℤ × ℤ) (ω : Bool),
      HasSum (fun r => gmt20WardTransferCoefficient P L hL N k ω r * (P.bareQuartic : ℂ) ^ r)
        (referenceMixedDensityCutoffTransfer P L hL N k ω)) := by
  obtain ⟨ε, hε, h⟩ := gmt20WardPartitionSeries_inv_absConv_of_small P L hL N
  refine ⟨ε, hε, fun hg k ω => referenceMixedDensityCutoffTransfer_eq_tsum P L hL N k ω (h _ ?_)⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hg

/-- **The analytic input for `hInv`** (named; NOT proved here): a radius of
absolute convergence of the reciprocal partition series that is uniform in the cutoff `N`
at fixed volume. It follows from the uniform-in-`N` analyticity and non-vanishing of
`W_{L,N}` on a disc (`1/W = exp(-log W)`), which is the content of the multiscale
construction of the reference model; it is not a consequence of the fixed-`N` statement
`gmt20WardPartitionSeries_inv_absConv_of_small`. The series does not depend on the coupling
field of `P`. -/
def GMT20WardUniformInverseRadius (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, ∀ g : ℂ, ‖g‖ < ε →
    PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ g

/-- The uniform radius gives the consumer's `hInv` below the radius. -/
theorem gmt20WardPartitionSeries_eventually_absConv_of_uniformRadius
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (h : GMT20WardUniformInverseRadius P L hL) :
    ∃ ε : ℝ, 0 < ε ∧ (|P.bareQuartic| < ε → ∀ᶠ N in atTop,
      PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ)) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun hg => Eventually.of_forall fun N => h N _ ?_⟩
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hg

end TiltedIsing.Impl.RG

/-!
## Statements

### `gmt20WardPartitionSeries_inv_absConv_of_small` (PROVED, unconditional)

```lean
theorem gmt20WardPartitionSeries_inv_absConv_of_small (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℂ, ‖g‖ < ε →
      PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ g
```

- GMT20 (4.9) at fixed `L, N`: `W_{L,N}(g)` is a polynomial with `W_{L,N}(0) = 1`; the
  reciprocal coefficients satisfy `|[gⁿ] 1/W| ≤ (1 + Σ_m |[g^m] W|)ⁿ`
  (`PowerSeriesEval.inv_coeff_le_pow_of_polynomial`, strong induction on the recursion of
  `PowerSeries.coeff_inv`). The radius `ε` depends on `(L, N)`.

### `GMT20WardUniformInverseRadius` (definition of the missing input; NOT proved)

- The uniform-in-`N` version of the previous statement at fixed `L`. Mathematically it
  follows from analyticity and non-vanishing of `W_{L,N}` on a fixed disc for all `N`
  (multiscale construction of the reference model; exact GMT20 locator not checked).
  `gmt20WardPartitionSeries_eventually_absConv_of_uniformRadius` turns it into the `hInv`
  premise of `referenceMixedDensityCutoffTransfer_tendsto_ward` for `|g| < ε`.
-/
