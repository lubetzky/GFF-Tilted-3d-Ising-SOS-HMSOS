-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardTannery
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # The uniform inverse radius from a zero-free disc of the partition polynomial

GMT20 (4.9), (4.16). At fixed `(L, N)` the Ward partition series `W_{L,N}` is a polynomial in
the complex coupling with value `1` at `0`. This file proves that the Taylor series of
`1/W_{L,N}` converges absolutely on every disc on which the polynomial has no zero
(`PowerSeriesEval.absConv_inv_of_polynomial_of_zeroFree`; factorization over `ℂ` into linear
factors, each inverted by a geometric series). Consequently the analytic input
`GMT20WardUniformInverseRadius` (and its version uniform in the volume) is equivalent to a
zero-free disc of the partition polynomials of radius independent of `N` (and `L`):
`GMT20WardZeroFreeRadius`, the form in which the multiscale construction delivers it
(`W_{L,N} = exp(L² E_{L,N})` with `E_{L,N}` analytic on a fixed disc).
-/

@[expose] public section

open Classical Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG

namespace PowerSeriesEval

theorem absConv_mul {f h : PowerSeries ℂ} {z : ℂ} (hf : AbsConv f z) (hh : AbsConv h z) :
    AbsConv (f * h) z :=
  (hasSum_mul hf hh hf.of_norm.hasSum hh.of_norm.hasSum).1

theorem absConv_C_mul {f : PowerSeries ℂ} {z : ℂ} (c : ℂ) (hf : AbsConv f z) :
    AbsConv (PowerSeries.C c * f) z := by
  unfold AbsConv at *
  refine (hf.mul_left ‖c‖).congr fun n => ?_
  rw [PowerSeries.coeff_C_mul, mul_assoc, norm_mul c]

theorem absConv_multiset_prod {z : ℂ} (s : Multiset (PowerSeries ℂ))
    (hs : ∀ f ∈ s, AbsConv f z) : AbsConv s.prod z := by
  induction s using Multiset.induction_on with
  | empty => simpa using absConv_one z
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact absConv_mul (hs a (Multiset.mem_cons_self a s))
      (ih fun f hf => hs f (Multiset.mem_cons_of_mem hf))

theorem inv_X_sub_C_eq {a : ℂ} (ha : a ≠ 0) :
    (PowerSeries.X - PowerSeries.C a)⁻¹ = -PowerSeries.invUnitsSub (Units.mk0 a ha) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · have h := PowerSeries.invUnitsSub_mul_sub (Units.mk0 a ha)
    rw [Units.val_mk0] at h
    rw [← h]
    ring
  · simp [ha]

theorem absConv_inv_X_sub_C {a z : ℂ} (ha : a ≠ 0) (hz : ‖z‖ < ‖a‖) :
    AbsConv (PowerSeries.X - PowerSeries.C a)⁻¹ z := by
  rw [inv_X_sub_C_eq ha]
  unfold AbsConv
  have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hq : ‖z‖ / ‖a‖ < 1 := (div_lt_one hapos).mpr hz
  refine ((summable_geometric_of_lt_one (by positivity) hq).mul_left ‖a‖⁻¹).congr fun n => ?_
  rw [map_neg, PowerSeries.coeff_invUnitsSub, neg_mul, norm_neg, norm_mul, one_divp,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, norm_inv, norm_pow,
    norm_pow, div_pow]
  field_simp
  ring

/-- **Zero-free disc ⇒ absolute convergence of the reciprocal series.** If a polynomial power
series with constant term `1` has no zero in the open disc of radius `ε`, the Taylor series of
its reciprocal converges absolutely at every point of that disc. -/
theorem absConv_inv_of_polynomial_of_zeroFree {f : PowerSeries ℂ} (h0 : constantCoeff f = 1)
    (M : ℕ) (hf : ∀ n, M ≤ n → coeff n f = 0) (ε : ℝ)
    (hzero : ∀ g : ℂ, ‖g‖ < ε → ∑ n ∈ Finset.range M, coeff n f * g ^ n ≠ 0)
    (g : ℂ) (hg : ‖g‖ < ε) : AbsConv f⁻¹ g := by
  set p : Polynomial ℂ :=
    ∑ n ∈ Finset.range M, Polynomial.C (coeff n f) * Polynomial.X ^ n with hp_def
  have hcoe : (p : PowerSeries ℂ) = f := by
    ext n
    rw [Polynomial.coeff_coe]
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hn
    · rfl
    · exact (hf n (by simpa using hn)).symm
  have heval (z : ℂ) : p.eval z = ∑ n ∈ Finset.range M, coeff n f * z ^ n := by
    simp [p, Polynomial.eval_finsetSum]
  have hp0 : p ≠ 0 := by
    intro h
    have h1 : constantCoeff (p : PowerSeries ℂ) = 1 := by rw [hcoe, h0]
    rw [h, Polynomial.coe_zero, map_zero] at h1
    exact zero_ne_one h1
  have hroot (a : ℂ) (ha : a ∈ p.roots) : a ≠ 0 ∧ ‖g‖ < ‖a‖ := by
    have hr : p.eval a = 0 := (Polynomial.mem_roots hp0).mp ha
    have hεa : ε ≤ ‖a‖ := by
      by_contra hlt
      exact hzero a (lt_of_not_ge hlt) ((heval a).symm.trans hr)
    have hga : ‖g‖ < ‖a‖ := lt_of_lt_of_le hg hεa
    exact ⟨fun h => by rw [h, norm_zero] at hga; exact absurd hga (not_lt.mpr (norm_nonneg _)),
      hga⟩
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  -- the factorization over `ℂ`
  have hfac : f = PowerSeries.C p.leadingCoeff *
      (p.roots.map fun a => PowerSeries.X - PowerSeries.C a).prod := by
    have hpfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p)
      IsAlgClosed.card_roots_eq_natDegree
    rw [← hcoe]
    conv_lhs => rw [← hpfac]
    rw [Polynomial.coe_mul, Polynomial.coe_C]
    congr 1
    have hhom (q : Polynomial ℂ) : (q : PowerSeries ℂ) =
        Polynomial.coeToPowerSeries.ringHom q := rfl
    rw [hhom, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp_apply, ← hhom, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_C]
  -- the reciprocal factorization
  have hinv : f⁻¹ = PowerSeries.C p.leadingCoeff⁻¹ *
      (p.roots.map fun a => (PowerSeries.X - PowerSeries.C a)⁻¹).prod := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by rw [h0]; exact one_ne_zero)]
    conv_lhs => rw [hfac]
    have hprod : (p.roots.map fun a => (PowerSeries.X - PowerSeries.C a)⁻¹).prod *
        (p.roots.map fun a => PowerSeries.X - PowerSeries.C a).prod = 1 := by
      rw [← Multiset.prod_map_mul]
      refine Multiset.prod_eq_one fun F hF => ?_
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hF
      exact PowerSeries.inv_mul_cancel _ (by simp [(hroot a ha).1])
    calc PowerSeries.C p.leadingCoeff⁻¹ *
          (p.roots.map fun a => (PowerSeries.X - PowerSeries.C a)⁻¹).prod *
        (PowerSeries.C p.leadingCoeff *
          (p.roots.map fun a => PowerSeries.X - PowerSeries.C a).prod)
        = PowerSeries.C (p.leadingCoeff⁻¹ * p.leadingCoeff) *
          ((p.roots.map fun a => (PowerSeries.X - PowerSeries.C a)⁻¹).prod *
            (p.roots.map fun a => PowerSeries.X - PowerSeries.C a).prod) := by
          rw [map_mul]
          ring
      _ = 1 := by rw [hprod, inv_mul_cancel₀ hlc, map_one, mul_one]
  rw [hinv]
  refine absConv_C_mul _ (absConv_multiset_prod _ fun F hF => ?_)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hF
  exact absConv_inv_X_sub_C (hroot a ha).1 (hroot a ha).2

/-- Conversely, absolute convergence of the reciprocal series at `g` forces the polynomial to be
nonzero at `g`. -/
theorem polynomial_ne_zero_of_absConv_inv {f : PowerSeries ℂ} (h0 : constantCoeff f = 1)
    (M : ℕ) (hf : ∀ n, M ≤ n → coeff n f = 0) (g : ℂ) (hinv : AbsConv f⁻¹ g) :
    ∑ n ∈ Finset.range M, coeff n f * g ^ n ≠ 0 := by
  have hF : HasSum (fun n => coeff n f * g ^ n) (∑ n ∈ Finset.range M, coeff n f * g ^ n) :=
    hasSum_sum_of_ne_finset_zero fun n hn => by
      rw [hf n (by simpa using hn), zero_mul]
  have hFc : AbsConv f g := absConv_of_coeff_eq_zero g M hf
  have h1 := (hasSum_mul hFc hinv hF hinv.of_norm.hasSum).2
  rw [PowerSeries.mul_inv_cancel _ (by rw [h0]; exact one_ne_zero)] at h1
  have h2 := h1.unique (hasSum_one g)
  exact left_ne_zero_of_mul_eq_one h2

end PowerSeriesEval

/-- **Named analytic input (NOT proved): a zero-free disc of the partition polynomials,
uniform in the cutoff and in the volume.** There is `ε > 0` such that for every `L ≥ 1` and
every `N` the Ward partition polynomial `W_{L,N}(g) = Σ_n [gⁿ] W_{L,N} gⁿ` has no zero in
`|g| < ε`. This is what the multiscale construction of the reference model gives
(`W_{L,N} = exp(L² E_{L,N}(g))`, `E_{L,N}` analytic and bounded on a disc independent of `L`
and `N`; GMT20 §4, "From the construction of the correlation functions of the
model, see e.g. [BFM09, Sections 3 and 4]"). -/
def GMT20WardZeroFreeRadius (P : GMT20WardTorusParameters) (ε : ℝ) : Prop :=
  ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ (N : ℕ) (g : ℂ), ‖g‖ < ε →
    ∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n ≠ 0

private theorem gmt20WardPartitionSeries_tsum_eq (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (g : ℂ) :
    ∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n =
      ∑ n ∈ Finset.range (gmt20WardExpDegree L hL N),
        coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n :=
  tsum_eq_sum fun n hn => by
    have h := (gmt20WardTwoSourceSeries_hasSum P L hL N (fun _ => ∅) ∅).1 n (by simpa using hn)
    change coeff n (gmt20WardTwoSourceSeries P L hL N (fun _ => ∅) ∅) * g ^ n = 0
    rw [h, zero_mul]

/-- **The uniform inverse radius from the zero-free disc** (both uniform in `N` and `L ≥ 1`). -/
theorem gmt20WardUniformInverseRadius_of_zeroFree (P : GMT20WardTorusParameters) (ε : ℝ)
    (h : GMT20WardZeroFreeRadius P ε) (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (N : ℕ) (g : ℂ)
    (hg : ‖g‖ < ε) :
    PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ g :=
  PowerSeriesEval.absConv_inv_of_polynomial_of_zeroFree
    (gmt20WardPartitionSeries_constantCoeff P L hL N) (gmt20WardExpDegree L hL N)
    (gmt20WardTwoSourceSeries_hasSum P L hL N (fun _ => ∅) ∅).1 ε
    (fun g' hg' => by
      rw [← gmt20WardPartitionSeries_tsum_eq]
      exact h L hL hL₁ N g' hg') g hg

/-- `GMT20WardUniformInverseRadius` at every volume `L ≥ 1`, from the zero-free disc. -/
theorem gmt20WardUniformInverseRadius_of_zeroFreeRadius (P : GMT20WardTorusParameters) (ε : ℝ)
    (hε : 0 < ε) (h : GMT20WardZeroFreeRadius P ε) (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) :
    GMT20WardUniformInverseRadius P L hL :=
  ⟨ε, hε, fun N g hg => gmt20WardUniformInverseRadius_of_zeroFree P ε h L hL hL₁ N g hg⟩

/-- The converse: a uniform inverse radius forces a zero-free disc of the same radius. -/
theorem gmt20WardZeroFree_of_absConv (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (g : ℂ)
    (hinv : PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ g) :
    ∑' n, coeff n (gmt20WardPartitionSeries P L hL N) * g ^ n ≠ 0 := by
  rw [gmt20WardPartitionSeries_tsum_eq]
  exact PowerSeriesEval.polynomial_ne_zero_of_absConv_inv
    (gmt20WardPartitionSeries_constantCoeff P L hL N) (gmt20WardExpDegree L hL N)
    (gmt20WardTwoSourceSeries_hasSum P L hL N (fun _ => ∅) ∅).1 g hinv

/-- **The iterated limit of the mixed density covariance with the zero-free disc in place of
`hInv`.** Small coupling: `|g| < ε` (radius of the zero-free disc) and `|g| < 4πΔ`. -/
theorem referenceTwoEdgeCutoffLimit_mixed_gaussian_of_zeroFree
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (ω : Bool) (x : ℝ × ℝ) (hτ : |P.bareQuartic| < 4 * Real.pi * P.discriminant.val)
    (ε : ℝ) (hZF : GMT20WardZeroFreeRadius P ε) (hg : |P.bareQuartic| < ε)
    (hBound : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ (R : ℝ) (A : ℤ × ℤ → ℝ),
      |P.bareQuartic| < R ∧ Summable A ∧ GMT20WardTransferCoefficientBound P L hL ω R A)
    (hZero : GMT20WardZeroTransferLimit P ω) :
    let d : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹ /
      ((4 * Real.pi : ℝ) : ℂ)
    let a : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
    ReferenceTwoEdgeCutoffLimit P false (!ω) ω
      (momentumPairing (P.momentumChart.symm (1, 0)) x,
        momentumPairing (P.momentumChart.symm (0, 1)) x)
      ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, gmt20WardSymbol d a p *
        Complex.exp (Complex.I * (momentumPairing p x : ℂ))) := by
  refine referenceTwoEdgeCutoffLimit_mixed_gaussian_of_transferInputs P hP ω x hτ ?_ hBound hZero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL₁ hL
  refine Eventually.of_forall fun N => gmt20WardUniformInverseRadius_of_zeroFree P ε hZF L hL hL₁
    N _ ?_
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hg

end TiltedIsing.Impl.RG

/-!
## Statements

### `PowerSeriesEval.absConv_inv_of_polynomial_of_zeroFree` (PROVED, unconditional)

- A polynomial power series `f` with `f(0) = 1`, of degree `< M`, with no zero in `|g| < ε`:
  the Taylor series of `1/f` converges absolutely at every `|g| < ε`. Proof: `f = c Π (X - a)`
  over the roots (`IsAlgClosed ℂ`), `|a| ≥ ε`; `(X - a)⁻¹ = -Σ a^{-n-1} Xⁿ`; products of
  absolutely convergent series. Converse: `polynomial_ne_zero_of_absConv_inv`.

### `GMT20WardZeroFreeRadius P ε` (named analytic input; NOT proved) — item (3)

- `∀ L (hL : 0 < L), 1 ≤ L → ∀ N (g : ℂ), ‖g‖ < ε → Σ'_n [gⁿ]W_{L,N} · gⁿ ≠ 0`.
- By `gmt20WardUniformInverseRadius_of_zeroFree` and `gmt20WardZeroFree_of_absConv` it is
  EQUIVALENT to the uniform absolute convergence of the reciprocal series on the same disc, so
  `GMT20WardUniformInverseRadius P L hL` (for all `L ≥ 1`, one radius) is exactly a zero-free
  disc of the partition polynomials independent of `N` and `L`. It is what the multiscale
  construction gives (`W_{L,N} = exp(L² E_{L,N})`, `E_{L,N}` analytic and bounded on a fixed
  disc); GMT20 §4 refers to [BFM09, §§3–4] for the construction. NOT derived here.

### `referenceTwoEdgeCutoffLimit_mixed_gaussian_of_zeroFree` (conditional helper)

- As `referenceTwoEdgeCutoffLimit_mixed_gaussian_of_transferInputs`, with `hInv` replaced by
  `GMT20WardZeroFreeRadius P ε` and the small-coupling condition `|g| < ε`.
-/
