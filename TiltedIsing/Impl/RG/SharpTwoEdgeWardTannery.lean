-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardInverse
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardRiemannSum
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardInversion
import TiltedIsing.Impl.RG.ReferenceDensityZeroTransferTraceLimits
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # The fixed-volume premise `hfix`: Tannery's theorem over the transfers

§5.7.2 [`sec:height-covariance`] (mixed density term of Lemma 5.52 [`lem:low-momentum-density-comparison`]); GMT20 (4.9), (4.15),
(4.16). This file supplies the three pieces of the premise `hfix` of
`referenceTwoEdgeCutoffLimit_mixed_of_fourierSeries`:

* (a) the reindexing `k = -q` of the exact finite Fourier identity
 `referenceTwoEdgeCovariance_mixed_eq_fourierSum` into a series over all of `ℤ²`
 (`referenceTwoEdgeCovariance_mixed_eq_tsum`), with every `k` eventually a cutoff frequency
 (`referenceDensityTorusDifferenceSet_eventually_mem`);
* (b) the domination of the transfers, summable in `k` and uniform in `N`, from Taylor
 coefficient bounds uniform in `N` (`GMT20WardTransferCoefficientBound`, a named analytic
 input), which also gives the per-transfer UV limit by Tannery's theorem over the orders
 (`referenceMixedDensityCutoffTransfer_tendsto_ward_of_coefficientBound`);
* (c) the zero transfer as the named input `GMT20WardZeroTransferLimit`: existence of
 `lim_N T_{L,N}(0)` and `L⁻² lim_N T_{L,N}(0) → 0`.

Tannery's theorem over `k` (`referenceTwoEdgeCovariance_mixed_tendsto_of_transferLimits`)
then gives the fixed-volume limit, and
`referenceTwoEdgeCutoffLimit_mixed_gaussian_of_transferInputs` the iterated limit.
-/

@[expose] public section

open Classical Filter PowerSeries
open scoped Topology

namespace TiltedIsing.Impl.RG

/-! ### (a) Reindexing -/

/-- Every periodic frequency is eventually (in the cutoff) a difference of retained modes. -/
theorem referenceDensityTorusDifferenceSet_eventually_mem (L : ℝ) (hL : 0 < L) (k : ℤ × ℤ) :
    ∀ᶠ N in atTop, k ∈ referenceDensityTorusDifferenceSet L hL N := by
  filter_upwards [referenceDensityCutoffMultiplier_eventually_one L k,
    referenceDensityCutoffMultiplier_eventually_one L 0] with N hk h0
  have hk' : k ∈ referenceDensityRetainedModeSet L N := by
    simp [referenceDensityRetainedModeSet, hk]
  have h0' : (0 : ℤ × ℤ) ∈ referenceDensityRetainedModeSet L N := by
    simp [referenceDensityRetainedModeSet, h0]
  unfold referenceDensityTorusDifferenceSet
  rw [Finset.mem_image]
  refine ⟨((Subtype.mk k hk' : ReferenceDensityRetainedMode L hL N),
    (Subtype.mk 0 h0' : ReferenceDensityRetainedMode L hL N)), Finset.mem_univ _, ?_⟩
  simp

/-- The difference phase at `-k` is the Fourier character `e^{i p_k·x}`, `p_k = (2π/L) k`. -/
theorem referenceDensityTorusDifferencePhase_neg (L : ℝ) (x : ℝ × ℝ) (k : ℤ × ℤ) :
    referenceDensityTorusDifferencePhase L x (-k) =
      Complex.exp (Complex.I *
        (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ)) := by
  unfold referenceDensityTorusDifferencePhase momentumPairing
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Prod.smul_mk, smul_eq_mul]
  push_cast
  ring

/-- The Fourier summand at transfer `k`: the character times the transfer when `-k` is a
cutoff frequency, zero otherwise. -/
noncomputable def gmt20WardFourierTerm (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) (x : ℝ × ℝ) (k : ℤ × ℤ) : ℂ :=
  if -k ∈ referenceDensityTorusDifferenceSet L hL N then
    Complex.exp (Complex.I *
        (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ)) *
      referenceMixedDensityCutoffTransfer P L hL N k ω
  else 0

/-- **(a) The reindexing `k = -q`.** The exact finite Fourier identity as a series over `ℤ²`. -/
theorem referenceTwoEdgeCovariance_mixed_eq_tsum (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceTwoEdgeCovariance P L hL N false (!ω) ω
        (momentumPairing (P.momentumChart.symm (1, 0)) x,
          momentumPairing (P.momentumChart.symm (0, 1)) x) =
      ((L : ℂ) ^ 2)⁻¹ * ∑' k : ℤ × ℤ, gmt20WardFourierTerm P L hL N ω x k := by
  rw [referenceTwoEdgeCovariance_mixed_eq_fourierSum]
  congr 1
  set D := referenceDensityTorusDifferenceSet L hL N
  rw [tsum_eq_sum (s := D.image Neg.neg)]
  · rw [Finset.sum_image (fun a _ b _ h => neg_injective h)]
    refine Finset.sum_congr rfl fun q hq => ?_
    have h := referenceDensityTorusDifferencePhase_neg L x (-q)
    rw [neg_neg] at h
    have hq' : q ∈ referenceDensityTorusDifferenceSet L hL N := hq
    simp only [gmt20WardFourierTerm, neg_neg, hq', ite_true]
    rw [h]
  · intro k hk
    simp only [gmt20WardFourierTerm]
    split_ifs with hk'
    · exact absurd (Finset.mem_image.mpr ⟨-k, hk', neg_neg k⟩) hk
    · rfl

/-! ### (b) Domination from coefficient bounds uniform in the cutoff -/

/-- **Named analytic input (NOT proved): Taylor coefficient bounds uniform in `N`.** At fixed
volume, the order-`r` Taylor coefficient of every transfer is bounded by `A k R^{-r}`, for all
large `N`, with `A` summable over the transfers. By the Cauchy estimates it follows from a
bound `sup_{|g| ≤ R} |T_{L,N}(k; g)| ≤ A k` on the transfers as analytic functions of the
coupling, uniform in `N`. -/
def GMT20WardTransferCoefficientBound (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L)
    (ω : Bool) (R : ℝ) (A : ℤ × ℤ → ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ (k : ℤ × ℤ) (r : ℕ),
    ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * R ^ r ≤ A k

/-- A transfer whose Taylor coefficients are bounded by `A R^{-r}` is bounded by
`A (1 - |g|/R)⁻¹` at the coupling `|g| < R`. -/
theorem referenceMixedDensityCutoffTransfer_norm_le_of_coefficientBound
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (N : ℕ) (k : ℤ × ℤ) (ω : Bool)
    (R A : ℝ) (hR : |P.bareQuartic| < R)
    (hInv : PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ))
    (hb : ∀ r, ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * R ^ r ≤ A) :
    ‖referenceMixedDensityCutoffTransfer P L hL N k ω‖ ≤ A * (1 - |P.bareQuartic| / R)⁻¹ := by
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR
  have hq0 : 0 ≤ |P.bareQuartic| / R := div_nonneg (abs_nonneg _) hR0.le
  have hq1 : |P.bareQuartic| / R < 1 := (div_lt_one hR0).mpr hR
  have hgeo : HasSum (fun r : ℕ => A * (|P.bareQuartic| / R) ^ r)
      (A * (1 - |P.bareQuartic| / R)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left A
  refine (referenceMixedDensityCutoffTransfer_eq_tsum P L hL N k ω hInv).norm_le_of_bounded
    hgeo fun r => ?_
  have hterm : ‖gmt20WardTransferCoefficient P L hL N k ω r * (P.bareQuartic : ℂ) ^ r‖ =
      ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * R ^ r *
        (|P.bareQuartic| / R) ^ r := by
    have hRr : R ^ r ≠ 0 := pow_ne_zero r hR0.ne'
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_assoc]
    congr 1
    field_simp
  rw [hterm]
  exact mul_le_mul_of_nonneg_right (hb r) (pow_nonneg hq0 r)

/-- **The per-transfer UV limit by Tannery's theorem over the orders.** With the Gaussian
potential, coefficient bounds uniform in `N` at one nonzero transfer and eventual absolute
convergence of the reciprocal partition series give the fixed-volume Ward limit. The
order-by-order limits are proved (`gmt20WardTransferCoefficient_sub_chain_tendsto_zero`,
`referenceDensityCutoffOrderedChain_tendsto_explicit`); no coefficientwise limit is assumed. -/
theorem referenceMixedDensityCutoffTransfer_tendsto_ward_of_coefficientBound
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (k : ℤ × ℤ) (hk : k ≠ 0) (ω : Bool)
    (R A : ℝ) (hR : |P.bareQuartic| < R)
    (hInv : ∀ᶠ N in atTop,
      PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ))
    (hb : ∀ᶠ N in atTop, ∀ r, ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * R ^ r ≤ A) :
    let σ : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹
    let v : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) *
      P.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
    let d := σ / ((4 * Real.pi : ℝ) : ℂ)
    let τv := -(d * v)
    ‖d * v‖ < 1 →
    Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω)
      atTop (𝓝 (-(d * τv) / (1 - τv ^ 2))) := by
  intro σ v d τv hSmall
  set g : ℂ := (P.bareQuartic : ℂ)
  have hv := gmt20WardPotentialSample_summable_of_gaussian P hP L hL.ne'
  have hChain := referenceDensityExplicitBubble_mixedChain_hasSum_ward L hL k hk σ v (!ω) hSmall
  simp only [Bool.not_not] at hChain
  have hlim (r : ℕ) : Tendsto (fun N => gmt20WardTransferCoefficient P L hL N k ω r * g ^ r)
      atTop (𝓝 (referenceDensityAlternatingChain
        (fun a => -σ * referenceDensityExplicitBubble L a k) v r (!ω) ω)) := by
    have h0 := gmt20WardTransferCoefficient_sub_chain_tendsto_zero P L hL hL₁ k hk ω hv r
    have h2 := h0.add (referenceDensityCutoffOrderedChain_tendsto_explicit L hL k hk σ v r (!ω) ω)
    rw [zero_add] at h2
    exact h2.congr fun N => sub_add_cancel _ _
  have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR
  have hq0 : 0 ≤ |P.bareQuartic| / R := div_nonneg (abs_nonneg _) hR0.le
  have hq1 : |P.bareQuartic| / R < 1 := (div_lt_one hR0).mpr hR
  have hsum : Summable (fun r : ℕ => A * (|P.bareQuartic| / R) ^ r) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left A
  have hbound : ∀ᶠ N in atTop, ∀ r,
      ‖gmt20WardTransferCoefficient P L hL N k ω r * g ^ r‖ ≤ A * (|P.bareQuartic| / R) ^ r := by
    filter_upwards [hb] with N hN r
    have hRr : R ^ r ≠ 0 := pow_ne_zero r hR0.ne'
    have hterm : ‖gmt20WardTransferCoefficient P L hL N k ω r * g ^ r‖ =
        ‖gmt20WardTransferCoefficient P L hL N k ω r‖ * R ^ r *
          (|P.bareQuartic| / R) ^ r := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_assoc]
      congr 1
      field_simp
    rw [hterm]
    exact mul_le_mul_of_nonneg_right (hN r) (pow_nonneg hq0 r)
  have hT := tendsto_tsum_of_dominated_convergence hsum hlim hbound
  rw [hChain.tsum_eq] at hT
  refine hT.congr' ?_
  filter_upwards [hInv] with N hN
  exact (referenceMixedDensityCutoffTransfer_eq_tsum P L hL N k ω hN).tsum_eq

/-! ### Tannery's theorem over the transfers at fixed volume -/

private theorem norm_fourierCharacter (L : ℝ) (x : ℝ × ℝ) (k : ℤ × ℤ) :
    ‖Complex.exp (Complex.I *
      (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem fourierCharacter_zero (L : ℝ) (x : ℝ × ℝ) :
    Complex.exp (Complex.I *
      (momentumPairing ((2 * Real.pi / L) • (((0 : ℤ × ℤ).1 : ℝ), ((0 : ℤ × ℤ).2 : ℝ))) x : ℂ))
      = 1 := by
  simp [momentumPairing]

/-- **Fixed-volume limit of the mixed covariance (Tannery over `k`).** Per-transfer limits
`Φ k` at `k ≠ 0`, a limit `z` of the zero transfer and a summable domination uniform in `N`
give `cov_{L,N}(y(x)) → L⁻² (Σ_k Φ k e^{i p_k·x} + (z - Φ 0))`. -/
theorem referenceTwoEdgeCovariance_mixed_tendsto_of_transferLimits
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (ω : Bool) (x : ℝ × ℝ)
    (Φ : ℤ × ℤ → ℂ) (z : ℂ) (D : ℤ × ℤ → ℝ) (hD : Summable D)
    (hlim : ∀ k, k ≠ 0 →
      Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω) atTop (𝓝 (Φ k)))
    (h0 : Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N 0 ω) atTop (𝓝 z))
    (hdom : ∀ᶠ N in atTop, ∀ k, ‖referenceMixedDensityCutoffTransfer P L hL N k ω‖ ≤ D k) :
    Tendsto (fun N => referenceTwoEdgeCovariance P L hL N false (!ω) ω
        (momentumPairing (P.momentumChart.symm (1, 0)) x,
          momentumPairing (P.momentumChart.symm (0, 1)) x)) atTop
      (𝓝 (((L : ℂ) ^ 2)⁻¹ * ((∑' k : ℤ × ℤ, Φ k * Complex.exp (Complex.I *
        (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ))) + (z - Φ 0)))) := by
  set e : ℤ × ℤ → ℂ := fun k => Complex.exp (Complex.I *
    (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ)) with he_def
  have he (k : ℤ × ℤ) : ‖e k‖ = 1 := norm_fourierCharacter L x k
  have he0 : e 0 = 1 := fourierCharacter_zero L x
  set G : ℤ × ℤ → ℂ := fun k => e k * (if k = 0 then z else Φ k)
  have hpt (k : ℤ × ℤ) :
      Tendsto (fun N => gmt20WardFourierTerm P L hL N ω x k) atTop (𝓝 (G k)) := by
    have hT : Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω) atTop
        (𝓝 (if k = 0 then z else Φ k)) := by
      by_cases hk : k = 0
      · subst hk
        simpa using h0
      · simpa [hk] using hlim k hk
    refine (hT.const_mul (e k)).congr' ?_
    filter_upwards [referenceDensityTorusDifferenceSet_eventually_mem L hL (-k)] with N hN
    simp only [gmt20WardFourierTerm, hN, ite_true, e]
  have hbd : ∀ᶠ N in atTop, ∀ k, ‖gmt20WardFourierTerm P L hL N ω x k‖ ≤ D k := by
    filter_upwards [hdom] with N hN k
    unfold gmt20WardFourierTerm
    split_ifs
    · rw [norm_mul, norm_fourierCharacter, one_mul]
      exact hN k
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hN k)
  have hS := tendsto_tsum_of_dominated_convergence hD hpt hbd
  -- identify the limit series
  have hΦ (k : ℤ × ℤ) (hk : k ≠ 0) : ‖Φ k‖ ≤ D k :=
    le_of_tendsto (hlim k hk).norm (hdom.mono fun N hN => hN k)
  have hΦe : Summable fun k => Φ k * e k := by
    refine Summable.of_norm_bounded_eventually hD ?_
    filter_upwards [eventually_cofinite_ne (0 : ℤ × ℤ)] with k hk
    rw [norm_mul, he, mul_one]
    exact hΦ k hk
  have hite : Summable fun k : ℤ × ℤ => if k = 0 then z - Φ 0 else 0 :=
    (hasSum_ite_eq (0 : ℤ × ℤ) (z - Φ 0)).summable
  have hG : G = fun k => Φ k * e k + (if k = 0 then z - Φ 0 else 0) := by
    funext k
    by_cases hk : k = 0
    · subst hk
      simp only [G, he0, ite_true]
      ring
    · simp only [G, hk, ite_false]
      ring
  have hGsum : ∑' k, G k = (∑' k, Φ k * e k) + (z - Φ 0) := by
    rw [hG, hΦe.tsum_add hite, tsum_ite_eq]
  rw [hGsum] at hS
  have hfin := hS.const_mul (((L : ℂ) ^ 2)⁻¹)
  exact hfin.congr fun N => (referenceTwoEdgeCovariance_mixed_eq_tsum P L hL N ω x).symm

/-! ### (c) The zero transfer and the iterated limit -/

/-- **Named analytic input (NOT proved): the zero transfer.** For all large volumes the
zero-transfer mixed covariance has a UV limit `z L`, and `L⁻² z L → 0`. Ward's identity
gives no information at `p = 0` (the chiral symbol vanishes there), so this is the
qualitative clustering of the mixed covariance in finite volume. -/
def GMT20WardZeroTransferLimit (P : GMT20WardTorusParameters) (ω : Bool) : Prop :=
  ∃ z : ℝ → ℂ, (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N 0 ω) atTop (𝓝 (z L))) ∧
    Tendsto (fun L : ℝ => ((L : ℂ) ^ 2)⁻¹ * z L) atTop (𝓝 0)

/-- The Ward coupling product `d a = g/(4πΔ)`. -/
private theorem gmt20Ward_da_eq (P : GMT20WardTorusParameters) :
    ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹ / ((4 * Real.pi : ℝ) : ℂ) *
        ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ) =
      ((P.bareQuartic / (4 * Real.pi * P.discriminant.val) : ℝ) : ℂ) := by
  have hZ : P.wavefunction.val ≠ 0 := P.wavefunction.2.ne'
  have hΔ : P.discriminant.val ≠ 0 := P.discriminant.2.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hZc : ((P.wavefunction.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hZ
  have hΔc : ((P.discriminant.val : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hΔ
  have hπc : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ
  push_cast
  field_simp

private theorem gmt20Ward_da_norm_lt (P : GMT20WardTorusParameters)
    (hτ : |P.bareQuartic| < 4 * Real.pi * P.discriminant.val) :
    ‖((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹ / ((4 * Real.pi : ℝ) : ℂ) *
        ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)‖ < 1 := by
  have hpos : 0 < 4 * Real.pi * P.discriminant.val :=
    mul_pos (by positivity) P.discriminant.2
  rw [gmt20Ward_da_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hpos,
    div_lt_one hpos]
  exact hτ

/-- **The iterated limit of the mixed density covariance from the named inputs.** For the
Gaussian potential and `|τ| = |g|/(4πΔ) < 1`:
`hInv` (eventual absolute convergence of `1/W_{L,N}` at `g`, for all large `L`),
`hBound` (`GMT20WardTransferCoefficientBound` for all large `L`) and `hZero`
(`GMT20WardZeroTransferLimit`) give the iterated limit with the continuum value
`(4π²)⁻¹ ∫ Φ(p) e^{ip·x} dp`, `Φ = gmt20WardSymbol d a`. -/
theorem referenceTwoEdgeCutoffLimit_mixed_gaussian_of_transferInputs
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (ω : Bool) (x : ℝ × ℝ) (hτ : |P.bareQuartic| < 4 * Real.pi * P.discriminant.val)
    (hInv : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N in atTop,
      PowerSeriesEval.AbsConv (gmt20WardPartitionSeries P L hL N)⁻¹ (P.bareQuartic : ℂ))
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
  intro d a
  have hda : ‖d * a‖ < 1 := gmt20Ward_da_norm_lt P hτ
  obtain ⟨z, hz, hzL⟩ := hZero
  set S : ℝ → ℂ := fun L => ∑' k : ℤ × ℤ,
    gmt20WardSymbol d a ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) *
      Complex.exp (Complex.I *
        (momentumPairing ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))) x : ℂ))
  set Φ0 : ℂ := gmt20WardSymbol d a 0
  refine ⟨fun L => (((L : ℝ) : ℂ) ^ 2)⁻¹ * (S L + (z L - Φ0)), ?_, ?_⟩
  · -- the fixed-volume limits
    have hval : Tendsto (fun L : Set.Ici (1 : ℝ) => (L : ℝ)) atTop atTop :=
      tendsto_comp_val_Ici_atTop.mpr tendsto_id
    filter_upwards [hval.eventually hInv, hval.eventually hBound, hval.eventually hz]
      with L hI hB hZL
    have hL : 0 < (L : ℝ) := lt_of_lt_of_le one_pos L.2
    have hL₁ : 1 ≤ (L : ℝ) := L.2
    refine ⟨hL, ?_, ?_⟩
    · filter_upwards [hI hL] with N hN
      exact (gmt20WardConnected_hasSum P L hL N false false 0 0 hN).1
    · obtain ⟨R, A, hR, hA, hb⟩ := hB hL
      have hR0 : 0 < R := lt_of_le_of_lt (abs_nonneg _) hR
      have hq1 : |P.bareQuartic| / R < 1 := (div_lt_one hR0).mpr hR
      set D : ℤ × ℤ → ℝ := fun k => A k * (1 - |P.bareQuartic| / R)⁻¹
      have hD : Summable D := hA.mul_right _
      have hdom : ∀ᶠ N in atTop, ∀ k,
          ‖referenceMixedDensityCutoffTransfer P L hL N k ω‖ ≤ D k := by
        filter_upwards [hI hL, hb] with N hN hbN k
        exact referenceMixedDensityCutoffTransfer_norm_le_of_coefficientBound P L hL N k ω R
          (A k) hR hN (hbN k)
      have hlim (k : ℤ × ℤ) (hk : k ≠ 0) :
          Tendsto (fun N => referenceMixedDensityCutoffTransfer P L hL N k ω) atTop
            (𝓝 (gmt20WardSymbol d a ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))))) := by
        have h := referenceMixedDensityCutoffTransfer_tendsto_ward_of_coefficientBound P hP L hL
          hL₁ k hk ω R (A k) hR (hI hL) (hb.mono fun N hN r => hN k r)
        rw [← gmt20WardSymbol_eq_of_gaussian P hP L k]
        refine h ?_
        rw [P.adaptedPotentialFourier_of_gaussian hP, ← mul_assoc, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) hda
        rw [Real.exp_le_one_iff]
        have : 0 ≤ ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))).1 ^ 2 +
            ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))).2 ^ 2 := by positivity
        linarith
      have h := referenceTwoEdgeCovariance_mixed_tendsto_of_transferLimits P L hL ω x
        (fun k => gmt20WardSymbol d a ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))))
        (z L) D hD hlim (hZL hL) hdom
      have h00 : (2 * Real.pi / (L : ℝ)) • (((0 : ℤ × ℤ).1 : ℝ), ((0 : ℤ × ℤ).2 : ℝ)) =
          (0 : ℝ × ℝ) := by
        simp
      simp only [h00] at h
      exact h
  · -- the large-volume limit
    have hF := gmt20WardFourierSeries_tendsto d a hda x (fun _ => 0) 0 (fun _ => by simp)
    simp only [add_zero] at hF
    have hΦ0 : Tendsto (fun L : ℝ => ((L : ℂ) ^ 2)⁻¹ * Φ0) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => ((L : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
        have h2 : Tendsto (fun L : ℝ => ((L ^ 2)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
        have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
        simp only [Complex.ofReal_zero] at h3
        refine h3.congr fun L => ?_
        simp
      simpa using h1.mul_const Φ0
    have hsum := hF.add (hzL.sub hΦ0)
    rw [sub_zero, add_zero] at hsum
    have hU : Tendsto (fun L : ℝ => ((L : ℂ) ^ 2)⁻¹ * (S L + (z L - Φ0))) atTop
        (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, gmt20WardSymbol d a p *
          Complex.exp (Complex.I * (momentumPairing p x : ℂ)))) :=
      hsum.congr fun L => by simp only [S]; ring
    exact tendsto_comp_val_Ici_atTop.mpr hU

end TiltedIsing.Impl.RG

/-!
## Statements (helpers; no source node is closed by this file)

### `referenceTwoEdgeCovariance_mixed_eq_tsum` (PROVED, exact, every `L > 0, N`) — `hfix` (a)

- `cov_{L,N}(y(x)) = L⁻² Σ'_{k ∈ ℤ²} 1_{-k ∈ D_N} e^{i p_k·x} T_{L,N}(k)`, `p_k = (2π/L)k`: the
 reindexing `k = -q` of `referenceTwoEdgeCovariance_mixed_eq_fourierSum`.
 `referenceDensityTorusDifferenceSet_eventually_mem`: every `k` lies in `D_N` for all large `N`
 (the cutoff is eventually one at each fixed mode).

### `GMT20WardTransferCoefficientBound` (named analytic input; NOT proved) — `hfix` (b)

- `∀ᶠ N, ∀ k r, ‖[gʳ] T_{L,N}(k)‖ Rʳ ≤ A k`, with `|g| < R` and `A` summable on `ℤ²`, at fixed
 `L`. Equivalent up to constants, by the Cauchy estimates, to
 `sup_N sup_{|z| ≤ R'} |T_{L,N}(k; z)| ≤ A' k` (analyticity of the transfers in the coupling on
 a disc independent of `N`, with a bound summable in the transfer). It is part of the
 multiscale construction (GMT20 §4 cites [BFM09, §§3–4] for the existence of the
 cutoff-removed limits); no published statement in exactly this form was located.
- Consequences (PROVED): `referenceMixedDensityCutoffTransfer_norm_le_of_coefficientBound`
 (the domination `‖T_{L,N}(k)‖ ≤ A k (1 - |g|/R)⁻¹`) and
 `referenceMixedDensityCutoffTransfer_tendsto_ward_of_coefficientBound` (the fixed-volume Ward
 limit at each `k ≠ 0`, by Tannery over the orders; the order-by-order limits are the proved
 `hSplit` and chain limits — no coefficientwise limit and no analytic-disc convergence is
 assumed).

### `GMT20WardZeroTransferLimit` (named analytic input; NOT proved) — `hfix` (c), 

- `∃ z: ℝ → ℂ, (∀ᶠ L, ∀ hL, T_{L,N}(0) → z L as N → ∞) ∧ L⁻² z L → 0`. Ward's identity is
 silent at `p = 0` (`D_ω(0) = 0`) and `gmt20WardTransferCoefficient_sub_chain_tendsto_zero`
 needs `k ≠ 0`, so the zero transfer is not reached by the proved chain analysis. Only
 `z L = o(L²)` is needed (the zero mode carries the factor `L⁻²`); this is weaker than the
 boundedness of the earlier `hfix`.

### `referenceTwoEdgeCovariance_mixed_tendsto_of_transferLimits` (PROVED; Tannery over `k`)

- From per-transfer limits `Φ k` (`k ≠ 0`), a zero-transfer limit `z` and a summable
 domination uniform in `N`: `cov_{L,N}(y(x)) → L⁻²(Σ_k Φ k e^{i p_k·x} + (z - Φ 0))`.

### `referenceTwoEdgeCutoffLimit_mixed_gaussian_of_transferInputs` (conditional helper)

- (mixed density term of Lemma 5.52 [`lem:low-momentum-density-comparison`]); iterated limit.
- Hypotheses: `hP` (Gaussian potential), `hτ : |g| < 4πΔ` (`|τ| < 1`),
 `hInv` (eventual absolute convergence of `1/W_{L,N}` at `g`, for all large `L`; see
 `SharpTwoEdgeWardZeroFree` for its zero-free-disc form), `hBound`, `hZero` (above).
- Conclusion: `ReferenceTwoEdgeCutoffLimit P false (!ω) ω (y(x)) ((4π²)⁻¹ ∫ Φ(p) e^{ip·x} dp)`,
 `Φ = gmt20WardSymbol d a`, `d = 1/(4πZ²Δ)`, `a = gZ²` — the whole `hfix` premise of
 `referenceTwoEdgeCutoffLimit_mixed_of_fourierSeries` is discharged from the three named inputs.
-/
