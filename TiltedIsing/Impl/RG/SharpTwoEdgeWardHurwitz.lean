-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardOneDensity
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardInverse
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic

/-! # The fixed-volume reduction by Hurwitz's theorem

At fixed volume `L` the Ward model is a finite Gaussian Grassmann integral, and its
partition function and unnormalized insertions are polynomials in the complex coupling `g`.
If, on a common disc `|g| < R`, the partition polynomials `W_{L,N}` and the unnormalized
mixed insertions `Y_{L,N}` converge locally uniformly as `N → ∞`, and `W_{L,N}` has no zero
there for all large `N`, then:

* `hurwitz_ne_zero` (Hurwitz's theorem, zero-free form): the limit `W_L` has no zero on the
 disc (it is `1` at `g = 0`). Proof by the maximum modulus principle for `1/W_{L,N}` on a small
 circle around a putative zero, which is isolated by the identity theorem;
* `tendstoLocallyUniformlyOn_div`: the normalized insertions `Y_{L,N}/W_{L,N}` converge locally
 uniformly to `Y_L/W_L`;
* `gmt20WardTransferPolynomial_tendstoLocallyUniformlyOn_of_hurwitz`: the mixed transfer
 `T_{L,N}(k; g) = L² Y_{L,N}(g)/W_{L,N}(g)` (the disconnected part vanishes identically,
 `SharpTwoEdgeWardOneDensity`) converges locally uniformly on the disc to a holomorphic limit.

Hurwitz's theorem: A. Hurwitz, *Über die Nullstellen der Bessel'schen Function*, Math. Ann. 33
(1889); standard (e.g. Conway, *Functions of One Complex Variable I*, VII.2.5). The constants
here may depend on `L`.
-/

@[expose] public section

open Filter Topology Metric Set PowerSeries

namespace TiltedIsing.Impl.RG

/-- **Hurwitz's theorem, zero-free form** (PROVED). Locally uniform limits on a connected open
set of holomorphic functions without zeros either vanish identically or have no zeros. -/
theorem hurwitz_ne_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    (hzero : ∀ᶠ n in atTop, ∀ z ∈ U, F n z ≠ 0) {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0 := by
  have hfd : DifferentiableOn ℂ f U := hconv.differentiableOn (Eventually.of_forall hF) hU
  have hfa : AnalyticOnNhd ℂ f U := hfd.analyticOnNhd hU
  intro z₀ hz₀ hf₀
  rcases (hfa z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact hf₁ (hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hz₀ h hz₁)
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r := min ε ε' / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := by rw [hr]; linarith [min_le_left ε ε']
  have hrε' : r < ε' := by rw [hr]; linarith [min_le_right ε ε']
  have hcb : closedBall z₀ r ⊆ U := (closedBall_subset_ball hrε').trans hball
  -- a positive lower bound of `‖f‖` on the circle
  have hsph : (sphere z₀ r).Nonempty := NormedSpace.sphere_nonempty.mpr hr0.le
  obtain ⟨zm, hzm, hmin⟩ := (isCompact_sphere z₀ r).exists_isMinOn hsph
    (hfd.continuousOn.mono ((sphere_subset_closedBall).trans hcb)).norm
  set δ := ‖f zm‖ with hδ
  have hδ0 : 0 < δ := by
    refine norm_pos_iff.mpr (hne ?_ ?_)
    · rw [mem_sphere.mp hzm]; exact hrε
    · refine Set.mem_compl_singleton_iff.mpr fun h' => ?_
      have := mem_sphere.mp hzm
      rw [h', dist_self] at this
      exact hr0.ne this
  -- uniform convergence on the closed ball
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _ hcb
    (isCompact_closedBall z₀ r)
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2) (by positivity)).and
    hzero).exists
  have hFne : ∀ z ∈ closedBall z₀ r, F n z ≠ 0 := fun z hz => hn2 z (hcb hz)
  -- maximum modulus for `1 / F n`
  have hd : DiffContOnCl ℂ (fun z => (F n z)⁻¹) (ball z₀ r) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball z₀ hr0.ne']
    exact ((hF n).mono hcb).inv hFne
  have hbound : ∀ z ∈ frontier (ball z₀ r), ‖(F n z)⁻¹‖ ≤ (δ / 2)⁻¹ := by
    intro z hz
    rw [frontier_ball z₀ hr0.ne'] at hz
    have h1 := hn1 z (sphere_subset_closedBall hz)
    have h2 : δ ≤ ‖f z‖ := hmin hz
    have h3 : δ / 2 ≤ ‖F n z‖ := by
      rw [dist_eq_norm] at h1
      have := norm_sub_norm_le (f z) (F n z)
      linarith
    rw [norm_inv]
    exact inv_anti₀ (by positivity) h3
  have hz0 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hbound
    (subset_closure (mem_ball_self hr0))
  have h1 := hn1 z₀ (mem_closedBall_self hr0.le)
  rw [dist_eq_norm, hf₀, zero_sub, norm_neg] at h1
  have hpos : 0 < ‖F n z₀‖ := norm_pos_iff.mpr (hFne z₀ (mem_closedBall_self hr0.le))
  rw [norm_inv] at hz0
  have := (inv_le_inv₀ hpos (by positivity)).mp hz0
  linarith

/-- **Locally uniform convergence of quotients** (PROVED). If `G_n → g` and `F_n → f` locally
uniformly on an open set where `f` has no zero, then `G_n/F_n → g/f` locally uniformly there. -/
theorem tendstoLocallyUniformlyOn_div {U : Set ℂ} (hU : IsOpen U) {F G : ℕ → ℂ → ℂ}
    {f g : ℂ → ℂ} (hFc : TendstoLocallyUniformlyOn F f atTop U)
    (hGc : TendstoLocallyUniformlyOn G g atTop U) (hfc : ContinuousOn f U)
    (hgc : ContinuousOn g U) (hf : ∀ z ∈ U, f z ≠ 0) :
    TendstoLocallyUniformlyOn (fun n z => G n z / F n z) (fun z => g z / f z) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  have hFu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hFc K hKU hK
  have hGu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hGc K hKU hK
  obtain ⟨zm, hzm, hmin⟩ := hK.exists_isMinOn hKne (hfc.mono hKU).norm
  set δ := ‖f zm‖
  have hδ : 0 < δ := norm_pos_iff.mpr (hf zm (hKU hzm))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((hfc.mono hKU).norm.add (hgc.mono hKU).norm)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M' := max M 0 + 1
  have hM' : 0 < M' := by have := le_max_right M 0; linarith
  set η := min (δ / 2) (ε * δ ^ 2 / (8 * M'))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hFu η hη,
    Metric.tendstoUniformlyOn_iff.mp hGu η hη] with n hFn hGn z hz
  have hfz : δ ≤ ‖f z‖ := hmin hz
  have hbd : ‖f z‖ + ‖g z‖ ≤ M' := by
    have h0 := hM z hz
    simp only [Pi.add_apply, Real.norm_eq_abs] at h0
    have h1 : ‖f z‖ + ‖g z‖ ≤ M := (le_abs_self (‖f z‖ + ‖g z‖)).trans h0
    linarith [le_max_left M 0]
  have hF1 := hFn z hz
  have hG1 := hGn z hz
  rw [dist_eq_norm] at hF1 hG1
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ ε * δ ^ 2 / (8 * M') := min_le_right _ _
  have hFz : δ / 2 ≤ ‖F n z‖ := by
    have := norm_sub_norm_le (f z) (F n z)
    linarith
  have hf0 : f z ≠ 0 := hf z (hKU hz)
  have hF0 : F n z ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [dist_eq_norm, div_sub_div _ _ hf0 hF0, norm_div, norm_mul]
  have hnum : ‖g z * F n z - f z * G n z‖ ≤ M' * η + M' * η := by
    have e : g z * F n z - f z * G n z = g z * (F n z - f z) + f z * (g z - G n z) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_sub_rev (F n z)]
    gcongr
    · linarith [norm_nonneg (f z)]
    · linarith [norm_nonneg (g z)]
  have hden : δ * (δ / 2) ≤ ‖f z‖ * ‖F n z‖ := mul_le_mul hfz hFz (by positivity) (by positivity)
  rw [div_lt_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left hη2 (le_of_lt (by positivity : (0 : ℝ) < 2 * M'))
  have e : 2 * M' * (ε * δ ^ 2 / (8 * M')) = ε * (δ * (δ / 2)) / 2 := by field_simp; ring
  have hpos : 0 < ε * (δ * (δ / 2)) := by positivity
  calc ‖g z * F n z - f z * G n z‖ ≤ M' * η + M' * η := hnum
    _ ≤ ε * (δ * (δ / 2)) / 2 := by linarith
    _ < ε * (δ * (δ / 2)) := by linarith
    _ ≤ ε * (‖f z‖ * ‖F n z‖) := mul_le_mul_of_nonneg_left hden hε.le

/-! ### The fixed-volume reduction for the Ward model -/

/-- The finite Taylor polynomial of a Ward two-source series as a function of the complex
coupling. At `g = λ` it is the unnormalized insertion (`gmt20WardTwoSourceSeries_hasSum`). -/
noncomputable def gmt20WardTwoSourcePolynomial (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2))
    (g : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (gmt20WardExpDegree L hL N), coeff n (gmt20WardTwoSourceSeries P L hL N J A) *
    g ^ n

theorem gmt20WardTwoSourcePolynomial_differentiable (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) (A : Finset (Fin 2)) :
    Differentiable ℂ (gmt20WardTwoSourcePolynomial P L hL N J A) := by
  unfold gmt20WardTwoSourcePolynomial
  fun_prop

theorem gmt20WardTwoSourcePolynomial_empty_zero (P : GMT20WardTorusParameters) (L : ℝ)
    (hL : 0 < L) (N : ℕ) (J : Fin 2 → ReferenceDensityTorusSource) :
    gmt20WardTwoSourcePolynomial P L hL N J ∅ 0 = 1 := by
  unfold gmt20WardTwoSourcePolynomial
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, gmt20WardTwoSourceSeries_empty, coeff_zero_eq_constantCoeff_apply,
      gmt20WardPartitionSeries_constantCoeff]
  · intro m _ hm; rw [zero_pow hm, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-- The mixed transfer sources `(ρ_{!ω}(-k), ρ_ω(k))`. -/
def gmt20WardTransferSources (k : ℤ × ℤ) (ω : Bool) : Fin 2 → ReferenceDensityTorusSource :=
  fun i => if i = 0 then {⟨!ω, -k, 1⟩} else {⟨ω, k, 1⟩}

/-- **The fixed-volume reduction** (PROVED; conditional helper). At fixed `L`, if the partition
polynomials and the unnormalized mixed insertion converge locally uniformly on `|g| < R` as
`N → ∞`, and the partition polynomials have no zero there for all large `N`, then the limit
partition function has no zero on the disc and the transfer function
`g ↦ L² Y_{L,N}(g)/W_{L,N}(g)` converges locally uniformly on the disc. Its one-density part
vanishes identically, so this is the full connected transfer. -/
theorem gmt20WardTransferPolynomial_tendstoLocallyUniformlyOn_of_hurwitz
    (P : GMT20WardTorusParameters) (L : ℝ) (hL : 0 < L) (k : ℤ × ℤ) (ω : Bool) {R : ℝ}
    (hR : 0 < R) {w y : ℂ → ℂ}
    (hW : TendstoLocallyUniformlyOn
      (fun N => gmt20WardTwoSourcePolynomial P L hL N (gmt20WardTransferSources k ω) ∅) w atTop
        (ball 0 R))
    (hY : TendstoLocallyUniformlyOn
      (fun N => gmt20WardTwoSourcePolynomial P L hL N (gmt20WardTransferSources k ω)
        Finset.univ) y atTop (ball 0 R))
    (hZF : ∀ᶠ N in atTop, ∀ g ∈ ball (0 : ℂ) R,
      gmt20WardTwoSourcePolynomial P L hL N (gmt20WardTransferSources k ω) ∅ g ≠ 0) :
    (∀ g ∈ ball (0 : ℂ) R, w g ≠ 0) ∧
      (∀ N, ∀ i : Fin 2,
        gmt20WardTwoSourcePolynomial P L hL N (gmt20WardTransferSources k ω) {i} = 0) ∧
      TendstoLocallyUniformlyOn
        (fun N g => (L : ℂ) ^ 2 *
          (gmt20WardTwoSourcePolynomial P L hL N (gmt20WardTransferSources k ω) Finset.univ g /
            gmt20WardTwoSourcePolynomial P L hL N (gmt20WardTransferSources k ω) ∅ g))
        (fun g => (L : ℂ) ^ 2 * (y g / w g)) atTop (ball 0 R) ∧
      DifferentiableOn ℂ (fun g => (L : ℂ) ^ 2 * (y g / w g)) (ball 0 R) := by
  have hdiff : ∀ N A, DifferentiableOn ℂ
      (gmt20WardTwoSourcePolynomial P L hL N (gmt20WardTransferSources k ω) A) (ball 0 R) :=
    fun N A => (gmt20WardTwoSourcePolynomial_differentiable P L hL N _ A).differentiableOn
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hw0 : w 0 = 1 := by
    have h := hW.tendsto_at h0
    simp only [gmt20WardTwoSourcePolynomial_empty_zero] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hwne := hurwitz_ne_zero isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun N => hdiff N ∅) hW hZF h0 (by rw [hw0]; exact one_ne_zero)
  have hwd : DifferentiableOn ℂ w (ball 0 R) :=
    hW.differentiableOn (Eventually.of_forall fun N => hdiff N ∅) isOpen_ball
  have hyd : DifferentiableOn ℂ y (ball 0 R) :=
    hY.differentiableOn (Eventually.of_forall fun N => hdiff N _) isOpen_ball
  refine ⟨hwne, fun N i => ?_, ?_, ?_⟩
  · funext g
    unfold gmt20WardTwoSourcePolynomial
    have hz : gmt20WardTwoSourceSeries P L hL N (gmt20WardTransferSources k ω) {i} = 0 := by
      fin_cases i
      · exact gmt20WardTwoSourceSeries_singleton_eq_zero P L hL N _ 0 (!ω) (-k)
          (by simp [gmt20WardTransferSources])
      · exact gmt20WardTwoSourceSeries_singleton_eq_zero P L hL N _ 1 ω k
          (by simp [gmt20WardTransferSources])
    simp [hz]
  · have hq := tendstoLocallyUniformlyOn_div isOpen_ball hW hY hwd.continuousOn
      hyd.continuousOn hwne
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hq ⊢
    intro ε hε z hz
    have hL2 : 0 < ‖(L : ℂ) ^ 2‖ := by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]; positivity
    obtain ⟨t, ht, hev⟩ := hq (ε / ‖(L : ℂ) ^ 2‖) (by positivity) z hz
    refine ⟨t, ht, hev.mono fun N hN x hx => ?_⟩
    have := hN x hx
    rw [dist_eq_norm] at this ⊢
    rw [← mul_sub, norm_mul]
    calc ‖(L : ℂ) ^ 2‖ * ‖_‖ < ‖(L : ℂ) ^ 2‖ * (ε / ‖(L : ℂ) ^ 2‖) :=
          mul_lt_mul_of_pos_left this hL2
      _ = ε := by field_simp
  · exact (hyd.div hwd hwne).const_mul _

end TiltedIsing.Impl.RG

/-!
## Statements

### `hurwitz_ne_zero` (PROVED; standard theorem, no project input)
* `U` open, preconnected; `F n` holomorphic on `U`; `F n → f` locally uniformly on `U`; `F n`
  zero-free on `U` for all large `n`; `f z₁ ≠ 0` at one point. Then `f` has no zero on `U`.

### `tendstoLocallyUniformlyOn_div` (PROVED; elementary)

### `gmt20WardTransferPolynomial_tendstoLocallyUniformlyOn_of_hurwitz` (conditional helper)
* Fixed `P, L > 0, k, ω, R > 0`. Premises (the fixed-volume UV input, constants may depend on
  `L`): locally uniform convergence on `|g| < R` of the partition polynomials `W_{L,N}` and of
  the unnormalized mixed insertion `Y_{L,N}`; eventual zero-freeness of `W_{L,N}` on the disc.
* Conclusions: the limit `W_L` is zero-free on the disc (Hurwitz; `W_{L,N}(0) = 1`); the
  one-density polynomials vanish identically; `L² Y_{L,N}/W_{L,N} → L² Y_L/W_L` locally
  uniformly; the limit is holomorphic on the disc.
-/
