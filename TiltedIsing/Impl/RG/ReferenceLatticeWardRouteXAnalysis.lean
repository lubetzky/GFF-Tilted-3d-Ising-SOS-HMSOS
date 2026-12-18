-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardFreeEnergy
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Power-series analysis for the general-lattice Ward limit

These are the shape-independent analytic steps of the square route-X proof.
They convert coefficient convergence and a convergent formal logarithm into
uniform convergence and eventual zero-freeness on smaller discs.
-/

@[expose] public section

open Filter Topology Metric PowerSeries

namespace TiltedIsing.Impl.RG

open PowerSeriesEval

namespace ReferenceLatticePowerSeriesEval

/-- **Cauchy's estimate for the coefficients** (PROVED). If `Σ aₙ zⁿ` converges absolutely at
radius `R > ρ > 0` and its sum is bounded by `C` on the circle `|z| = ρ`, then `|aₙ| ρⁿ ≤ C`. -/
theorem norm_coeff_mul_pow_le_of_sphere (f : PowerSeries ℂ) {ρ R : ℝ} (hρ : 0 < ρ)
    (hρR : ρ < R) (hf : AbsConv f R) {C : ℝ}
    (hC : ∀ z : ℂ, ‖z‖ = ρ → ‖∑' n, coeff n f * z ^ n‖ ≤ C) (n : ℕ) :
    ‖coeff n f‖ * ρ ^ n ≤ C := by
  set c : ℕ → ℂ := fun n => coeff n f with hc
  set p := FormalMultilinearSeries.ofScalars ℂ c with hp
  have hR0 : 0 < R := hρ.trans hρR
  set Rn : NNReal := R.toNNReal with hRn
  have hRn' : (Rn : ℝ) = R := Real.coe_toNNReal R hR0.le
  have hrad : (Rn : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_bound (∑' m, ‖coeff m f * (R : ℂ) ^ m‖) fun m => ?_
    have h1 : ‖p m‖ = ‖c m‖ := FormalMultilinearSeries.ofScalars_norm ℂ c m
    rw [h1, hRn']
    have h2 := hf.le_tsum m (fun _ _ => norm_nonneg _)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR0] at h2
    exact h2
  have hpos : 0 < p.radius :=
    lt_of_lt_of_le (by rw [ENNReal.coe_pos, hRn, Real.toNNReal_pos]; exact hR0) hrad
  have hps := p.hasFPowerSeriesOnBall hpos
  have hsum (z : ℂ) : p.sum z = ∑' n, coeff n f * z ^ n := by
    change FormalMultilinearSeries.ofScalarsSum c z = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    simp only [smul_eq_mul, hc]
  have hder : iteratedDeriv n p.sum 0 = (n.factorial : ℂ) * c n := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hps.factorial_smul 1 n,
      FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul]
  have hdc : DiffContOnCl ℂ p.sum (ball 0 ρ) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball 0 hρ.ne']
    refine hps.differentiableOn.mono fun z hz => ?_
    have hz' : ‖z‖ ≤ ρ := by simpa using hz
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    refine lt_of_lt_of_le ?_ hrad
    rw [← ENNReal.ofReal_coe_nnreal, hRn']
    exact (ENNReal.ofReal_lt_ofReal_iff hR0).2 (lt_of_le_of_lt hz' hρR)
  have hC' : ∀ z ∈ sphere (0 : ℂ) ρ, ‖p.sum z‖ ≤ C := fun z hz => by
    rw [hsum]; exact hC z (by simpa using hz)
  have key := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ hdc hC'
  rw [hder, norm_mul, Complex.norm_natCast] at key
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hρn : 0 < ρ ^ n := pow_pos hρ n
  rw [mul_div_assoc, mul_le_mul_iff_of_pos_left hfac, le_div_iff₀ hρn] at key
  exact key

/-- **Uniform convergence from coefficientwise convergence** (PROVED). If `aₙ(N) → φₙ` for
every `n` and `|aₙ(N)| γⁿ ≤ B` for all `N, n`, then `Σ aₙ(N) zⁿ → Σ φₙ zⁿ` uniformly on the
closed disc of radius `ρ < γ`. -/
theorem tendstoUniformlyOn_tsum_coeff {f : ℕ → PowerSeries ℂ} {φ : ℕ → ℂ} {ρ γ B : ℝ}
    (hρ : 0 ≤ ρ) (hργ : ρ < γ) (hB : ∀ N n, ‖coeff n (f N)‖ * γ ^ n ≤ B)
    (hφ : ∀ n, Tendsto (fun N => coeff n (f N)) atTop (𝓝 (φ n))) :
    TendstoUniformlyOn (fun N z => ∑' n, coeff n (f N) * z ^ n)
      (fun z => ∑' n, φ n * z ^ n) atTop (closedBall 0 ρ) := by
  have hγ : 0 < γ := lt_of_le_of_lt hρ hργ
  set q := ρ / γ with hq
  have hq0 : 0 ≤ q := div_nonneg hρ hγ.le
  have hq1 : q < 1 := (div_lt_one hγ).2 hργ
  have hφB (n : ℕ) : ‖φ n‖ * γ ^ n ≤ B :=
    le_of_tendsto' (((hφ n).norm).mul_const _) fun N => hB N n
  have hterm (a : ℂ) (n : ℕ) (ha' : ‖a‖ * γ ^ n ≤ B) (z : ℂ) (hz : ‖z‖ ≤ ρ) :
      ‖a * z ^ n‖ ≤ B * q ^ n := by
    rw [norm_mul, norm_pow, hq, div_pow]
    have hγn : 0 < γ ^ n := pow_pos hγ n
    calc ‖a‖ * ‖z‖ ^ n ≤ ‖a‖ * ρ ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n) (norm_nonneg _)
      _ = ‖a‖ * γ ^ n * (ρ ^ n / γ ^ n) := by field_simp
      _ ≤ B * (ρ ^ n / γ ^ n) := mul_le_mul_of_nonneg_right ha' (by positivity)
  have hgeo : Summable fun n : ℕ => 2 * B * q ^ n :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left _
  have hsumN (N : ℕ) (z : ℂ) (hz : ‖z‖ ≤ ρ) : Summable fun n => coeff n (f N) * z ^ n :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left B)
      fun n => hterm _ n (hB N n) z hz
  have hsumφ (z : ℂ) (hz : ‖z‖ ≤ ρ) : Summable fun n => φ n * z ^ n :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left B)
      fun n => hterm _ n (hφB n) z hz
  set 𝓕 : Filter (ℕ × ℂ) := atTop ×ˢ 𝓟 (closedBall 0 ρ)
  set G : ℕ × ℂ → ℕ → ℂ := fun x n => (coeff n (f x.1) - φ n) * x.2 ^ n
  have h𝓕 : ∀ᶠ x in 𝓕, x.2 ∈ closedBall (0 : ℂ) ρ := tendsto_snd (mem_principal_self _)
  have hG : Tendsto (fun x => ∑' n, G x n) 𝓕 (𝓝 (∑' n : ℕ, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence hgeo (fun n => ?_) ?_
    · have h1 : Tendsto (fun x : ℕ × ℂ => ‖coeff n (f x.1) - φ n‖ * ρ ^ n) 𝓕 (𝓝 0) := by
        have : Tendsto (fun N => ‖coeff n (f N) - φ n‖ * ρ ^ n) atTop (𝓝 0) := by
          have := ((hφ n).sub_const (φ n)).norm.mul_const (ρ ^ n)
          simpa using this
        exact this.comp tendsto_fst
      refine squeeze_zero_norm' ?_ h1
      filter_upwards [h𝓕] with x hx
      have hx' : ‖x.2‖ ≤ ρ := by simpa using hx
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' n) (norm_nonneg _)
    · filter_upwards [h𝓕] with x hx n
      have hx' : ‖x.2‖ ≤ ρ := by simpa using hx
      have h1 := hterm _ n (hB x.1 n) x.2 hx'
      have h2 := hterm _ n (hφB n) x.2 hx'
      calc ‖G x n‖ = ‖coeff n (f x.1) * x.2 ^ n - φ n * x.2 ^ n‖ := by
            simp only [G, sub_mul]
        _ ≤ ‖coeff n (f x.1) * x.2 ^ n‖ + ‖φ n * x.2 ^ n‖ := norm_sub_le _ _
        _ ≤ 2 * B * q ^ n := by linarith
  rw [tsum_zero] at hG
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hev := hG (Metric.ball_mem_nhds (0 : ℂ) hε)
  rw [Filter.mem_map] at hev
  have hev2 : ∀ᶠ x in atTop ×ˢ 𝓟 (closedBall (0 : ℂ) ρ), ‖∑' n, G x n‖ < ε := by
    filter_upwards [hev] with x hx
    simpa using hx
  have hev' : ∀ᶠ N in atTop, ∀ z ∈ closedBall (0 : ℂ) ρ, ‖∑' n, G (N, z) n‖ < ε :=
    Filter.eventually_prod_principal_iff.1 hev2
  filter_upwards [hev'] with N hN z hz
  have hz' : ‖z‖ ≤ ρ := by simpa using hz
  rw [dist_eq_norm, norm_sub_rev, ← (hsumN N z hz').tsum_sub (hsumφ z hz')]
  simpa [G, sub_mul] using hN z hz

/-- **No zero from a convergent logarithm** (PROVED). Let `f` be a power series with `f(0) = 1`
whose Taylor series and whose formal logarithm `logOf f` converge absolutely at every
`‖g‖ < ε`. Then `Σ [gⁿ] f · gⁿ ≠ 0` for `‖g‖ < ε`. -/
theorem tsum_ne_zero_of_logOf_absConv (f : PowerSeries ℂ) (h0 : constantCoeff f = 1) (ε : ℝ)
    (hfa : ∀ g : ℂ, ‖g‖ < ε → AbsConv f g)
    (hlog : ∀ g : ℂ, ‖g‖ < ε → AbsConv (logOf f) g) (g : ℂ) (hg : ‖g‖ < ε) :
    ∑' n, coeff n f * g ^ n ≠ 0 := by
  obtain ⟨r, hgr, hrε⟩ := exists_between hg
  obtain ⟨r', hrr', hr'ε⟩ := exists_between hrε
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg g) hgr
  have hr'0 : 0 < r' := hr.trans hrr'
  have hr'n : ‖(r' : ℂ)‖ < ε := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'0]; exact hr'ε
  have hℓ : AbsConv (logOf f) (r' : ℂ) := hlog _ hr'n
  have hfr : AbsConv f (r' : ℂ) := hfa _ hr'n
  set U := Metric.ball (0 : ℂ) r
  set F : ℂ → ℂ := fun w => ∑' n, coeff n f * w ^ n
  set G : ℂ → ℂ := fun w => ∑' n, coeff n (logOf f) * w ^ n
  have hder (w : ℂ) (hw : w ∈ U) :
      HasDerivAt (fun w => F w * Complex.exp (-G w)) 0 w := by
    have hw' : ‖w‖ < r := by simpa [U] using hw
    obtain ⟨hFd, hFa⟩ := hasDerivAt_tsum_coeff f hr hrr' hfr hw'
    obtain ⟨hGd, hGa⟩ := hasDerivAt_tsum_coeff (logOf f) hr hrr' hℓ hw'
    have hfw : AbsConv f w := hfa w (by linarith)
    have hprod := (hasSum_mul hGa hfw hGa.of_norm.hasSum hfw.of_norm.hasSum).2
    rw [derivative_logOf_mul f h0] at hprod
    have hkey : (∑' n, coeff n (d⁄dX (logOf f)) * w ^ n) * F w =
        ∑' n, coeff n (d⁄dX f) * w ^ n := hprod.tsum_eq.symm
    have := hFd.mul (hGd.neg.cexp)
    convert this using 1
    rw [← hkey]
    ring
  have hdiff : DifferentiableOn ℂ (fun w => F w * Complex.exp (-G w)) U :=
    fun w hw => (hder w hw).differentiableAt.differentiableWithinAt
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected hdiff (fun w hw => (hder w hw).deriv)
    (Metric.mem_ball_self hr) (show g ∈ U by simpa [U] using hgr)
  have hF0 : F 0 = 1 := by
    simp only [F]
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff_apply, h0]
    · intro n hn; simp [zero_pow hn]
  have hG0 : G 0 = 0 := by
    simp only [G]
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf h0]
    · intro n hn; simp [zero_pow hn]
  rw [hF0, hG0, neg_zero, Complex.exp_zero, mul_one] at hconst
  intro hzero
  change F g = 0 at hzero
  rw [hzero, zero_mul] at hconst
  exact one_ne_zero hconst

/-- The recursion `(log f)' · f = f'` at the coefficient level, solved for the top coefficient
of `(log f)'`. -/
private theorem coeff_derivative_logOf_eq (f : PowerSeries ℂ) (h0 : constantCoeff f = 1)
    (n : ℕ) :
    coeff n (d⁄dX (logOf f)) = coeff n (d⁄dX f) -
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (n, 0),
        coeff p.1 (d⁄dX (logOf f)) * coeff p.2 f := by
  have h := congrArg (coeff n) (derivative_logOf_mul f h0)
  rw [coeff_mul, ← Finset.add_sum_erase _ _ (show ((n, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)] at h
  rw [← h, coeff_zero_eq_constantCoeff_apply, h0, mul_one]
  ring

private theorem lt_of_mem_erase_antidiagonal {n : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (n, 0)) : p.1 < n := by
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.1 hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hmem
  by_contra h
  apply hne
  ext <;> simp <;> omega

/-- **Continuity of the formal logarithm in the coefficients** (PROVED). -/
theorem tendsto_coeff_logOf {F : ℕ → PowerSeries ℂ} {f : PowerSeries ℂ}
    (hF0 : ∀ N, constantCoeff (F N) = 1) (h0 : constantCoeff f = 1)
    (hF : ∀ m, Tendsto (fun N => coeff m (F N)) atTop (𝓝 (coeff m f))) (m : ℕ) :
    Tendsto (fun N => coeff m (logOf (F N))) atTop (𝓝 (coeff m (logOf f))) := by
  have hd : ∀ n, Tendsto (fun N => coeff n (d⁄dX (logOf (F N)))) atTop
      (𝓝 (coeff n (d⁄dX (logOf f)))) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      simp_rw [coeff_derivative_logOf_eq _ (hF0 _) n, coeff_derivative_logOf_eq f h0 n]
      refine Tendsto.sub ?_ (tendsto_finsetSum _ fun p hp =>
        (ih p.1 (lt_of_mem_erase_antidiagonal hp)).mul (hF p.2))
      simp_rw [coeff_derivative]
      exact (hF (n + 1)).mul_const _
  cases m with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, constantCoeff_logOf (hF0 _),
      constantCoeff_logOf h0]
    exact tendsto_const_nhds
  | succ n =>
    have h1 (g : PowerSeries ℂ) :
        coeff (n + 1) (logOf g) = coeff n (d⁄dX (logOf g)) / ((n : ℂ) + 1) := by
      rw [coeff_derivative]
      field_simp
    simp_rw [h1]
    exact (hd n).div_const _

/-- **Coefficient convergence from the logarithm** (PROVED). If the coefficients of the formal
logarithms of power series with constant term `1` converge, so do their coefficients. -/
theorem exists_tendsto_coeff_of_logOf {F : ℕ → PowerSeries ℂ}
    (hF0 : ∀ N, constantCoeff (F N) = 1)
    (hℓ : ∀ m, ∃ a, Tendsto (fun N => coeff m (logOf (F N))) atTop (𝓝 a)) (m : ℕ) :
    ∃ a, Tendsto (fun N => coeff m (F N)) atTop (𝓝 a) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      exact ⟨1, by simp only [coeff_zero_eq_constantCoeff_apply, hF0]; exact tendsto_const_nhds⟩
    | succ n =>
      have hrec (N : ℕ) : coeff (n + 1) (F N) = (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          coeff (p.1 + 1) (logOf (F N)) * ((p.1 : ℂ) + 1) * coeff p.2 (F N)) /
            ((n : ℂ) + 1) := by
        have h := congrArg (coeff n) (derivative_logOf_mul (F N) (hF0 N))
        rw [coeff_mul, coeff_derivative] at h
        simp_rw [coeff_derivative] at h
        rw [h]
        field_simp
      have hlim : ∃ a, Tendsto (fun N => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          coeff (p.1 + 1) (logOf (F N)) * ((p.1 : ℂ) + 1) * coeff p.2 (F N)) atTop (𝓝 a) := by
        choose ℓ hℓ' using hℓ
        have hp2 (p : ℕ × ℕ) (hp : p ∈ Finset.HasAntidiagonal.antidiagonal n) :
            ∃ a, Tendsto (fun N => coeff p.2 (F N)) atTop (𝓝 a) :=
          ih p.2 (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega)
        choose! b hb using hp2
        exact ⟨_, tendsto_finsetSum _ fun p hp =>
          ((hℓ' (p.1 + 1)).mul_const _).mul (hb p hp)⟩
      obtain ⟨a, ha⟩ := hlim
      exact ⟨a / ((n : ℂ) + 1), by simp_rw [hrec]; exact ha.div_const _⟩

/-- **Evaluation of the formal inverse** (PROVED). -/
theorem tsum_inv_mul_tsum_eq_one {f : PowerSeries ℂ} (h0 : constantCoeff f ≠ 0) {z : ℂ}
    (hf : AbsConv f z) (hi : AbsConv f⁻¹ z) :
    (∑' n, coeff n f⁻¹ * z ^ n) * (∑' n, coeff n f * z ^ n) = 1 := by
  have h := (hasSum_mul hi hf hi.of_norm.hasSum hf.of_norm.hasSum).2
  rw [PowerSeries.inv_mul_cancel _ h0] at h
  exact h.unique (hasSum_one z)

/-- With constant term one, a geometric coefficient bound controls the distance
of the power-series evaluation from one. -/
theorem norm_tsum_sub_one_le_of_coeff_bound (f : PowerSeries ℂ) (h0 : constantCoeff f = 1)
    {γ B : ℝ} (hγ : 0 < γ) (hB : ∀ n, ‖coeff n f‖ * γ ^ n ≤ B) (z : ℂ) (hz : ‖z‖ < γ) :
    ‖∑' n, coeff n f * z ^ n - 1‖ ≤ B * (‖z‖ / γ) / (1 - ‖z‖ / γ) := by
  set q := ‖z‖ / γ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hγ).2 hz
  have hterm (n : ℕ) : ‖coeff n f * z ^ n‖ ≤ B * q ^ n := by
    rw [norm_mul, norm_pow, hq, div_pow]
    have hγn : 0 < γ ^ n := pow_pos hγ n
    calc ‖coeff n f‖ * ‖z‖ ^ n = ‖coeff n f‖ * γ ^ n * (‖z‖ ^ n / γ ^ n) := by field_simp
      _ ≤ B * (‖z‖ ^ n / γ ^ n) := mul_le_mul_of_nonneg_right (hB n) (by positivity)
  have hsum : Summable fun n => coeff n f * z ^ n :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq0 hq1).mul_left B) hterm
  rw [hsum.tsum_eq_zero_add, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, h0,
    add_sub_cancel_left]
  have hsum' : Summable fun n => B * q ^ (n + 1) :=
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (B * q)).congr fun n => by ring
  calc ‖∑' n, coeff (n + 1) f * z ^ (n + 1)‖ ≤ ∑' n, B * q ^ (n + 1) :=
        tsum_of_norm_bounded hsum'.hasSum fun n => hterm (n + 1)
    _ = B * q / (1 - q) := by
        rw [show (fun n => B * q ^ (n + 1)) = fun n => B * q * q ^ n by funext n; ring,
          tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

end ReferenceLatticePowerSeriesEval

end TiltedIsing.Impl.RG

