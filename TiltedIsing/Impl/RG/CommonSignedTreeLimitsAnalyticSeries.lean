-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsUniformExhaustion

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! # Normal series of Banach-valued analytic terms -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Metric Set
open scoped Topology ENNReal NNReal

variable {I X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]

/-- Iterating the Cauchy bound with a fixed loss of radius per derivative. -/
private theorem norm_iteratedFDeriv_le_of_ball_bound {f : X → Y} {c : X}
    {R M d : ℝ} (hd : 0 < d) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hM : ∀ y ∈ ball c R, ‖f y‖ ≤ M) :
    ∀ (n : ℕ) (r : ℝ), r + n * d ≤ R → ∀ x ∈ ball c r,
      ‖iteratedFDeriv ℂ n f x‖ ≤ M * (2 / d) ^ n := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    simp only [Nat.cast_zero, zero_mul, add_zero] at hr
    simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using
      hM x (ball_subset_ball hr hx)
  | succ n ih =>
    intro r hr x hx
    have hstep : (r + d) + (n : ℝ) * d ≤ R := by
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm, add_left_comm] using hr
    have hsub : r + d ≤ R := hstep.trans' (le_add_of_nonneg_right (by positivity))
    have h := norm_fderiv_le_of_ball_bound (f := iteratedFDeriv ℂ n f)
      (show r < r + d by linarith) hx ((hf.iteratedFDeriv n).differentiableOn.mono
        (ball_subset_ball hsub)) (ih (r + d) hstep)
    rw [norm_fderiv_iteratedFDeriv] at h
    refine h.trans_eq ?_
    rw [show r + d - r = d by ring, pow_succ]
    ring

private noncomputable def ballTaylorSeries (f : X → Y) (c : X) :
    FormalMultilinearSeries ℂ X Y :=
  fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f c

private theorem norm_ballTaylorSeries_le {f : X → Y} {c : X} {R M : ℝ}
    (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (ball c R))
    (hM : ∀ x ∈ ball c R, ‖f x‖ ≤ M) (n : ℕ) :
    ‖ballTaylorSeries f c n‖ ≤ M * (4 * Real.exp 1 / R) ^ n := by
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hR))
  cases n with
  | zero =>
    simpa [ballTaylorSeries] using hM c (mem_ball_self hR)
  | succ n =>
    let k : ℕ := n + 1
    have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
    have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    let d := R / (2 * k)
    have hd : 0 < d := by dsimp [d]; positivity
    have hd' : (k : ℝ) * d = R / 2 := by dsimp [d]; field_simp
    have hbound := norm_iteratedFDeriv_le_of_ball_bound hd hf hM k (R / 2)
      (by rw [hd']; linarith) c (mem_ball_self (half_pos hR))
    change ‖ballTaylorSeries f c k‖ ≤ _
    have he : 2 / d = (4 / R) * k := by
      dsimp [d]
      field_simp
      norm_num
    have hs : Real.exp k = Real.exp 1 ^ k := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [ballTaylorSeries, norm_smul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    calc
      ‖iteratedFDeriv ℂ k f c‖ / k.factorial ≤ M * (2 / d) ^ k / k.factorial :=
        (div_le_div_iff_of_pos_right hfac).2 hbound
      _ = (M * (4 / R) ^ k) * ((k : ℝ) ^ k / k.factorial) := by rw [he, mul_pow]; ring
      _ ≤ (M * (4 / R) ^ k) * Real.exp k :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (k : ℝ) hk.le k) (by positivity)
      _ = _ := by
        rw [hs, mul_assoc, ← mul_pow]
        change M * ((4 / R) * Real.exp 1) ^ k = M * (4 * Real.exp 1 / R) ^ k
        rw [show (4 / R) * Real.exp 1 = 4 * Real.exp 1 / R by ring]

private theorem ballTaylorSeries_hasFPowerSeriesOnBall {f : X → Y} {c : X}
    {R M : ℝ} {r : ℝ≥0} (ht : 0 < r) (htR : (r : ℝ) ≤ R)
    (hf : AnalyticOnNhd ℂ f (ball c R))
    (hcoeff : ∀ n, ‖ballTaylorSeries f c n‖ * (r : ℝ) ^ n ≤ M) :
    HasFPowerSeriesOnBall f (ballTaylorSeries f c) c (r : ℝ≥0∞) := by
  let p := ballTaylorSeries f c
  have hr : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr ht
  have hrad : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound (r := r) M hcoeff
  have hsub : eball c (r : ℝ≥0∞) ⊆ ball c R := by
    rw [Metric.eball_coe]
    exact ball_subset_ball htR
  let g (z : X) := p.sum (z - c)
  have hg : HasFPowerSeriesOnBall g p c (r : ℝ≥0∞) := by
    simpa [g] using ((p.hasFPowerSeriesOnBall (hr.trans_le hrad)).comp_sub c).mono hr hrad
  have hx : c ∈ eball c (r : ℝ≥0∞) := mem_eball_self hr
  obtain ⟨q, _, hq⟩ := hf c (hsub hx)
  have heq : g =ᶠ[𝓝 c] f := by
    filter_upwards [hg.hasFPowerSeriesAt.eventually_hasSum_sub,
      hq.hasFPowerSeriesAt.eventually_hasSum_sub] with z hz hz'
    have hdiag (n : ℕ) : p n (fun _ => z - c) = q n (fun _ => z - c) := by
      rw [show p n = ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f c from rfl,
        ContinuousMultilinearMap.smul_apply,
        hq.iteratedFDeriv_eq_sum_of_completeSpace]
      have hc : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul]
    exact hz.unique (hz'.congr_fun hdiag)
  have hsame := hg.analyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (hf.mono hsub)
    (isConnected_eball hr).isPreconnected hx heq
  exact hg.congr (fun z hz => hsame hz)

private theorem hasSum_diagonal_tsum_of_geometric_bound
    (q : I → FormalMultilinearSeries ℂ X Y) (b : I → ℝ) (hb : Summable b)
    (hb₀ : ∀ i, 0 ≤ b i) {a : ℝ} (ha : 0 < a)
    (hq : ∀ i n, ‖q i n‖ ≤ b i * a ^ n) (y : X) (hy' : ‖y‖ * a < 1) :
    HasSum (fun n => (∑' i, q i n) (fun _ => y))
      (∑' i, ∑' n, q i n (fun _ => y)) := by
  have hqn (n : ℕ) : Summable (fun i => ‖q i n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (hq · n) (hb.mul_right _)
  let u (i : I) (n : ℕ) := q i n (fun _ => y)
  have hu (i n) : ‖u i n‖ ≤ b i * (‖y‖ * a) ^ n := by
    have hh := (q i n).le_opNorm (fun _ => y)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_right (hq i n) (pow_nonneg (norm_nonneg _) _))).trans_eq
      (by rw [mul_assoc, ← mul_pow, mul_comm a])
  have hgeom : Summable (fun n : ℕ => (‖y‖ * a) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hy'
  have hmass : Summable (fun z : I × ℕ => ‖u z.1 z.2‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => hu z.1 z.2)
      ((summable_prod_of_nonneg (fun z => mul_nonneg (hb₀ _) (pow_nonneg (by positivity) _))).2
        ⟨fun i => hgeom.mul_left (b i), by simp_rw [tsum_mul_left]; exact hb.mul_right _⟩)
  have heval (n : ℕ) : (∑' i, q i n) (fun _ => y) = ∑' i, u i n := by
    let ev : (X [×n]→L[ℂ] Y) →L[ℂ] Y :=
      ({ toFun := fun A => A (fun _ => y)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : (X [×n]→L[ℂ] Y) →ₗ[ℂ] Y).mkContinuous
        (∏ _i : Fin n, ‖y‖) (fun A => by
          change ‖A (fun _ => y)‖ ≤ (∏ _i : Fin n, ‖y‖) * ‖A‖
          rw [mul_comm]
          exact A.le_opNorm _)
    exact ev.map_tsum (hqn n).of_norm
  simp_rw [heval]
  rw [← hmass.of_norm.tsum_comm]
  exact hmass.of_norm.prod_symm.prod.hasSum

/-- Normal summability on a complex Banach ball gives a jointly analytic
sum. Cauchy's estimates bound the Taylor coefficients in a common radius,
so exchanging the index and Taylor sums is absolutely summable. -/
theorem analyticAt_tsum_of_ball_envelope {f : I → X → Y} {b : I → ℝ}
    {c : X} {R : ℝ} (hR : 0 < R) (hb : Summable b)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (ball c R))
    (hval : ∀ i x, x ∈ ball c R → ‖f i x‖ ≤ b i) :
    AnalyticAt ℂ (fun x => ∑' i, f i x) c := by
  let a := 4 * Real.exp 1 / R
  let t := a⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have ht : 0 < t := inv_pos.mpr ha
  have htR : t ≤ R := by
    dsimp [t, a]
    rw [inv_div, div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hR.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
  let q (i : I) := ballTaylorSeries (f i) c
  let p : FormalMultilinearSeries ℂ X Y := fun n => ∑' i, q i n
  have hb₀ (i : I) : 0 ≤ b i := (norm_nonneg _).trans (hval i c (mem_ball_self hR))
  have hq (i : I) (n : ℕ) : ‖q i n‖ ≤ b i * a ^ n :=
    norm_ballTaylorSeries_le hR (hf i) (hval i) n
  have hqa (i : I) (n : ℕ) : ‖q i n‖ * t ^ n ≤ b i := by
    refine (mul_le_mul_of_nonneg_right (hq i n) (pow_nonneg ht.le _)).trans_eq ?_
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, mul_one]
  have hqn (n : ℕ) : Summable (fun i => ‖q i n‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (hq · n) (hb.mul_right _)
  have hp (n : ℕ) : ‖p n‖ * t ^ n ≤ ∑' i, b i := by
    refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hqn n))
      (pow_nonneg ht.le _)).trans ?_
    rw [← tsum_mul_right]
    exact ((hqn n).mul_right _).tsum_le_tsum (fun i => hqa i n) hb
  let T : ℝ≥0 := ⟨t, ht.le⟩
  have ht₀ : 0 < T := ht
  have hseries i := ballTaylorSeries_hasFPowerSeriesOnBall ht₀ htR (hf i) (hqa i)
  have hr : 0 < (T : ℝ≥0∞) := ENNReal.coe_pos.mpr ht₀
  refine ⟨p, (T : ℝ≥0∞), p.le_radius_of_bound (r := T) _ hp, hr, ?_⟩
  intro y hy
  have hy' : ‖y‖ * a < 1 := by
    have hyBall := hy
    rw [Metric.eball_coe, mem_ball_zero_iff] at hyBall
    have hya : ‖y‖ < 1 / a := by
      change ‖y‖ < a⁻¹ at hyBall
      rw [one_div]
      exact hyBall
    exact (lt_div_iff₀ ha).mp hya
  have hid (i : I) : (∑' n, q i n (fun _ => y)) = f i (c + y) :=
    ((hseries i).hasSum hy).tsum_eq
  rw [← tsum_congr hid]
  exact hasSum_diagonal_tsum_of_geometric_bound q b hb hb₀ ha hq y hy'

/-- A common value envelope on the wider ball pays both normal series
on the interior ball. Root cutoffs may be any cofinal family of finite
sets of addresses. -/
theorem NormallyRepresents.of_wide_ball_envelope {f : I → X → Y} {b : I → ℝ}
    {c : X} {r R : ℝ} (hr : r < R) (hb : Summable b)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) (ball c R))
    (hval : ∀ i x, x ∈ ball c R → ‖f i x‖ ≤ b i) :
    NormallyRepresents (ball c r) f (fun x => ∑' i, f i x) := by
  have hsubset := ball_subset_ball (x := c) hr.le
  have hbval i x hx := hval i x (hsubset hx)
  have hbd (i : I) (x : X) (hx : x ∈ ball c r) :
      ‖fderiv ℂ (f i) x‖ ≤ (2 / (R - r)) * b i := by
    have hz := norm_fderiv_le_of_ball_bound hr hx (hf i).differentiableOn (hval i)
    convert hz using 1 <;> ring
  have hb' : Summable (fun i => (2 / (R - r)) * b i) := hb.mul_left _
  have han : AnalyticOnNhd ℂ (fun x => ∑' i, f i x) (ball c r) := by
    intro x hx
    have hlocal : ball x (R - r) ⊆ ball c R := by
      intro y hy
      rw [mem_ball] at hx hy ⊢
      exact (dist_triangle y x c).trans_lt (by linarith)
    exact analyticAt_tsum_of_ball_envelope (sub_pos.mpr hr) hb
      (fun i => (hf i).mono hlocal) (fun i y hy => hval i y (hlocal hy))
  have hv := tendstoUniformlyOn_tsum hb hbval
  have hd := tendstoUniformlyOn_tsum hb' hbd
  have hs (x : X) (hx : x ∈ ball c r) : HasSum (fun i => f i x) (∑' i, f i x) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbval i x hx) hb).of_norm.hasSum
  have he (x : X) (hx : x ∈ ball c r) :
      fderiv ℂ (fun y => ∑' i, f i y) x = ∑' i, fderiv ℂ (f i) x := by
    apply HasFDerivAt.fderiv
    exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hd
      (fun F y hy => HasFDerivAt.fun_sum
        (fun i _ => (hf i y (hsubset hy)).differentiableAt.hasFDerivAt)) hs hx
  have hd' : TendstoUniformlyOn
      (fun F : Finset I => fun x => ∑ i ∈ F, fderiv ℂ (f i) x)
      (fderiv ℂ (fun y => ∑' i, f i y)) atTop (ball c r) :=
    hd.congr_right fun x hx => (he x hx).symm
  refine ⟨⟨b, hb, hbval⟩, ⟨_, hb', hbd⟩, fun i => (hf i).mono hsubset, han, hv, hd', ?_⟩
  intro x hx
  refine ⟨hs x hx, ?_⟩
  rw [he x hx]
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbd i x hx) hb').of_norm.hasSum

end TiltedIsing.Impl.RG.Packet3
