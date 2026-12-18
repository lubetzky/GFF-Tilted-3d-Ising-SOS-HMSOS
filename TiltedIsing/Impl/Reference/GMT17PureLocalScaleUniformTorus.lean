-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import Mathlib.Tactic

/-!
# Scale-uniform single-scale propagators on the torus

The scale-`k` analogues
of `norm_positionPropagator_zero_le_pow`, `norm_positionPropagator_sub_planar_le`,
`continuous_planarShell` and `shellGridDecay_of_norm_lt_one`, with the dimensional dependence on
the scale made explicit and the constants UNIFORM in the scale `k`, in the volume `L`, in the
sample grid and in the absorbed ratio `‖z‖ ≤ ρ` (`ρ > 0` depends on `P`, `c₀` and the decay
order). This is the propagator bound of the multiscale analysis,
`|g^{(h)}(x)| ≤ C_N 2^{h}(1 + 2^{h}|x|)^{-N}`, `h = -k` (GMT17 §6.1, A. Giuliani,
V. Mastropietro, F. L. Toninelli, arXiv:1406.7710; BM04 §2, G. Benfatto, V. Mastropietro,
arXiv:cond-mat/0303319), in its finite-volume form with circle distances and image sums
(GMT20 App. B, arXiv:1904.07526, eq. (B.9)).

Method. The torus propagator of `m_{k,n}` is the antiperiodic image sum of its planar transform
(`irModeSum_eq_image`), which is `2^{-k} m_{0,n}^∨(2^{-k}·)` (`planarPower_scale`). Hence the image
sum at period `L` and point `x` is `2^{-k}` times an image sum at period `ℓ = L/2^k` and point
`2^{-k}x`; for `ℓ ≤ π/c₀` no antiperiodic mode meets the shell and the propagator vanishes
(`powerPropagator_eq_zero`); for `ℓ > π/c₀` the image rows are bounded by `2 + 2c₀/π`. The decay
constants of `m_{0,n}` grow like `Bⁿ` (`planarPower_decay`), so the geometric series in `z`
(`hasSum_positionPropagator`, `hasSum_planarShell`) converges for `‖z‖ ≤ 1/(2B)`.

## Statement (all PROVEN; premise `0 < c₀` only; quantifiers: constants first, then
`z`, `k`, `L`, `N`, `ω`, points)

* `norm_powerPropagator_le`: `∀ q, ∃ K B, ∀ n k L > 0 ω x`,
 `‖G^{[n]}_{k,L}(x)‖ (1+cd_L(x₁)/2^k)^q (1+cd_L(x₂)/2^k)^q ≤ K Bⁿ / 2^k`.
* `norm_positionPropagator_le_scale`: `∀ q, ∃ ρ ∈ (0,1/2], K, ∀ ‖z‖ ≤ ρ, ∀ k, L > 0, ω, x`,
 `‖G^{(k,z)}_L(x)‖ (1+cd_L(x₁)/2^k)^q (1+cd_L(x₂)/2^k)^q ≤ K / 2^k`
 (scale-`k` analogue of `norm_positionPropagator_zero_le_pow`).
* `hasSum_planarShell` (premise also `‖z‖ < 1`): the planar transform of the absorbed multiplier
 is `Σ_n (1+z)(-z)ⁿ m_{k,n}^∨` (dominated convergence).
* `norm_planarShell_le_scale`: `∀ q, ∃ ρ K, ∀ ‖z‖ ≤ ρ, k, ω, y`,
 `‖Ĝ^{(k,z)}(y)‖ (1+|y₁|/2^k)^q (1+|y₂|/2^k)^q ≤ K / 2^k`.
* `continuous_planarShell_scale` (premise also `‖z‖ < 1`): `Ĝ^{(k,z)}` is continuous
 (scale-`k` analogue of `continuous_planarShell`).
* `norm_powerPropagator_sub_planar_le`, `norm_positionPropagator_sub_planar_le_scale`:
 `∃ ρ C, ∀ ‖z‖ ≤ ρ, k, L > 0, ω, x` with `|x₁|, |x₂| ≤ L/2`,
 `‖G^{(k,z)}_L(x) - Ĝ^{(k,z)}(x)‖ ≤ C 2^k / L²` (scale-`k` analogue of
 `norm_positionPropagator_sub_planar_le`, now uniform in `k` and `z`).
* `norm_positionPropagator_le_imageRow_scale`: `‖G^{(k,z)}_L(x)‖ ≤ K 2^{-k} R_ℓ(x₁/2^k) R_ℓ(x₂/2^k)`,
 `ℓ = L/2^k`, `R_ℓ` the image row.
* `shellGridDecay_scale`: `∃ ρ D, ∀ ‖z‖ ≤ ρ, k, L > 0, N > 0` with `L ≤ N π/c₀`, `ω`, `j`,
 `(L/N)² Σ_{j'} (‖G^{(k,z)}_L(x_{j'} - x_j)‖ + ‖G^{(k,z)}_L(x_j - x_{j'})‖) ≤ D 2^k`
 (scale-`k` analogue of `shellGridDecay_of_norm_lt_one`, the tree-line `ℓ¹` bound).
* `shellGridDecay_moment_scale`: `∀ p, ∃ ρ D`, the same with each term weighted by
 `(1 + cd_L(d₁)/2^k)^p (1 + cd_L(d₂)/2^k)^p` (moment-weighted tree lines, for the localization
 remainders and the gradient readouts at scale `k`); both grid bounds are instances of
 `gridSum_le_of_imageRow` (any `F ≤ K 2^{-k} R_ℓ R_ℓ` has symmetrised grid sum `≤ 2K(2(1+π/c₀))² 2^k`),
 with `latticeWeight_circDist_le_imageRow'` (`(1+cd_ℓ(u))^{-2} ≤ R_ℓ(u)`).
* `positionPropagator_scale` (premises `0 < c₀`, `L > 0`; any `z`): EXACT self-similarity
 `G^{(k,z)}_L(x) = 2^{-k} G^{(0,z)}_{L/2^k}(2^{-k}x)`; with `shellMultiplier_scale`
 (`f̃_k/D̄(q) = 2^k f̃_0/D̄(2^k q)`), `adaptedMode_div_two_pow`, `irModes_div_two_pow_subset`.
* Helpers: `circDist_div` (`cd_{L/a}(s/a) = cd_L(s)/a`), `imageRow_le_of_pos`
 (`R_L ≤ 2 + 2/L`), `powerPropagator_eq_zero`, `powerPropagator_eq_image`,
 `norm_le_of_hasSum_geometric`, `norm_powerMultiplier_le`, `le_two_pow_mul_planeNorm_adaptedMode`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-! ### Circle distances and image rows at every period -/

theorem circDist_div (L s : ℝ) {a : ℝ} (ha : 0 < a) :
    circDist (L / a) (s / a) = circDist L s / a := by
  unfold circDist
  rw [div_eq_inv_mul (⨅ m : ℤ, |s - L * m|), Real.mul_iInf_of_nonneg (inv_nonneg.mpr ha.le)]
  congr 1
  funext m
  rw [show s / a - L / a * m = a⁻¹ * (s - L * m) by field_simp, abs_mul,
    abs_of_pos (inv_pos.mpr ha)]

theorem imageRow_le_of_pos {L : ℝ} (hL : 0 < L) (y : ℝ) : imageRow L y ≤ 2 + 2 / L := by
  obtain ⟨hs, hle⟩ := latticeWeight_int_sum y hL
  have heq : ∀ z : ℤ, latticeWeight (L * z - y) = latticeWeight (y - L * z) := by
    intro z; rw [← latticeWeight_neg]; ring_nf
  have hrow : L * imageRow L y ≤ 2 * (1 + L) := by
    rw [imageRow, ← tsum_mul_left]
    simpa only [heq] using hle
  have h2 : imageRow L y ≤ 2 * (1 + L) / L := by
    rw [le_div_iff₀ hL]; linarith
  refine h2.trans (le_of_eq ?_)
  field_simp
  ring

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-! ### The power propagators on the torus -/

/-- Below the volume scale every antiperiodic mode lies outside the scale-`k` shell (PROVEN): if
`L/2^k ≤ π/c₀`, then `2^k |q_n| ≥ c₀` for every mode `n`. -/
theorem le_two_pow_mul_planeNorm_adaptedMode (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    (hsmall : L / 2 ^ k ≤ Real.pi / c0) (m : ℤ × ℤ) :
    c0 ≤ 2 ^ k * planeNorm (adaptedMode L m) := by
  have hhalf : (1 / 2 : ℝ) ≤ |(m.1 : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 m.1 with h | h
    · have : (0 : ℝ) ≤ m.1 := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
    · have : (m.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [abs_of_neg (by linarith)]; linarith
  have h1 : Real.pi / L ≤ planeNorm (adaptedMode L m) := by
    refine le_trans ?_ (abs_fst_le_planeNorm _)
    simp only [adaptedMode]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / L)]
    calc Real.pi / L = 2 * Real.pi / L * (1 / 2) := by ring
      _ ≤ 2 * Real.pi / L * |(m.1 : ℝ) + 1 / 2| := by gcongr
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h2 : c0 ≤ 2 ^ k * (Real.pi / L) := by
    rw [div_le_div_iff₀ h2k hc] at hsmall
    rw [mul_div_assoc', le_div_iff₀ hL]
    linarith
  exact h2.trans (mul_le_mul_of_nonneg_left h1 h2k.le)

/-- Below the volume scale the shell has no mode (PROVEN): if `L/2^k ≤ π/c₀`, the power
propagators vanish. -/
theorem powerPropagator_eq_zero (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k n : ℕ) (w : ℤˣ)
    (x : ℝ × ℝ) (hsmall : L / 2 ^ k ≤ Real.pi / c0) : P.powerPropagator c0 L k n w x = 0 := by
  unfold powerPropagator
  rw [Finset.sum_eq_zero, mul_zero]
  intro m _
  rw [P.powerMultiplier_eq_zero_of_le c0 hc k n w
    (le_two_pow_mul_planeNorm_adaptedMode c0 hc hL k hsmall m), zero_mul]

/-- The image identity for the power propagators (PROVEN). -/
theorem powerPropagator_eq_image (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k n : ℕ) (w : ℤˣ)
    (x : ℝ × ℝ) :
    P.powerPropagator c0 L k n w x =
      ∑' j : ℤ × ℤ, imageSign j * shellInverseFourierInterpolation (P.powerMultiplier c0 k n w)
        (x - (L * (j.1 : ℝ), L * (j.2 : ℝ))) :=
  irModeSum_eq_image hc _ (P.contDiff_powerMultiplier c0 hc k n w)
    (fun q hq => P.powerMultiplier_eq_zero_of_le c0 hc k n w
      (hq.trans (le_mul_of_one_le_left (planeNorm_nonneg q) (one_le_pow₀ (by norm_num))))) hL x

/-- The rescaled image of a torus displacement. -/
theorem smul_image (L : ℝ) (k : ℕ) (x : ℝ × ℝ) (j : ℤ × ℤ) :
    ((2 : ℝ) ^ k)⁻¹ • (x - (L * (j.1 : ℝ), L * (j.2 : ℝ))) =
      (x.1 / 2 ^ k, x.2 / 2 ^ k) - (L / 2 ^ k * (j.1 : ℝ), L / 2 ^ k * (j.2 : ℝ)) := by
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;>
    field_simp

/-- **Scale-uniform decay of the power propagators** (PROVEN, premise `0 < c₀`): for every `q`
there are `K ≥ 0`, `B ≥ 1` with
`‖G^{[n]}_{k,L}(x)‖ (1 + cd_L(x₁)/2^k)^q (1 + cd_L(x₂)/2^k)^q ≤ K Bⁿ / 2^k`
for all `n`, `k`, `L > 0`, `ω`, `x`. -/
theorem norm_powerPropagator_le (hc : 0 < c0) (q : ℕ) :
    ∃ K B : ℝ, 0 ≤ K ∧ 1 ≤ B ∧ ∀ (n k : ℕ) (L : ℝ), 0 < L → ∀ (w : ℤˣ) (x : ℝ × ℝ),
      ‖P.powerPropagator c0 L k n w x‖ *
        ((1 + circDist L x.1 / 2 ^ k) ^ q * (1 + circDist L x.2 / 2 ^ k) ^ q) ≤
          K * B ^ n / 2 ^ k := by
  obtain ⟨K₀, B, hK₀, hB, hdec⟩ := P.planarPower_decay c0 hc (q + 2)
  set R : ℝ := 2 + 2 * (c0 / Real.pi) with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨K₀ * R ^ 2, B, by positivity, hB, fun n k L hL w x => ?_⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hBn : 0 ≤ B ^ n := by positivity
  by_cases hsmall : L / 2 ^ k ≤ Real.pi / c0
  · rw [P.powerPropagator_eq_zero c0 hc hL k n w x hsmall, norm_zero, zero_mul]
    positivity
  push Not at hsmall
  set ℓ : ℝ := L / 2 ^ k with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set a : ℝ := ((2 : ℝ) ^ k)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set W : ℝ × ℝ → ℝ := fun u => (1 + circDist ℓ u.1) ^ q * (1 + circDist ℓ u.2) ^ q with hW
  have hWnn : ∀ u, 0 ≤ W u := fun u =>
    mul_nonneg (pow_nonneg (by linarith [circDist_nonneg ℓ u.1]) _)
      (pow_nonneg (by linarith [circDist_nonneg ℓ u.2]) _)
  set G'' : ℝ × ℝ → ℂ := fun u =>
    ((a : ℝ) : ℂ) * shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) u *
      (W u : ℂ) with hG''
  have hbound : ∀ u, ‖G'' u‖ ≤ a * (K₀ * B ^ n) * (latticeWeight u.1 * latticeWeight u.2) := by
    intro u
    have hWle : W u ≤ (1 + |u.1|) ^ q * (1 + |u.2|) ^ q := by
      show (1 + circDist ℓ u.1) ^ q * (1 + circDist ℓ u.2) ^ q ≤ _
      exact mul_le_mul
        (pow_le_pow_left₀ (by linarith [circDist_nonneg ℓ u.1])
          (by linarith [circDist_le_abs ℓ u.1]) q)
        (pow_le_pow_left₀ (by linarith [circDist_nonneg ℓ u.2])
          (by linarith [circDist_le_abs ℓ u.2]) q)
        (pow_nonneg (by linarith [circDist_nonneg ℓ u.2]) q) (pow_nonneg (by positivity) q)
    have hlw : latticeWeight u.1 * latticeWeight u.2 =
        ((1 + |u.1|) ^ 2 * (1 + |u.2|) ^ 2)⁻¹ := by
      simp only [latticeWeight]; rw [mul_inv]
    have hd := hdec n w u
    rw [hG'', norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha0, abs_of_nonneg (hWnn u), hlw, mul_assoc a,
      mul_assoc a, ← div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    rw [le_div_iff₀ (by positivity)]
    calc ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) u‖ * W u *
          ((1 + |u.1|) ^ 2 * (1 + |u.2|) ^ 2)
        ≤ ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) u‖ *
            ((1 + |u.1|) ^ q * (1 + |u.2|) ^ q) * ((1 + |u.1|) ^ 2 * (1 + |u.2|) ^ 2) := by
          gcongr
      _ = ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) u‖ *
            ((1 + |u.1|) ^ (q + 2) * (1 + |u.2|) ^ (q + 2)) := by ring
      _ ≤ K₀ * B ^ n := hd
  set x' : ℝ × ℝ := (x.1 / 2 ^ k, x.2 / 2 ^ k) with hx'
  have hWper : ∀ j : ℤ × ℤ, W (x' - (ℓ * (j.1 : ℝ), ℓ * (j.2 : ℝ))) = W x' := by
    intro j
    simp only [hW, Prod.fst_sub, Prod.snd_sub, circDist_sub_int_mul]
  have himg := norm_imageSeries_le hbound hℓ0 x'
  have hseries : ∑' j : ℤ × ℤ, imageSign j * G'' (x' - (ℓ * (j.1 : ℝ), ℓ * (j.2 : ℝ))) =
      (W x' : ℂ) * P.powerPropagator c0 L k n w x := by
    rw [P.powerPropagator_eq_image c0 hc hL k n w x, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [P.planarPower_scale c0 k n w, smul_image L k x j]
    simp only [hG'', hWper j]
    ring
  rw [hseries, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hWnn x')] at himg
  have hWx : W x' = (1 + circDist L x.1 / 2 ^ k) ^ q * (1 + circDist L x.2 / 2 ^ k) ^ q := by
    simp only [hW, hx', hℓ, circDist_div _ _ h2k]
  have hrow : ∀ s, imageRow ℓ s ≤ R := by
    intro s
    refine (imageRow_le_of_pos hℓ0 s).trans ?_
    have : 2 / ℓ ≤ 2 * (c0 / Real.pi) := by
      rw [div_le_iff₀ hℓ0]
      have := (div_lt_iff₀ hc).mp hsmall
      have hpi := Real.pi_pos
      calc (2 : ℝ) = 2 * (c0 / Real.pi) * (Real.pi / c0) := by field_simp
        _ ≤ 2 * (c0 / Real.pi) * ℓ := by gcongr
    linarith
  have hr1 := hrow x'.1
  have hr2 := hrow x'.2
  have hr1' := imageRow_nonneg ℓ x'.1
  have hr2' := imageRow_nonneg ℓ x'.2
  rw [← hWx, mul_comm]
  calc W x' * ‖P.powerPropagator c0 L k n w x‖
      ≤ a * (K₀ * B ^ n) * (imageRow ℓ x'.1 * imageRow ℓ x'.2) := himg
    _ ≤ a * (K₀ * B ^ n) * (R * R) := by gcongr
    _ = K₀ * R ^ 2 * B ^ n / 2 ^ k := by rw [ha]; field_simp

/-! ### Summation over the powers of `z` -/

/-- A geometric majorant summed against `(1+z)(-z)ⁿ` (PROVEN). -/
theorem norm_le_of_hasSum_geometric {z : ℂ} {B M : ℝ} (hB : 1 ≤ B) (hz : ‖z‖ ≤ 1 / (2 * B))
    {G : ℂ} {g : ℕ → ℂ} (hG : HasSum (fun n => (1 + z) * ((-z) ^ n * g n)) G)
    (hg : ∀ n, ‖g n‖ ≤ M * B ^ n) : ‖G‖ ≤ 3 * M := by
  have hB0 : 0 < B := by linarith
  have hzB : ‖z‖ * B ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hz
    linarith
  have hz1 : ‖1 + z‖ ≤ 3 / 2 := by
    have : ‖z‖ ≤ 1 / 2 := by
      have : 1 / (2 * B) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by simp; linarith
  have hM : 0 ≤ M := le_trans (norm_nonneg _) ((hg 0).trans (by simp))
  have hgeom := (hasSum_geometric_two).mul_left (3 / 2 * M)
  have h := hG.norm_le_of_bounded hgeom (fun n => ?_)
  · linarith
  rw [norm_mul, norm_mul, norm_pow, norm_neg]
  calc ‖1 + z‖ * (‖z‖ ^ n * ‖g n‖) ≤ 3 / 2 * (‖z‖ ^ n * (M * B ^ n)) := by
        gcongr
        exact hg n
    _ = 3 / 2 * M * (‖z‖ * B) ^ n := by rw [mul_pow]; ring
    _ ≤ 3 / 2 * M * (1 / 2) ^ n := by gcongr
    _ = 3 / 2 * M * (1 / 2) ^ n := rfl

/-- **Scale-uniform decay of the single-scale propagator** (PROVEN, premise `0 < c₀`): for every
`q` there are `ρ ∈ (0, 1/2]` and `K ≥ 0` such that for all `‖z‖ ≤ ρ`, all scales `k`, volumes
`L > 0`, chiralities and displacements,
`‖G^{(k,z)}_L(x)‖ (1 + cd_L(x₁)/2^k)^q (1 + cd_L(x₂)/2^k)^q ≤ K / 2^k`.
This is the scale-`k` analogue of `norm_positionPropagator_zero_le_pow`. -/
theorem norm_positionPropagator_le_scale (hc : 0 < c0) (q : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ (w : ℤˣ) (x : ℝ × ℝ),
        ‖P.positionPropagator c0 L k z w x‖ *
          ((1 + circDist L x.1 / 2 ^ k) ^ q * (1 + circDist L x.2 / 2 ^ k) ^ q) ≤ K / 2 ^ k := by
  obtain ⟨K, B, hK, hB, hbd⟩ := P.norm_powerPropagator_le c0 hc q
  have hB0 : 0 < B := by linarith
  refine ⟨1 / (2 * B), 3 * K, by positivity, ?_, by positivity, fun z hz k L hL w x => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hz1 : ‖z‖ < 1 := by
    have : 1 / (2 * B) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  set W : ℝ := (1 + circDist L x.1 / 2 ^ k) ^ q * (1 + circDist L x.2 / 2 ^ k) ^ q with hW
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hW1 : 0 < W := by
    have h1 : 0 ≤ circDist L x.1 / 2 ^ k := div_nonneg (circDist_nonneg _ _) h2k.le
    have h2 : 0 ≤ circDist L x.2 / 2 ^ k := div_nonneg (circDist_nonneg _ _) h2k.le
    positivity
  have hg : ∀ n, ‖P.powerPropagator c0 L k n w x‖ ≤ K / 2 ^ k / W * B ^ n := by
    intro n
    have := hbd n k L hL w x
    rw [← hW] at this
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc ‖P.powerPropagator c0 L k n w x‖ * (2 ^ k * W)
        = ‖P.powerPropagator c0 L k n w x‖ * W * 2 ^ k := by ring
      _ ≤ K * B ^ n / 2 ^ k * 2 ^ k := by gcongr
      _ = K * B ^ n := by field_simp
  have h := norm_le_of_hasSum_geometric hB hz
    (P.hasSum_positionPropagator c0 L k hz1 w x) hg
  calc ‖P.positionPropagator c0 L k z w x‖ * W ≤ 3 * (K / 2 ^ k / W) * W := by gcongr
    _ = 3 * K / 2 ^ k := by field_simp

/-! ### The planar single-scale propagator -/

theorem norm_powerMultiplier_le (k n : ℕ) (w : ℤˣ) (q : ℝ × ℝ) :
    ‖P.powerMultiplier c0 k n w q‖ ≤ ‖P.shellMultiplier c0 k 0 w q‖ := by
  rw [P.powerMultiplier_eq_mul c0 k n w, norm_mul, norm_pow]
  have hm := P.irCutoff_mem c0 k q
  have h1 : ‖((P.irCutoff c0 k q : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2
  calc ‖P.shellMultiplier c0 k 0 w q‖ * ‖((P.irCutoff c0 k q : ℝ) : ℂ)‖ ^ n
      ≤ ‖P.shellMultiplier c0 k 0 w q‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) h1
    _ = ‖P.shellMultiplier c0 k 0 w q‖ := mul_one _

/-- **Geometric expansion of the planar single-scale propagator** (PROVEN, premises `0 < c₀`,
`‖z‖ < 1`): dominated convergence in the Fourier integral. -/
theorem hasSum_planarShell (hc : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ)
    (y : ℝ × ℝ) :
    HasSum (fun n => (1 + z) * ((-z) ^ n *
        shellInverseFourierInterpolation (P.powerMultiplier c0 k n w) y))
      (shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) y) := by
  set e : ℝ × ℝ → ℂ := fun q => Complex.exp (Complex.I * ((momentumPairing q y : ℝ) : ℂ))
    with he
  have hecont : Continuous e := by
    simp only [he, momentumPairing]; fun_prop
  have hnorm_e : ∀ q, ‖e q‖ = 1 := by
    intro q
    simp only [he]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I _
  set m0 : ℝ × ℝ → ℂ := P.shellMultiplier c0 k 0 w with hm0
  have hm0c : Continuous m0 := (P.contDiff_shellMultiplier c0 hc k (by simp) w).continuous
  have hm0s : HasCompactSupport m0 := P.hasCompactSupport_shellMultiplier c0 hc k 0 w
  set F : ℕ → ℝ × ℝ → ℂ := fun n q => (1 + z) * (-z) ^ n * (P.powerMultiplier c0 k n w q * e q)
    with hF
  have hint := hasSum_integral_of_dominated_convergence (μ := (volume.prod volume))
    (F := F) (f := fun q => P.shellMultiplier c0 k z w q * e q)
    (fun n q => ‖1 + z‖ * ‖z‖ ^ n * ‖m0 q‖)
    (fun n => (Continuous.aestronglyMeasurable (by
      simp only [hF]
      exact continuous_const.mul
        ((P.contDiff_powerMultiplier c0 hc k n w).continuous.mul hecont))))
    (fun n => Filter.Eventually.of_forall fun q => by
      simp only [hF, norm_mul, norm_pow, norm_neg, hnorm_e, mul_one]
      gcongr
      exact P.norm_powerMultiplier_le c0 k n w q)
    (Filter.Eventually.of_forall fun q =>
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖1 + z‖).mul_right ‖m0 q‖)
    (by
      have heq : (fun q => ∑' n, ‖1 + z‖ * ‖z‖ ^ n * ‖m0 q‖) =
          fun q => (‖1 + z‖ * (1 - ‖z‖)⁻¹) * ‖m0 q‖ := by
        funext q
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg z) hz]
      rw [heq]
      exact (hm0c.norm.integrable_of_hasCompactSupport hm0s.norm).const_mul _)
    (Filter.Eventually.of_forall fun q => by
      have h := (P.hasSum_shellMultiplier c0 k hz w q).mul_right (e q)
      convert h using 1
      funext n
      simp only [hF]
      ring)
  have h2 := hint.const_smul (((2 * Real.pi) ^ 2 : ℝ)⁻¹)
  convert h2 using 1
  · funext n
    simp only [hF, shellInverseFourierInterpolation]
    rw [integral_const_mul, Complex.real_smul, Complex.real_smul]
    ring
  · rfl

/-- **Scale-uniform decay of the planar single-scale propagator** (PROVEN, premise `0 < c₀`). -/
theorem norm_planarShell_le_scale (hc : 0 < c0) (q : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (w : ℤˣ) (y : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) y‖ *
        ((1 + |y.1| / 2 ^ k) ^ q * (1 + |y.2| / 2 ^ k) ^ q) ≤ K / 2 ^ k := by
  obtain ⟨K, B, hK, hB, hdec⟩ := P.planarPower_decay c0 hc q
  have hB0 : 0 < B := by linarith
  refine ⟨1 / (2 * B), 3 * K, by positivity, ?_, by positivity, fun z hz k w y => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hz1 : ‖z‖ < 1 := by
    have : 1 / (2 * B) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  set W : ℝ := (1 + |y.1| / 2 ^ k) ^ q * (1 + |y.2| / 2 ^ k) ^ q with hW
  have hW1 : 0 < W := by positivity
  have hg : ∀ n, ‖shellInverseFourierInterpolation (P.powerMultiplier c0 k n w) y‖ ≤
      K / 2 ^ k / W * B ^ n := by
    intro n
    rw [P.planarPower_scale c0 k n w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have hd := hdec n w (((2 : ℝ) ^ k)⁻¹ • y)
    have hy : (((2 : ℝ) ^ k)⁻¹ • y).1 = y.1 / 2 ^ k ∧ (((2 : ℝ) ^ k)⁻¹ • y).2 = y.2 / 2 ^ k := by
      constructor <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul]
    rw [hy.1, hy.2, abs_div, abs_div, abs_of_pos h2k, ← hW] at hd
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ k)⁻¹ * ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w)
            (((2 : ℝ) ^ k)⁻¹ • y)‖ * (2 ^ k * W)
        = ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w)
            (((2 : ℝ) ^ k)⁻¹ • y)‖ * W := by field_simp
      _ ≤ K * B ^ n := hd
  have h := norm_le_of_hasSum_geometric hB hz (P.hasSum_planarShell c0 hc k hz1 w y) hg
  calc ‖shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) y‖ * W
      ≤ 3 * (K / 2 ^ k / W) * W := by gcongr
    _ = 3 * K / 2 ^ k := by field_simp

/-- **Continuity of the planar single-scale propagator** (PROVEN): the scale-`k` analogue of
`continuous_planarShell`. -/
theorem continuous_planarShell_scale (hc : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) :
    Continuous (shellInverseFourierInterpolation (P.shellMultiplier c0 k z w)) :=
  continuous_shellInverseFourierInterpolation (P.contDiff_shellMultiplier c0 hc k hz w).continuous
    (P.hasCompactSupport_shellMultiplier c0 hc k z w)

/-! ### The image comparison at every scale -/

theorem smul_inv_two_pow (k : ℕ) (x : ℝ × ℝ) :
    ((2 : ℝ) ^ k)⁻¹ • x = (x.1 / 2 ^ k, x.2 / 2 ^ k) := by
  ext <;> simp [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul]

/-- **Image comparison for the power propagators** (PROVEN, premise `0 < c₀`). -/
theorem norm_powerPropagator_sub_planar_le (hc : 0 < c0) :
    ∃ C B : ℝ, 0 ≤ C ∧ 1 ≤ B ∧ ∀ (n k : ℕ) (L : ℝ), 0 < L → ∀ (w : ℤˣ) (x : ℝ × ℝ),
      |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
        ‖P.powerPropagator c0 L k n w x -
            shellInverseFourierInterpolation (P.powerMultiplier c0 k n w) x‖ ≤
          C * B ^ n * (2 ^ k / L ^ 2) := by
  obtain ⟨K₀, B, hK₀, hB, hdec⟩ := P.planarPower_decay c0 hc 2
  have hpic : 0 < Real.pi / c0 := by positivity
  set C : ℝ := K₀ * ((Real.pi / c0) ^ 2 + 32 * (1 + 16 * (c0 / Real.pi) ^ 2)) with hC
  refine ⟨C, B, by positivity, hB, fun n k L hL w x hx1 hx2 => ?_⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hBn : 0 ≤ B ^ n := by positivity
  set a : ℝ := ((2 : ℝ) ^ k)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set x' : ℝ × ℝ := (x.1 / 2 ^ k, x.2 / 2 ^ k) with hx'
  have hlw : ∀ u, ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) u‖ ≤
      K₀ * B ^ n * (latticeWeight u.1 * latticeWeight u.2) := by
    intro u
    have hd := hdec n w u
    have hlw' : latticeWeight u.1 * latticeWeight u.2 =
        ((1 + |u.1|) ^ 2 * (1 + |u.2|) ^ 2)⁻¹ := by
      simp only [latticeWeight]; rw [mul_inv]
    rw [hlw', ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hd
  have hplanar : shellInverseFourierInterpolation (P.powerMultiplier c0 k n w) x =
      (a : ℂ) * shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) x' := by
    rw [P.planarPower_scale c0 k n w, smul_inv_two_pow]
  by_cases hsmall : L / 2 ^ k ≤ Real.pi / c0
  · rw [P.powerPropagator_eq_zero c0 hc hL k n w x hsmall, zero_sub, norm_neg, hplanar,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have hL' : L ≤ Real.pi / c0 * 2 ^ k := (div_le_iff₀ h2k).mp hsmall
    have hsq : L ^ 2 ≤ (Real.pi / c0) ^ 2 * (2 ^ k) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hL.le hL' 2
    have ha' : a ≤ (Real.pi / c0) ^ 2 * (2 ^ k / L ^ 2) := by
      rw [ha, inv_le_iff_one_le_mul₀ h2k]
      rw [show (Real.pi / c0) ^ 2 * (2 ^ k / L ^ 2) * 2 ^ k =
          (Real.pi / c0) ^ 2 * (2 ^ k) ^ 2 / L ^ 2 by ring]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hl1 : latticeWeight x'.1 * latticeWeight x'.2 ≤ 1 := by
      have h1 := latticeWeight_le_one x'.1
      have h2 := latticeWeight_le_one x'.2
      have h3 := latticeWeight_nonneg x'.1
      nlinarith
    calc a * ‖shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) x'‖
        ≤ a * (K₀ * B ^ n * 1) := by
          gcongr
          exact (hlw x').trans (by gcongr)
      _ ≤ (Real.pi / c0) ^ 2 * (2 ^ k / L ^ 2) * (K₀ * B ^ n * 1) := by gcongr
      _ ≤ C * B ^ n * (2 ^ k / L ^ 2) := by
          rw [hC]
          have : 0 ≤ 32 * (1 + 16 * (c0 / Real.pi) ^ 2) := by positivity
          have h0 : 0 ≤ 2 ^ k / L ^ 2 := by positivity
          nlinarith [mul_nonneg (mul_nonneg hK₀ hBn) h0, mul_nonneg
            (mul_nonneg (mul_nonneg hK₀ hBn) h0) this]
  push Not at hsmall
  set ℓ : ℝ := L / 2 ^ k with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set G'' : ℝ × ℝ → ℂ := fun u =>
    (a : ℂ) * shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) u with hG''
  have hbound : ∀ u, ‖G'' u‖ ≤ a * (K₀ * B ^ n) * (latticeWeight u.1 * latticeWeight u.2) := by
    intro u
    rw [hG'', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlw u) ha0.le
  have hx1' : |x'.1| ≤ ℓ / 2 := by
    rw [hx', hℓ, abs_div, abs_of_pos h2k, div_div, mul_comm (2 ^ k) 2, ← div_div]
    exact div_le_div_of_nonneg_right hx1 h2k.le
  have hx2' : |x'.2| ≤ ℓ / 2 := by
    rw [hx', hℓ, abs_div, abs_of_pos h2k, div_div, mul_comm (2 ^ k) 2, ← div_div]
    exact div_le_div_of_nonneg_right hx2 h2k.le
  have hcmp := norm_imageSeries_sub_le (by positivity) hbound hℓ0 x' hx1' hx2'
  have hseries : ∑' j : ℤ × ℤ, imageSign j * G'' (x' - (ℓ * (j.1 : ℝ), ℓ * (j.2 : ℝ))) =
      P.powerPropagator c0 L k n w x := by
    rw [P.powerPropagator_eq_image c0 hc hL k n w x]
    refine tsum_congr fun j => ?_
    rw [P.planarPower_scale c0 k n w, smul_image L k x j]
  rw [hseries] at hcmp
  rw [hplanar]
  refine hcmp.trans ?_
  have hinv : 1 / ℓ ^ 2 ≤ (c0 / Real.pi) ^ 2 := by
    have h1 : 1 / ℓ < c0 / Real.pi := by
      rw [div_lt_div_iff₀ hℓ0 Real.pi_pos]
      have := (div_lt_iff₀ hc).mp hsmall
      linarith
    have := pow_le_pow_left₀ (by positivity) h1.le 2
    rwa [div_pow, one_pow] at this
  have h16 : 16 / ℓ ^ 2 ≤ 16 * (c0 / Real.pi) ^ 2 := by
    rw [show (16 : ℝ) / ℓ ^ 2 = 16 * (1 / ℓ ^ 2) by ring]; gcongr
  have haℓ : a * (32 / ℓ ^ 2) = 32 * (2 ^ k / L ^ 2) := by
    rw [ha, hℓ]; field_simp
  calc a * (K₀ * B ^ n) * (32 / ℓ ^ 2 * (1 + 16 / ℓ ^ 2))
      = K₀ * B ^ n * (a * (32 / ℓ ^ 2)) * (1 + 16 / ℓ ^ 2) := by ring
    _ ≤ K₀ * B ^ n * (32 * (2 ^ k / L ^ 2)) * (1 + 16 * (c0 / Real.pi) ^ 2) := by
        rw [haℓ]; gcongr
    _ ≤ C * B ^ n * (2 ^ k / L ^ 2) := by
        rw [hC]
        have h0 : 0 ≤ K₀ * B ^ n * (2 ^ k / L ^ 2) := by positivity
        have h1 : 0 ≤ (Real.pi / c0) ^ 2 := by positivity
        nlinarith [mul_nonneg h0 h1]

/-- **Scale-uniform image comparison** (PROVEN, premise `0 < c₀`): the scale-`k` analogue of
`norm_positionPropagator_sub_planar_le`, with the explicit dependence `2^k / L²`, uniformly in
`‖z‖ ≤ ρ`. -/
theorem norm_positionPropagator_sub_planar_le_scale (hc : 0 < c0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ (w : ℤˣ) (x : ℝ × ℝ), |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
        ‖P.positionPropagator c0 L k z w x -
            shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) x‖ ≤
          C * (2 ^ k / L ^ 2) := by
  obtain ⟨C, B, hC, hB, hbd⟩ := P.norm_powerPropagator_sub_planar_le c0 hc
  have hB0 : 0 < B := by linarith
  refine ⟨1 / (2 * B), 3 * C, by positivity, ?_, by positivity,
    fun z hz k L hL w x hx1 hx2 => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hz1 : ‖z‖ < 1 := by
    have : 1 / (2 * B) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hsum := (P.hasSum_positionPropagator c0 L k hz1 w x).sub
    (P.hasSum_planarShell c0 hc k hz1 w x)
  have hsum' : HasSum (fun n => (1 + z) * ((-z) ^ n * (P.powerPropagator c0 L k n w x -
      shellInverseFourierInterpolation (P.powerMultiplier c0 k n w) x)))
      (P.positionPropagator c0 L k z w x -
        shellInverseFourierInterpolation (P.shellMultiplier c0 k z w) x) := by
    convert hsum using 1
    funext n
    ring
  have h := norm_le_of_hasSum_geometric hB hz hsum'
    (M := C * (2 ^ k / L ^ 2)) (fun n => by
      have := hbd n k L hL w x hx1 hx2
      linarith [show C * B ^ n * (2 ^ k / L ^ 2) = C * (2 ^ k / L ^ 2) * B ^ n by ring])
  linarith [show 3 * (C * (2 ^ k / L ^ 2)) = 3 * C * (2 ^ k / L ^ 2) by ring]

/-! ### Image rows and sample-grid sums at every scale -/

/-- The power propagators are dominated by rescaled image rows (PROVEN, premise `0 < c₀`). -/
theorem norm_powerPropagator_le_imageRow (hc : 0 < c0) :
    ∃ K B : ℝ, 0 ≤ K ∧ 1 ≤ B ∧ ∀ (n k : ℕ) (L : ℝ), 0 < L → ∀ (w : ℤˣ) (x : ℝ × ℝ),
      ‖P.powerPropagator c0 L k n w x‖ ≤ K * B ^ n / 2 ^ k *
        (imageRow (L / 2 ^ k) (x.1 / 2 ^ k) * imageRow (L / 2 ^ k) (x.2 / 2 ^ k)) := by
  obtain ⟨K₀, B, hK₀, hB, hdec⟩ := P.planarPower_decay c0 hc 2
  refine ⟨K₀, B, hK₀, hB, fun n k L hL w x => ?_⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  set a : ℝ := ((2 : ℝ) ^ k)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set ℓ : ℝ := L / 2 ^ k with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set G'' : ℝ × ℝ → ℂ := fun u =>
    (a : ℂ) * shellInverseFourierInterpolation (P.powerMultiplier c0 0 n w) u with hG''
  have hbound : ∀ u, ‖G'' u‖ ≤ a * (K₀ * B ^ n) * (latticeWeight u.1 * latticeWeight u.2) := by
    intro u
    have hd := hdec n w u
    have hlw' : latticeWeight u.1 * latticeWeight u.2 =
        ((1 + |u.1|) ^ 2 * (1 + |u.2|) ^ 2)⁻¹ := by
      simp only [latticeWeight]; rw [mul_inv]
    rw [hG'', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha0.le
    rw [hlw', ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hd
  have himg := norm_imageSeries_le hbound hℓ0 (x.1 / 2 ^ k, x.2 / 2 ^ k)
  have hseries : ∑' j : ℤ × ℤ, imageSign j *
      G'' ((x.1 / 2 ^ k, x.2 / 2 ^ k) - (ℓ * (j.1 : ℝ), ℓ * (j.2 : ℝ))) =
      P.powerPropagator c0 L k n w x := by
    rw [P.powerPropagator_eq_image c0 hc hL k n w x]
    refine tsum_congr fun j => ?_
    rw [P.planarPower_scale c0 k n w, smul_image L k x j]
  rw [hseries] at himg
  refine himg.trans (le_of_eq ?_)
  rw [ha]
  ring

/-- **Scale-uniform image-row domination of the single-scale propagator** (PROVEN, premise
`0 < c₀`): `‖G^{(k,z)}_L(x)‖ ≤ K 2^{-k} R_{L/2^k}(x₁/2^k) R_{L/2^k}(x₂/2^k)` for `‖z‖ ≤ ρ`. -/
theorem norm_positionPropagator_le_imageRow_scale (hc : 0 < c0) :
    ∃ ρ K : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ (w : ℤˣ) (x : ℝ × ℝ),
        ‖P.positionPropagator c0 L k z w x‖ ≤ K / 2 ^ k *
          (imageRow (L / 2 ^ k) (x.1 / 2 ^ k) * imageRow (L / 2 ^ k) (x.2 / 2 ^ k)) := by
  obtain ⟨K, B, hK, hB, hbd⟩ := P.norm_powerPropagator_le_imageRow c0 hc
  have hB0 : 0 < B := by linarith
  refine ⟨1 / (2 * B), 3 * K, by positivity, ?_, by positivity, fun z hz k L hL w x => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hz1 : ‖z‖ < 1 := by
    have : 1 / (2 * B) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  set I : ℝ := imageRow (L / 2 ^ k) (x.1 / 2 ^ k) * imageRow (L / 2 ^ k) (x.2 / 2 ^ k) with hI
  have h := norm_le_of_hasSum_geometric hB hz (P.hasSum_positionPropagator c0 L k hz1 w x)
    (M := K / 2 ^ k * I) (fun n => by
      have := hbd n k L hL w x
      rw [← hI] at this
      linarith [show K * B ^ n / 2 ^ k * I = K / 2 ^ k * I * B ^ n by ring])
  linarith [show 3 * (K / 2 ^ k * I) = 3 * K / 2 ^ k * I by ring]

/-- **Grid sums of image-row dominated functions** (PROVEN): if `F x ≤ K 2^{-k} R_ℓ(x₁/2^k) R_ℓ(x₂/2^k)`
(`ℓ = L/2^k`) for every displacement, then its symmetrised sum over a sample grid of spacing at most
`π/c₀` is at most `2K(2(1+π/c₀))² · 2^k`. -/
theorem gridSum_le_of_imageRow (hc : 0 < c0) {F : ℝ × ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (k : ℕ)
    {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N) (hsp : L ≤ N * (Real.pi / c0))
    (hF : ∀ x : ℝ × ℝ, F x ≤ K / 2 ^ k *
      (imageRow (L / 2 ^ k) (x.1 / 2 ^ k) * imageRow (L / 2 ^ k) (x.2 / 2 ^ k)))
    (j : Fin N × Fin N) :
    (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
        (F (samplePoint L N j' - samplePoint L N j) + F (samplePoint L N j - samplePoint L N j')) ≤
      2 * K * (2 * (1 + Real.pi / c0)) ^ 2 * 2 ^ k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  set h := L / (N : ℝ) with hhdef
  have hh : 0 < h := div_pos hL hNr
  have hhle : h ≤ Real.pi / c0 := by
    rw [hhdef, div_le_iff₀ hNr]; linarith [hsp, mul_comm (N : ℝ) (Real.pi / c0)]
  set ℓ : ℝ := L / 2 ^ k with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hℓN : ℓ / N = h / 2 ^ k := by rw [hℓ, hhdef]; ring
  set a₁ : ℝ := h * ((j.1 : ℕ) : ℝ)
  set a₂ : ℝ := h * ((j.2 : ℕ) : ℝ)
  set R₁ : Fin N → ℝ := fun r => imageRow ℓ ((ℓ / N) * ((r : ℕ) : ℝ) - a₁ / 2 ^ k)
  set R₂ : Fin N → ℝ := fun r => imageRow ℓ ((ℓ / N) * ((r : ℕ) : ℝ) - a₂ / 2 ^ k)
  have hterm : ∀ j' : Fin N × Fin N,
      F (samplePoint L N j' - samplePoint L N j) + F (samplePoint L N j - samplePoint L N j') ≤
        2 * (K / 2 ^ k) * (R₁ j'.1 * R₂ j'.2) := by
    intro j'
    have e1 := hF (samplePoint L N j' - samplePoint L N j)
    have e2 := hF (samplePoint L N j - samplePoint L N j')
    have hx1 : (samplePoint L N j' - samplePoint L N j).1 / 2 ^ k =
        (ℓ / N) * ((j'.1 : ℕ) : ℝ) - a₁ / 2 ^ k := by
      rw [hℓN]; simp only [samplePoint, Prod.fst_sub, a₁, h]; ring
    have hx2 : (samplePoint L N j' - samplePoint L N j).2 / 2 ^ k =
        (ℓ / N) * ((j'.2 : ℕ) : ℝ) - a₂ / 2 ^ k := by
      rw [hℓN]; simp only [samplePoint, Prod.snd_sub, a₂, h]; ring
    have hy1 : (samplePoint L N j - samplePoint L N j').1 / 2 ^ k =
        -((ℓ / N) * ((j'.1 : ℕ) : ℝ) - a₁ / 2 ^ k) := by
      rw [hℓN]; simp only [samplePoint, Prod.fst_sub, a₁, h]; ring
    have hy2 : (samplePoint L N j - samplePoint L N j').2 / 2 ^ k =
        -((ℓ / N) * ((j'.2 : ℕ) : ℝ) - a₂ / 2 ^ k) := by
      rw [hℓN]; simp only [samplePoint, Prod.snd_sub, a₂, h]; ring
    rw [hy1, hy2, imageRow_neg, imageRow_neg] at e2
    rw [hx1, hx2] at e1
    simp only [R₁, R₂]
    linarith
  have hsum := Finset.sum_le_sum fun j' (_ : j' ∈ Finset.univ) => hterm j'
  have hfac : ∑ i : Fin N × Fin N, R₁ i.1 * R₂ i.2 =
      (∑ r : Fin N, R₁ r) * ∑ r : Fin N, R₂ r := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  rw [← Finset.mul_sum, hfac] at hsum
  have hR₁ := sum_imageRow_le hℓ0 hN (a₁ / 2 ^ k)
  have hR₂ := sum_imageRow_le hℓ0 hN (a₂ / 2 ^ k)
  have hR₁0 : 0 ≤ ∑ r : Fin N, R₁ r := Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _
  have hR₂0 : 0 ≤ ∑ r : Fin N, R₂ r := Finset.sum_nonneg fun _ _ => imageRow_nonneg _ _
  have hlN : ℓ / N ≤ Real.pi / c0 := by
    rw [hℓN]
    exact (div_le_self hh.le h1k).trans hhle
  have hb : 2 * (1 + ℓ / N) ≤ 2 * (1 + Real.pi / c0) := by linarith
  have hprod : (ℓ / N * ∑ r : Fin N, R₁ r) * (ℓ / N * ∑ r : Fin N, R₂ r) ≤
      (2 * (1 + Real.pi / c0)) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hR₁.trans hb) (hR₂.trans hb) (by positivity) (by positivity)
  have hh' : h = 2 ^ k * (ℓ / N) := by rw [hℓN]; field_simp
  calc (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
        (F (samplePoint L N j' - samplePoint L N j) + F (samplePoint L N j - samplePoint L N j'))
      ≤ h ^ 2 * (2 * (K / 2 ^ k) * ((∑ r : Fin N, R₁ r) * ∑ r : Fin N, R₂ r)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * K * 2 ^ k * ((ℓ / N * ∑ r : Fin N, R₁ r) * (ℓ / N * ∑ r : Fin N, R₂ r)) := by
        rw [hh']; field_simp
    _ ≤ 2 * K * 2 ^ k * (2 * (1 + Real.pi / c0)) ^ 2 :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 2 * K * (2 * (1 + Real.pi / c0)) ^ 2 * 2 ^ k := by ring

/-- **Scale-uniform tree-line decay on sample grids** (PROVEN, premise `0 < c₀`): the scale-`k`
analogue of `shellGridDecay_of_norm_lt_one`, with the explicit growth `2^k`, uniformly in the
volume, in the grid and in `‖z‖ ≤ ρ`. -/
theorem shellGridDecay_scale (hc : 0 < c0) :
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) → ∀ (w : ℤˣ) (j : Fin N × Fin N),
        (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
          (‖P.positionPropagator c0 L k z w (samplePoint L N j' - samplePoint L N j)‖ +
            ‖P.positionPropagator c0 L k z w (samplePoint L N j - samplePoint L N j')‖) ≤
          D * 2 ^ k := by
  obtain ⟨ρ, K, hρ, hρ2, hK, hbd⟩ := P.norm_positionPropagator_le_imageRow_scale c0 hc
  exact ⟨ρ, 2 * K * (2 * (1 + Real.pi / c0)) ^ 2, hρ, hρ2, by positivity,
    fun z hz k L hL N hN hsp w j =>
      gridSum_le_of_imageRow c0 hc (F := fun x => ‖P.positionPropagator c0 L k z w x‖) hK k hL hN
        hsp (hbd z hz k L hL w) j⟩

/-- The decay weight of the circle distance is dominated by the image row (PROVEN). -/
theorem latticeWeight_circDist_le_imageRow' {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℝ) :
    latticeWeight (circDist ℓ u) ≤ imageRow ℓ u := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = round (u / ℓ) := ⟨_, rfl⟩
  have hr : |u / ℓ - m| ≤ 1 / 2 := by rw [hm]; exact abs_sub_round _
  have hu : |u - ℓ * m| ≤ ℓ / 2 := by
    have : u - ℓ * m = ℓ * (u / ℓ - m) := by field_simp
    rw [this, abs_mul, abs_of_pos hℓ]
    nlinarith [abs_nonneg (u / ℓ - m)]
  have hcd : circDist ℓ u = |u - ℓ * m| := by
    rw [← circDist_sub_int_mul ℓ u m, circDist_eq_abs hℓ.le hu]
  rw [hcd, show latticeWeight |u - ℓ * m| = latticeWeight (u - ℓ * m) by
    simp only [latticeWeight, abs_abs]]
  exact (summable_imageRow_terms hℓ u).le_tsum m (fun _ _ => latticeWeight_nonneg _)

/-- **Moment-weighted tree-line decay on sample grids, uniformly in the scale** (PROVEN, premise
`0 < c₀`): for every `p` there are `ρ ∈ (0,1/2]` and `D` with
`(L/N)² Σ_{j'} (‖G(d)‖ W_p(d) + ‖G(-d)‖ W_p(-d)) ≤ D 2^k`, `d = x_{j'} - x_j`,
`W_p(d) = (1 + cd_L(d₁)/2^k)^p (1 + cd_L(d₂)/2^k)^p`, for `‖z‖ ≤ ρ`, all `k`, `L`, grids of spacing
at most `π/c₀`. The weights are the moments needed for the localization remainders and the
gradient readouts at scale `k`. -/
theorem shellGridDecay_moment_scale (hc : 0 < c0) (p : ℕ) :
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) → ∀ (w : ℤˣ) (j : Fin N × Fin N),
        (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
          (‖P.positionPropagator c0 L k z w (samplePoint L N j' - samplePoint L N j)‖ *
              ((1 + circDist L (samplePoint L N j' - samplePoint L N j).1 / 2 ^ k) ^ p *
                (1 + circDist L (samplePoint L N j' - samplePoint L N j).2 / 2 ^ k) ^ p) +
            ‖P.positionPropagator c0 L k z w (samplePoint L N j - samplePoint L N j')‖ *
              ((1 + circDist L (samplePoint L N j - samplePoint L N j').1 / 2 ^ k) ^ p *
                (1 + circDist L (samplePoint L N j - samplePoint L N j').2 / 2 ^ k) ^ p)) ≤
          D * 2 ^ k := by
  obtain ⟨ρ, K, hρ, hρ2, hK, hbd⟩ := P.norm_positionPropagator_le_scale c0 hc (p + 2)
  refine ⟨ρ, 2 * K * (2 * (1 + Real.pi / c0)) ^ 2, hρ, hρ2, by positivity,
    fun z hz k L hL N hN hsp w j => ?_⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  set ℓ : ℝ := L / 2 ^ k with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  refine gridSum_le_of_imageRow c0 hc (F := fun x => ‖P.positionPropagator c0 L k z w x‖ *
    ((1 + circDist L x.1 / 2 ^ k) ^ p * (1 + circDist L x.2 / 2 ^ k) ^ p)) hK k hL hN hsp
    (fun x => ?_) j
  have hb := hbd z hz k L hL w x
  set a := 1 + circDist L x.1 / 2 ^ k with ha
  set b := 1 + circDist L x.2 / 2 ^ k with hb'
  have ha1 : 1 ≤ a := by
    have := div_nonneg (circDist_nonneg L x.1) h2k.le; linarith
  have hb1 : 1 ≤ b := by
    have := div_nonneg (circDist_nonneg L x.2) h2k.le; linarith
  have hcd : ∀ s : ℝ, circDist L s / 2 ^ k = circDist ℓ (s / 2 ^ k) := fun s =>
    (circDist_div L s h2k).symm
  have hlw1 : (a ^ 2)⁻¹ ≤ imageRow ℓ (x.1 / 2 ^ k) := by
    have := latticeWeight_circDist_le_imageRow' hℓ0 (x.1 / 2 ^ k)
    rwa [latticeWeight, abs_of_nonneg (circDist_nonneg _ _), ← hcd] at this
  have hlw2 : (b ^ 2)⁻¹ ≤ imageRow ℓ (x.2 / 2 ^ k) := by
    have := latticeWeight_circDist_le_imageRow' hℓ0 (x.2 / 2 ^ k)
    rwa [latticeWeight, abs_of_nonneg (circDist_nonneg _ _), ← hcd] at this
  have hG0 := norm_nonneg (P.positionPropagator c0 L k z w x)
  have hab : 0 < a ^ 2 * b ^ 2 := by positivity
  have key : ‖P.positionPropagator c0 L k z w x‖ * (a ^ p * b ^ p) ≤
      K / 2 ^ k * ((a ^ 2)⁻¹ * (b ^ 2)⁻¹) := by
    rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hab]
    calc ‖P.positionPropagator c0 L k z w x‖ * (a ^ p * b ^ p) * (a ^ 2 * b ^ 2)
        = ‖P.positionPropagator c0 L k z w x‖ * (a ^ (p + 2) * b ^ (p + 2)) := by ring
      _ ≤ K / 2 ^ k := hb
  refine key.trans ?_
  have hK' : 0 ≤ K / 2 ^ k := by positivity
  gcongr
  · exact (imageRow_nonneg _ _)

/-! ### Exact self-similarity -/

theorem shellMultiplier_scale (k : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) :
    P.shellMultiplier c0 k z w q =
      (((2 : ℝ) ^ k : ℝ) : ℂ) * P.shellMultiplier c0 0 z w ((2 : ℝ) ^ k • q) := by
  unfold shellMultiplier absorbedShell
  rw [P.irShell_scale c0 k q, P.irCutoff_scale c0 k q, P.dispersion_chart_smul w]
  have h : (((2 : ℝ) ^ k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_div_assoc', mul_div_mul_left _ _ h]

theorem adaptedMode_div_two_pow (L : ℝ) (k : ℕ) (n : ℤ × ℤ) :
    adaptedMode (L / 2 ^ k) n = (2 : ℝ) ^ k • adaptedMode L n := by
  simp only [adaptedMode, Prod.smul_mk, smul_eq_mul]
  have h : (2 : ℝ) ^ k ≠ 0 := by positivity
  ext <;> field_simp

theorem irModes_div_two_pow_subset (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ) :
    irModes c0 (L / 2 ^ k) ⊆ irModes c0 L := by
  intro n hn
  by_contra hnot
  have h1 := le_planeNorm_of_not_mem_irModes hc hL hnot
  have hℓ : 0 < L / 2 ^ k := by positivity
  have h2 : planeNorm (adaptedMode (L / 2 ^ k) n) < c0 := by
    unfold irModes at hn
    exact (Finset.mem_filter.mp hn).2
  rw [adaptedMode_div_two_pow, planeNorm_smul, abs_of_pos (by positivity)] at h2
  have h1k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h0 := planeNorm_nonneg (adaptedMode L n)
  nlinarith

/-- **Exact self-similarity of the single-scale propagator** (PROVEN, premises `0 < c₀`, `L > 0`):
`G^{(k,z)}_L(x) = 2^{-k} G^{(0,z)}_{L/2^k}(2^{-k} x)`. -/
theorem positionPropagator_scale (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ) (z : ℂ) (w : ℤˣ)
    (x : ℝ × ℝ) :
    P.positionPropagator c0 L k z w x =
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) *
        P.positionPropagator c0 (L / 2 ^ k) 0 z w (((2 : ℝ) ^ k)⁻¹ • x) := by
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hℓ : 0 < L / 2 ^ k := by positivity
  unfold positionPropagator
  have hsub := irModes_div_two_pow_subset c0 hc hL k
  set f : ℤ × ℤ → ℂ := fun n => P.shellMultiplier c0 0 z w (adaptedMode (L / 2 ^ k) n) *
    Complex.exp (Complex.I * (RG.momentumPairing (adaptedMode (L / 2 ^ k) n)
      (((2 : ℝ) ^ k)⁻¹ • x) : ℂ)) with hf
  have hterm : ∀ n : ℤ × ℤ, P.shellMultiplier c0 k z w (adaptedMode L n) *
      Complex.exp (Complex.I * (RG.momentumPairing (adaptedMode L n) x : ℂ)) =
      (((2 : ℝ) ^ k : ℝ) : ℂ) * f n := by
    intro n
    rw [P.shellMultiplier_scale c0 k z w, ← adaptedMode_div_two_pow]
    simp only [hf]
    have hp : RG.momentumPairing (adaptedMode (L / 2 ^ k) n) (((2 : ℝ) ^ k)⁻¹ • x) =
        RG.momentumPairing (adaptedMode L n) x := by
      rw [adaptedMode_div_two_pow]
      simp only [RG.momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
    rw [hp]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hsum : ∑ n ∈ irModes c0 L, f n = ∑ n ∈ irModes c0 (L / 2 ^ k), f n := by
    refine (Finset.sum_subset hsub fun n _ hn => ?_).symm
    simp only [hf]
    rw [P.shellMultiplier_eq_zero_of_le c0 hc 0 z w (le_planeNorm_of_not_mem_irModes hc hℓ hn),
      zero_mul]
  rw [hsum]
  push_cast
  field_simp

end GMT20Parameters

end TiltedIsing.Impl.Reference
