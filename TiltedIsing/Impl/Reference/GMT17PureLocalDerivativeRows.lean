-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus

/-!
# Moment-weighted derivative tree lines at every scale

The periodized decay estimate carries a product of two coordinate moments.
The unit-scale bound is summed over the antiperiodic image lattice, then
the sample-grid bound applies in the coordinates dilated by (2^{-k}).
This is the derivative-probe row counterpart to the weighted value row.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Product of the two quotient-coordinate moment weights in scale units. -/
noncomputable def scalePositionMoment (L : ℝ) (k p : ℕ) (x : ℝ × ℝ) : ℝ :=
  (1 + circDist L x.1 / 2 ^ k) ^ p * (1 + circDist L x.2 / 2 ^ k) ^ p

private theorem norm_weightedDerivative_imageRow_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    (k p : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (w : ℤˣ) (a : Fin 3) {K : ℝ} (hK : 0 ≤ K)
    (hdec : ∀ y : ℝ × ℝ,
      ‖shellInverseFourierInterpolation
        (fun q => derivativeMomentum a q * P.shellMultiplier c0 0 z w q) y‖ *
          ((1 + |y.1|) ^ (p + 2) * (1 + |y.2|) ^ (p + 2)) ≤ K)
    (x : ℝ × ℝ) :
    ‖P.derivativePropagator c0 L k z w a x‖ * scalePositionMoment L k p x ≤
      ((if a = 0 then 1 else ((2 : ℝ) ^ k)⁻¹) * K) / 2 ^ k *
        (imageRow (L / 2 ^ k) (x.1 / 2 ^ k) * imageRow (L / 2 ^ k) (x.2 / 2 ^ k)) := by
  let ℓ : ℝ := L / 2 ^ k
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hℓ : 0 < ℓ := div_pos hL hk
  let d : ℝ := if a = 0 then 1 else ((2 : ℝ) ^ k)⁻¹
  have hd : 0 ≤ d := by dsimp [d]; split_ifs <;> positivity
  let y : ℝ × ℝ := (x.1 / 2 ^ k, x.2 / 2 ^ k)
  have hy : ((2 : ℝ) ^ k)⁻¹ • x = y := by
    ext <;> simp [y, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul]
  let W (u : ℝ × ℝ) := (1 + circDist ℓ u.1) ^ p * (1 + circDist ℓ u.2) ^ p
  have hW0 (u : ℝ × ℝ) : 0 ≤ W u := by
    unfold W
    have := circDist_nonneg ℓ u.1
    have := circDist_nonneg ℓ u.2
    positivity
  have hW : W y = scalePositionMoment L k p x := by
    simp only [W, y, ℓ, scalePositionMoment, circDist_div _ _ hk]
  let G := shellInverseFourierInterpolation
    (fun q => derivativeMomentum a q * P.shellMultiplier c0 0 z w q)
  let G' (u : ℝ × ℝ) := G u * (W u : ℂ)
  have hbound (u : ℝ × ℝ) : ‖G' u‖ ≤ K * (latticeWeight u.1 * latticeWeight u.2) := by
    have hWle : W u ≤ (1 + |u.1|) ^ p * (1 + |u.2|) ^ p := by
      unfold W
      have h₁ := circDist_nonneg ℓ u.1
      have h₂ := circDist_nonneg ℓ u.2
      exact mul_le_mul
        (pow_le_pow_left₀ (by positivity) (by linarith [circDist_le_abs ℓ u.1]) p)
        (pow_le_pow_left₀ (by positivity) (by linarith [circDist_le_abs ℓ u.2]) p)
        (by positivity) (by positivity)
    have hpos : 0 < (1 + |u.1|) ^ 2 * (1 + |u.2|) ^ 2 := by positivity
    dsimp only [G']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 u),
      latticeWeight, latticeWeight, ← mul_inv, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc _ ≤ ‖G u‖ * ((1 + |u.1|) ^ p * (1 + |u.2|) ^ p) *
          ((1 + |u.1|) ^ 2 * (1 + |u.2|) ^ 2) := by gcongr
      _ = ‖G u‖ * ((1 + |u.1|) ^ (p + 2) * (1 + |u.2|) ^ (p + 2)) := by
        simp only [pow_add]
        ring
      _ ≤ _ := hdec u
  have hseries :
      (∑' j : ℤ × ℤ, imageSign j * G' (y - (ℓ * (j.1 : ℝ), ℓ * (j.2 : ℝ)))) =
        P.derivativePropagator c0 ℓ 0 z w a y * (W y : ℂ) := by
    rw [P.derivativePropagator_eq_image c0 hc hℓ 0 hz w a y, ← tsum_mul_right]
    refine tsum_congr fun j => ?_
    have hp : W (y - (ℓ * (j.1 : ℝ), ℓ * (j.2 : ℝ))) = W y := by
      simp only [W, Prod.fst_sub, Prod.snd_sub, circDist_sub_int_mul]
    simp only [G', G, hp, mul_assoc]
  have h := norm_imageSeries_le hbound hℓ y
  rw [hseries, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 y)] at h
  rw [P.derivativePropagator_scale c0 hc hL k z w a, hy, norm_mul, ← hW, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hd, abs_of_nonneg (inv_nonneg.mpr hk.le)]
  change (2 ^ k)⁻¹ * d * ‖P.derivativePropagator c0 ℓ 0 z w a y‖ * W y ≤
    d * K / 2 ^ k * (imageRow ℓ y.1 * imageRow ℓ y.2)
  calc _ = ((2 : ℝ) ^ k)⁻¹ * d * (‖P.derivativePropagator c0 ℓ 0 z w a y‖ * W y) := by ring
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * d * (K * (imageRow ℓ y.1 * imageRow ℓ y.2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The derivative shell rows are bounded at every scale on the same ratio disc. A derivative
label gains one extra factor (2^{-k}) relative to the value-label row. -/
theorem derivativeGridDecay_moment_scale (hc : 0 < c0) (p : ℕ) (w : ℤˣ) (a : Fin 3) :
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) → ∀ j : Fin N × Fin N,
        let F (x : ℝ × ℝ) :=
          ‖P.derivativePropagator c0 L k z w a x‖ * scalePositionMoment L k p x
        (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
          (F (samplePoint L N j' - samplePoint L N j) +
            F (samplePoint L N j - samplePoint L N j')) ≤
          D * (if a = 0 then 1 else ((2 : ℝ) ^ k)⁻¹) * 2 ^ k := by
  obtain ⟨ρ, K, hρ, hρ2, hK, hdec⟩ := P.norm_planarDerivative_le c0 hc w a (p + 2)
  refine ⟨ρ, 2 * K * (2 * (1 + Real.pi / c0)) ^ 2, hρ, hρ2, by positivity,
    fun z hz k L hL N hN hsp j => ?_⟩
  let d : ℝ := if a = 0 then 1 else ((2 : ℝ) ^ k)⁻¹
  have hd : 0 ≤ d := by dsimp [d]; split_ifs <;> positivity
  have h := gridSum_le_of_imageRow c0 hc (mul_nonneg hd hK) k hL hN hsp
    (norm_weightedDerivative_imageRow_le P c0 hc hL k p (hz.trans_lt (hρ2.trans_lt (by norm_num)))
      w a hK (hdec z hz)) j
  exact h.trans_eq (by change 2 * (d * K) * (2 * (1 + Real.pi / c0)) ^ 2 * 2 ^ k = _; ring)

/-- A single ratio radius and row constant serve both chiralities and all derivative labels. -/
theorem derivativeGridDecay_moment_uniform (hc : 0 < c0) (p : ℕ) :
    ∃ ρ D : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ (k : ℕ) (L : ℝ), 0 < L →
      ∀ N : ℕ, 0 < N → L ≤ N * (Real.pi / c0) → ∀ (w : ℤˣ) (a : Fin 3) (j : Fin N × Fin N),
        let F (x : ℝ × ℝ) :=
          ‖P.derivativePropagator c0 L k z w a x‖ * scalePositionMoment L k p x
        (L / N) ^ 2 * ∑ j' : Fin N × Fin N,
          (F (samplePoint L N j' - samplePoint L N j) +
            F (samplePoint L N j - samplePoint L N j')) ≤
          D * (if a = 0 then 1 else ((2 : ℝ) ^ k)⁻¹) * 2 ^ k := by
  classical
  choose ρ D hρ hρ2 hD hbd using
    (fun s : ℤˣ × Fin 3 => P.derivativeGridDecay_moment_scale c0 hc p s.1 s.2)
  let U := (Finset.univ : Finset (ℤˣ × Fin 3))
  have hU : U.Nonempty := Finset.univ_nonempty
  let r := U.inf' hU ρ
  have hr (s : ℤˣ × Fin 3) : r ≤ ρ s := Finset.inf'_le _ (Finset.mem_univ _)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hU ρ
  refine ⟨r, ∑ s ∈ U, D s, (by dsimp only [r]; rw [hi]; exact hρ i), (hr (1, 0)).trans (hρ2 (1, 0)),
    Finset.sum_nonneg fun s _ => hD s, fun z hz k L hL N hN hsp w a j => ?_⟩
  have hD' : D (w, a) ≤ ∑ s ∈ U, D s :=
    Finset.single_le_sum (fun s _ => hD s) (Finset.mem_univ _)
  refine (hbd (w, a) z (hz.trans (hr _)) k L hL N hN hsp j).trans ?_
  gcongr

end TiltedIsing.Impl.Reference.GMT20Parameters
