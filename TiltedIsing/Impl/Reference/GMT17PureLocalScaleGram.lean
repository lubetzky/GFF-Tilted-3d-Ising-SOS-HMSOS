-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Tactic

/-!
# Gram vectors of the single-scale propagator, uniformly in the scale

Ingredient (d) of the cluster bound (the Gram–Hadamard bound inside the Battle–Brydges–Federbush
tree formula; D. Brydges, Les Houches 1984; A. Abdesselam, V. Rivasseau, arXiv:hep-th/9409094;
GMT17 §6.1, arXiv:1406.7710; BM04 §2, arXiv:cond-mat/0303319) at EVERY scale, for sub-step (5) of
the construction lemma. The scale-`0` version `positionPropagator_zero_gram` bounds
the Gram norms by the number of ALL infrared modes times the supremum of the multiplier; at scale
`k` that product grows like `2^k`. Here only the modes meeting the shell are counted: they satisfy
`2^k|q| < c₀`, there are at most `(4c₀L/(2^kπ))²` of them when the shell meets a mode at all
(otherwise none, `le_two_pow_mul_planeNorm_adaptedMode`), and the multiplier is at most
`12 · 2^k/(√Δ c₀)` on the shell (`|f_k| ≤ 1`, `|1+z| ≤ 3/2`, `|1+zχ̄_k| ≥ 1/2`,
`|D̄_ω(Mq)| = √Δ|q| ≥ √Δ c₀ 2^{-k-2}`). Hence `‖A x‖², ‖B y‖² ≤ Γ 2^{-k}`: the Gram constant of
GMT17 §6.1, `‖g^{(h)}‖_Gram ≤ C 2^{h/2}`, `h = -k`.

## Statement (all PROVEN; premises `0 < c₀`, `L > 0`, `‖z‖ ≤ 1/2`)

* `norm_shellMultiplier_le_scale`: `‖f_k(1+z)/((1+zχ̄_k)D̄_ω)(q)‖ ≤ 12 · 2^k / (√Δ c₀)` for all `q`.
* `sum_norm_shellMultiplier_le_scale`:
 `L^{-2} Σ_{n ∈ irModes} ‖f̃_k/D̄_ω(p_n)‖ ≤ 192 c₀/(π²√Δ) · 2^{-k}`.
* `positionPropagator_gram_scale`: Gram vectors `A, B` in `L²` of the discrete momentum measure with
 `G^{(k,z)}_L(x - y) = ⟪A x, B y⟫` and `‖A x‖², ‖B y‖² ≤ 192 c₀/(π²√Δ) · 2^{-k}`; the constant
 depends on `P` and `c₀` only (not on `k`, `L`, `z`, `ω`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace TiltedIsing.Impl.Reference

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- **The absorbed single-scale multiplier is `O(2^k)`** (PROVEN): for `‖z‖ ≤ 1/2`,
`‖f_k(1+z)/((1+zχ̄_k)D̄_ω)‖ ≤ 12 · 2^k / (√Δ c₀)` everywhere. -/
theorem norm_shellMultiplier_le_scale (hc : 0 < c0) (k : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (w : ℤˣ) (q : ℝ × ℝ) :
    ‖P.shellMultiplier c0 k z w q‖ ≤ 12 * 2 ^ k / (P.sqrtDisc * c0) := by
  have hs := P.sqrtDisc_pos
  by_cases h0 : P.irShell c0 k q = 0
  · simp only [shellMultiplier, absorbedShell, h0, Complex.ofReal_zero, zero_mul, zero_div,
      norm_zero]
    positivity
  have hS1 : |P.irShell c0 k q| ≤ 1 := by
    have h1 := P.irCutoff_mem c0 k q
    have h2 := P.irCutoff_mem c0 (k + 1) q
    unfold irShell
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hq : c0 / 2 ^ (k + 2) ≤ planeNorm q := by
    by_contra hlt
    push Not at hlt
    exact h0 (P.irShell_eq_zero_of_lt c0 hc k hlt)
  have hq0 : 0 < planeNorm q := lt_of_lt_of_le (by positivity) hq
  have hχ := P.irCutoff_mem c0 k q
  have hzχ : ‖z * (P.irCutoff c0 k q : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1]
    nlinarith [norm_nonneg z]
  have hden : 1 / 2 ≤ ‖1 + z * (P.irCutoff c0 k q : ℂ)‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(z * (P.irCutoff c0 k q : ℂ)))
    rw [sub_neg_eq_add, norm_neg, norm_one] at h
    linarith
  have hnum : ‖1 + z‖ ≤ 3 / 2 := by
    calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
      _ ≤ 3 / 2 := by rw [norm_one]; linarith
  unfold shellMultiplier absorbedShell
  rw [norm_div, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    P.norm_dispersion_chart w q, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by rw [pow_add]; ring
  have hq' : c0 ≤ 4 * 2 ^ k * planeNorm q := by
    rw [h2, div_le_iff₀ (by positivity)] at hq
    linarith
  calc |P.irShell c0 k q| * ‖1 + z‖ * (P.sqrtDisc * c0)
      ≤ 1 * (3 / 2) * (P.sqrtDisc * c0) := by gcongr
    _ = 12 * 2 ^ k * (1 / 2 * (P.sqrtDisc * (c0 / (4 * 2 ^ k)))) := by field_simp; ring
    _ ≤ 12 * 2 ^ k * (‖1 + z * (P.irCutoff c0 k q : ℂ)‖ * (P.sqrtDisc * planeNorm q)) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        linarith

/-- **The shell sum is `O(2^{-k})`** (PROVEN): only the modes with `2^k|q| < c₀` meet the shell,
and there are at most `(4c₀L/(2^kπ))²` of them once the shell meets a mode. -/
theorem sum_norm_shellMultiplier_le_scale (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (w : ℤˣ) :
    (L ^ 2)⁻¹ * ∑ n ∈ irModes c0 L, ‖P.shellMultiplier c0 k z w (adaptedMode L n)‖ ≤
      192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k := by
  have hs := P.sqrtDisc_pos
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hzero : ∀ n : ℤ × ℤ, c0 ≤ 2 ^ k * planeNorm (adaptedMode L n) →
      P.shellMultiplier c0 k z w (adaptedMode L n) = 0 := by
    intro n hn
    have h : P.irShell c0 k (adaptedMode L n) = 0 := by
      rw [P.irShell_scale c0 k]
      apply P.irShell_zero_eq_zero_of_le c0 hc
      rw [planeNorm_smul, abs_of_pos h2k]
      exact hn
    simp [shellMultiplier, absorbedShell, h]
  by_cases hsmall : L / 2 ^ k ≤ Real.pi / c0
  · rw [Finset.sum_eq_zero (fun n _ => by
      rw [hzero n (le_two_pow_mul_planeNorm_adaptedMode c0 hc hL k hsmall n), norm_zero]),
      mul_zero]
    positivity
  push Not at hsmall
  set R : ℝ := c0 * L / (2 ^ k * (2 * Real.pi)) with hR
  have hR0 : 0 < R := by positivity
  set M : ℤ := ⌈R⌉ with hM
  set box : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M with hbox
  set cap : ℝ := 12 * 2 ^ k / (P.sqrtDisc * c0) with hcap
  have hcap0 : 0 ≤ cap := by positivity
  have hcoord : ∀ n : ℤ × ℤ, P.shellMultiplier c0 k z w (adaptedMode L n) ≠ 0 →
      n ∈ box := by
    intro n hn
    have hlt : 2 ^ k * planeNorm (adaptedMode L n) < c0 := by
      by_contra hge; push Not at hge; exact hn (hzero n hge)
    have hc' : ∀ m : ℤ, |2 * Real.pi / L * ((m : ℝ) + 1 / 2)| ≤ planeNorm (adaptedMode L n) →
        m ∈ Finset.Icc (-M) M := by
      intro m hm
      have hlt' : 2 ^ k * |2 * Real.pi / L * ((m : ℝ) + 1 / 2)| < c0 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm h2k.le) hlt
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi / L)] at hlt'
      have hb : |(m : ℝ) + 1 / 2| < R := by
        rw [hR, lt_div_iff₀ (by positivity)]
        have : 2 ^ k * (2 * Real.pi / L * |(m : ℝ) + 1 / 2|) * L =
            |(m : ℝ) + 1 / 2| * (2 ^ k * (2 * Real.pi)) := by field_simp
        nlinarith
      have hMR : R ≤ (M : ℝ) := Int.le_ceil R
      rw [abs_lt] at hb
      rw [Finset.mem_Icc]
      constructor
      · have : (-(M : ℝ)) - 1 / 2 < (m : ℝ) := by linarith
        have h' : -M - 1 < m := by
          have : ((-M - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
      · have h' : m < M + 1 := by
          have : (m : ℝ) < ((M + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast this
        omega
    rw [hbox, Finset.mem_product]
    exact ⟨hc' n.1 (abs_fst_le_planeNorm (adaptedMode L n)),
      hc' n.2 (abs_snd_le_planeNorm (adaptedMode L n))⟩
  have hsum : ∑ n ∈ irModes c0 L, ‖P.shellMultiplier c0 k z w (adaptedMode L n)‖ ≤
      (box.card : ℝ) * cap := by
    rw [← Finset.sum_filter_of_ne (p := fun n => n ∈ box) (fun n _ hn =>
      hcoord n (fun h => hn (by rw [h, norm_zero])))]
    calc ∑ n ∈ (irModes c0 L).filter (fun n => n ∈ box),
          ‖P.shellMultiplier c0 k z w (adaptedMode L n)‖
        ≤ ∑ n ∈ (irModes c0 L).filter (fun n => n ∈ box), cap :=
          Finset.sum_le_sum fun n _ => P.norm_shellMultiplier_le_scale c0 hc k hz w _
      _ ≤ ∑ n ∈ box, cap :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.mp hn).2)
            (fun _ _ _ => hcap0)
      _ = (box.card : ℝ) * cap := by rw [Finset.sum_const, nsmul_eq_mul]
  have hM0 : 0 ≤ M := by rw [hM]; exact Int.ceil_nonneg hR0.le
  have hcard : (box.card : ℝ) = (2 * (M : ℝ) + 1) ^ 2 := by
    rw [hbox, Finset.card_product, Int.card_Icc]
    have : (M + 1 - -M).toNat = (2 * M + 1).toNat := by congr 1; ring
    rw [this]
    have h' : (((2 * M + 1).toNat : ℕ) : ℤ) = 2 * M + 1 := Int.toNat_of_nonneg (by omega)
    have h'' : (((2 * M + 1).toNat : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by exact_mod_cast h'
    push_cast [h'']
    ring
  have hMR : (M : ℝ) < R + 1 := Int.ceil_lt_add_one R
  have hbig : 1 / L < c0 / (2 ^ k * Real.pi) := by
    rw [div_lt_div_iff₀ hL (by positivity)]
    have := (div_lt_iff₀ hc).mp hsmall
    rw [div_mul_eq_mul_div, lt_div_iff₀ h2k] at this
    nlinarith
  have hbound : (2 * (M : ℝ) + 1) / L ≤ 4 * c0 / (2 ^ k * Real.pi) := by
    have hRL : 2 * R / L = c0 / (2 ^ k * Real.pi) := by rw [hR]; field_simp
    have hM' : (2 * (M : ℝ) + 1) / L ≤ (2 * R + 3) / L :=
      div_le_div_of_nonneg_right (by linarith) hL.le
    calc (2 * (M : ℝ) + 1) / L ≤ (2 * R + 3) / L := hM'
      _ = 2 * R / L + 3 * (1 / L) := by ring
      _ ≤ c0 / (2 ^ k * Real.pi) + 3 * (c0 / (2 ^ k * Real.pi)) := by
          rw [hRL]; gcongr
      _ = 4 * c0 / (2 ^ k * Real.pi) := by ring
  have hM1 : 0 ≤ (2 * (M : ℝ) + 1) / L := by
    have : (0 : ℝ) ≤ M := by exact_mod_cast hM0
    positivity
  calc (L ^ 2)⁻¹ * ∑ n ∈ irModes c0 L, ‖P.shellMultiplier c0 k z w (adaptedMode L n)‖
      ≤ (L ^ 2)⁻¹ * ((box.card : ℝ) * cap) := by gcongr
    _ = ((2 * (M : ℝ) + 1) / L) ^ 2 * cap := by rw [hcard]; field_simp
    _ ≤ (4 * c0 / (2 ^ k * Real.pi)) ^ 2 * cap := by gcongr
    _ = 192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k := by
        rw [hcap]; field_simp; ring

/-- **Gram representation of the single-scale propagator, uniform in the scale** (PROVEN,
premises `0 < c₀`, `L > 0`, `‖z‖ ≤ 1/2`): there are Gram vectors with
`G^{(k,z)}_L(x - y) = ⟪A x, B y⟫` and `‖A x‖², ‖B y‖² ≤ Γ · 2^{-k}`,
`Γ = 192 c₀/(π² √Δ)`, independent of `k`, `L`, `z`. -/
theorem positionPropagator_gram_scale (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (k : ℕ) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (w : ℤˣ) :
    ∃ A B : (ℝ × ℝ) → MeasureTheory.Lp ℂ 2
        (RG.infraredDiscreteMomentumMeasure (irModes c0 L) (adaptedMode L) (L ^ 2)⁻¹),
      (∀ x y, P.positionPropagator c0 L k z w (x - y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 ≤ 192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k) ∧
      (∀ y, ‖B y‖ ^ 2 ≤ 192 * c0 / (Real.pi ^ 2 * P.sqrtDisc) / 2 ^ k) := by
  obtain ⟨A, B, hAB, hA, hB⟩ := RG.infraredDiscreteGram_representation (irModes c0 L)
    (adaptedMode L) (L ^ 2)⁻¹ (by positivity) (P.shellMultiplier c0 k z w)
  have hK := P.sum_norm_shellMultiplier_le_scale c0 hc hL k hz w
  exact ⟨A, B, fun x y => hAB x y, fun x => (hA x).le.trans hK, fun y => (hB y).le.trans hK⟩

end GMT20Parameters

end TiltedIsing.Impl.Reference
