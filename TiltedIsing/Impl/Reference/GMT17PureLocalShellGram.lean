-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import TiltedIsing.Impl.RG.InfraredTorusDiscreteGram
import Mathlib.Tactic

/-!
# Gram vectors for the first-shell position propagator, uniformly in the volume

Ingredient (d) of the cluster bound (sub-step (3) of the construction lemma ) at
the first scale `J = 0`. In the tree (Battle–Brydges–Federbush) bound of a truncated expectation
(D. Brydges, *A short course on cluster expansions*, Les Houches 1984; A. Abdesselam,
V. Rivasseau, *Trees, forests and jungles*, 1995, arXiv:hep-th/9409094; GMT17 §6.1,
arXiv:1406.7710, and BM04, arXiv:cond-mat/0303319, §2), the determinant of the uncontracted
propagators is bounded by Gram–Hadamard. This needs Gram vectors whose norms are bounded
uniformly in the volume.

## Statement

* `positionPropagator c0 L j z w x = L^{-2} Σ_{n ∈ irModes} f̃_j(p_n)/D̄_ω(M p_n) e^{i p_n·x}` is
 the finite-torus single-scale propagator `⟨ψ^-_{y+x,ω} ψ^+_{y,ω}⟩` in adapted position
 coordinates. By direct computation it is the kernel `B C Wᵀ` of the colour-linear
 substitution of the integrated mode fields by the position fields of
 `GMT17PureLocalPositionQuartic`, with `C = diag (shellCovariance c0 L j z)`. That
 identification is NOT yet a Lean theorem.
* `positionPropagator_zero_gram` (PROVEN): for `c₀ > 0` and `L ≥ 1` there are Gram vectors
 `A x, B y` in `L²` of the discrete momentum measure with
 `positionPropagator c0 L 0 0 w (x - y) = ⟪A x, B y⟫` and
 `‖A x‖², ‖B y‖² ≤ (c₀/π + 5)² · 4/(√Δ c₀)`, independent of `L`. The vectors are
 `L^{-1} e^{i p·x} √|f̃/D̄|` (`RG.infraredDiscreteGram_bound`). The constant comes from
 `|f_0| ≤ 1`, from `|D̄_ω(Mq)| = √Δ|q|` (GMT20 (4.6)), from `f_0(q) = 0` for `|q| ≤ c₀/4`, and from
 `L^{-2} #irModes ≤ (c₀/π + 5)²`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.Reference

namespace GMT20Parameters

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The single-scale multiplier `f̃_j(q)/D̄_ω(Mq)` in adapted coordinates. -/
noncomputable def shellMultiplier (j : ℕ) (z : ℂ) (w : ℤˣ) (q : ℝ × ℝ) : ℂ :=
  P.absorbedShell c0 j z q / P.dispersion w (P.chart q)

/-- The finite-torus single-scale position propagator at displacement `x`. -/
noncomputable def positionPropagator (L : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  (((L ^ 2)⁻¹ : ℝ) : ℂ) * ∑ n ∈ irModes c0 L, P.shellMultiplier c0 j z w (adaptedMode L n) *
    Complex.exp (Complex.I * (RG.momentumPairing (adaptedMode L n) x : ℂ))

theorem norm_dispersion_chart (w : ℤˣ) (q : ℝ × ℝ) :
    ‖P.dispersion w (P.chart q)‖ = P.sqrtDisc * planeNorm q := by
  rw [dispersion_chart, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos P.sqrtDisc_pos]
  congr 1
  have hw : ((w : ℤ) : ℝ) ^ 2 = 1 := by
    have h : (w : ℤ) ^ 2 = 1 := by
      rcases Int.units_eq_one_or w with h | h <;> simp [h]
    exact_mod_cast h
  have hz : (-Complex.I * (q.1 : ℂ) + ((w : ℤ) : ℂ) * (q.2 : ℂ)) =
      ((((w : ℤ) : ℝ) * q.2 : ℝ) : ℂ) + ((-q.1 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hz, Complex.norm_add_mul_I, planeNorm]
  congr 1
  rw [mul_pow, hw]
  ring

/-- The first shell vanishes for `|q| ≤ c₀/4` and is bounded by one. -/
theorem irShell_zero_bound (hc : 0 < c0) (q : ℝ × ℝ) :
    |P.irShell c0 0 q| ≤ 1 ∧ (P.irShell c0 0 q ≠ 0 → c0 / 4 < planeNorm q) := by
  unfold irShell irCutoff irProfile
  set a := P.chi (2 * ((2 : ℝ) ^ 0 * planeNorm q) / c0)
  set b := P.chi (2 * ((2 : ℝ) ^ (0 + 1) * planeNorm q) / c0)
  have ha0 : 0 ≤ a := P.chi.nonneg _
  have ha1 : a ≤ 1 := P.chi.le_one _
  have hb0 : 0 ≤ b := P.chi.nonneg _
  have hb1 : b ≤ 1 := P.chi.le_one _
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun hne => ?_⟩
  by_contra hle
  push Not at hle
  have hq := planeNorm_nonneg q
  have h1 : 2 * ((2 : ℝ) ^ 0 * planeNorm q) / c0 ≤ 1 := by
    rw [div_le_one hc]; norm_num; linarith
  have h2 : 2 * ((2 : ℝ) ^ (0 + 1) * planeNorm q) / c0 ≤ 1 := by
    rw [div_le_one hc]; norm_num; linarith
  apply hne
  have ha : a = 1 := P.chi.eq_one _ h1
  have hb : b = 1 := P.chi.eq_one _ h2
  rw [ha, hb, sub_self]

/-- The first-shell multiplier is bounded by `4/(√Δ c₀)` at every antiperiodic mode. -/
theorem norm_shellMultiplier_zero_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L) (w : ℤˣ)
    (n : ℤ × ℤ) :
    ‖P.shellMultiplier c0 0 0 w (adaptedMode L n)‖ ≤ 4 / (P.sqrtDisc * c0) := by
  set q := adaptedMode L n
  have hq : 0 < planeNorm q := by
    unfold planeNorm
    apply Real.sqrt_pos.mpr
    by_contra hle
    push Not at hle
    apply adaptedMode_ne_zero hL n
    have h1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    have h2 : q.2 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg q.2]
    exact Prod.ext h1 h2
  obtain ⟨hb, hsupp⟩ := P.irShell_zero_bound c0 hc q
  have hS : P.absorbedShell c0 0 0 q = (P.irShell c0 0 q : ℂ) := by
    simp [absorbedShell]
  have hD : 0 < P.sqrtDisc * planeNorm q := mul_pos P.sqrtDisc_pos hq
  unfold shellMultiplier
  rw [norm_div, hS, Complex.norm_real, Real.norm_eq_abs, norm_dispersion_chart]
  by_cases h0 : P.irShell c0 0 q = 0
  · rw [h0, abs_zero, zero_div]
    exact div_nonneg (by norm_num) (mul_pos P.sqrtDisc_pos hc).le
  · have hlt := hsupp h0
    have hs := P.sqrtDisc_pos
    rw [div_le_div_iff₀ hD (mul_pos hs hc)]
    calc |P.irShell c0 0 q| * (P.sqrtDisc * c0) ≤ 1 * (P.sqrtDisc * c0) :=
          mul_le_mul_of_nonneg_right hb (mul_pos hs hc).le
      _ = 4 * (P.sqrtDisc * (c0 / 4)) := by ring
      _ ≤ 4 * (P.sqrtDisc * planeNorm q) := by
          have := mul_lt_mul_of_pos_left hlt hs
          linarith

/-- `L^{-2} #irModes ≤ (c₀/π + 5)²` for `L ≥ 1`. -/
theorem card_irModes_le (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) :
    (L ^ 2)⁻¹ * ((irModes c0 L).card : ℝ) ≤ (c0 / Real.pi + 5) ^ 2 := by
  set R := irBoxRadius c0 L
  have hLpos : 0 < L := by linarith
  have hcard : (irModes c0 L).card ≤ ((2 * R + 1).toNat) ^ 2 := by
    unfold irModes
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Int.card_Icc, sq]
    apply le_of_eq
    congr 1 <;> congr 1 <;> ring
  have hceil : (⌈c0 * L / (2 * Real.pi)⌉ : ℝ) < c0 * L / (2 * Real.pi) + 1 :=
    Int.ceil_lt_add_one _
  have hpos : 0 < c0 * L / (2 * Real.pi) := by positivity
  have hceil1 : (1 : ℤ) ≤ ⌈c0 * L / (2 * Real.pi)⌉ := Int.one_le_ceil_iff.mpr hpos
  have hR : (R : ℝ) < c0 * L / (2 * Real.pi) + 2 := by
    simp only [R, irBoxRadius]; push_cast; linarith
  have hR0 : 0 ≤ 2 * R + 1 := by simp only [R, irBoxRadius]; omega
  have hnat : (((2 * R + 1).toNat : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by
    have : (((2 * R + 1).toNat : ℕ) : ℤ) = 2 * R + 1 := Int.toNat_of_nonneg hR0
    exact_mod_cast this
  have hcard' : ((irModes c0 L).card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 2 := by
    rw [← hnat]; exact_mod_cast hcard
  have hRnn : 0 ≤ 2 * (R : ℝ) + 1 := by exact_mod_cast hR0
  have hbound : 2 * (R : ℝ) + 1 ≤ L * (c0 / Real.pi + 5) := by
    have hpi := Real.pi_pos
    have e : 2 * (c0 * L / (2 * Real.pi)) = L * (c0 / Real.pi) := by field_simp
    nlinarith
  have hsq : (2 * (R : ℝ) + 1) ^ 2 ≤ (L * (c0 / Real.pi + 5)) ^ 2 :=
    pow_le_pow_left₀ hRnn hbound 2
  rw [inv_mul_le_iff₀ (by positivity)]
  calc ((irModes c0 L).card : ℝ) ≤ (2 * (R : ℝ) + 1) ^ 2 := hcard'
    _ ≤ (L * (c0 / Real.pi + 5)) ^ 2 := hsq
    _ = L ^ 2 * (c0 / Real.pi + 5) ^ 2 := by ring

/-- **Gram representation of the first-shell propagator, uniform in the volume** (PROVEN). -/
theorem positionPropagator_zero_gram (hc : 0 < c0) {L : ℝ} (hL : 1 ≤ L) (w : ℤˣ) :
    ∃ A B : (ℝ × ℝ) → MeasureTheory.Lp ℂ 2
        (RG.infraredDiscreteMomentumMeasure (irModes c0 L) (adaptedMode L) (L ^ 2)⁻¹),
      (∀ x y, P.positionPropagator c0 L 0 0 w (x - y) = ⟪A x, B y⟫_ℂ) ∧
      (∀ x, ‖A x‖ ^ 2 ≤ (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))) ∧
      (∀ y, ‖B y‖ ^ 2 ≤ (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0))) := by
  have hLpos : 0 < L := by linarith
  have hcap : ∀ n ∈ irModes c0 L,
      ‖P.shellMultiplier c0 0 0 w (adaptedMode L n)‖ ≤ 4 / (P.sqrtDisc * c0) :=
    fun n _ => P.norm_shellMultiplier_zero_le c0 hc hLpos w n
  obtain ⟨A, B, hAB, hA, hB⟩ := RG.infraredDiscreteGram_bound (irModes c0 L) (adaptedMode L)
    (L ^ 2)⁻¹ (4 / (P.sqrtDisc * c0)) (by positivity) (P.shellMultiplier c0 0 0 w) hcap
  have hcapnn : 0 ≤ 4 / (P.sqrtDisc * c0) := by
    exact div_nonneg (by norm_num) (mul_pos P.sqrtDisc_pos hc).le
  have hK : (L ^ 2)⁻¹ * ((irModes c0 L).card : ℝ) * (4 / (P.sqrtDisc * c0)) ≤
      (c0 / Real.pi + 5) ^ 2 * (4 / (P.sqrtDisc * c0)) :=
    mul_le_mul_of_nonneg_right (card_irModes_le c0 hc hL) hcapnn
  exact ⟨A, B, fun x y => hAB x y, fun x => (hA x).trans hK, fun y => (hB y).trans hK⟩

end GMT20Parameters

end TiltedIsing.Impl.Reference
