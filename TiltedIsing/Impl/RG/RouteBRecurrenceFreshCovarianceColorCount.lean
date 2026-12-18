-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshColorCount

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthColorCount
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedDegree
import TiltedIsing.Impl.RG.RouteBRecurrenceFreshChildNormalized
import Mathlib.Tactic

/-! # Colour count with the residual-entry multiplicity and ratio -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The positive-field colour bound spends one degree reserve for the
number of covariance marks and one for the mixed residual ratio. The
underlying tested child masses are the allocated cover masses. -/
theorem packet9_fieldCovarianceColor_count_of_coverMass :
    ∃ K : ℝ, 0 < K ∧
    ∀ {r m : ℕ}, 1 ≤ r → ∀ (word : SourceWord) (hw : word.length = m + 1)
      (owner : Fin (m + 1) → Fin (r + 1)) (U : Fin (r + 1) → SourceWord → Raw)
      (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
      (ordinary : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
      {κ b s c₁ cΓ : ℝ} (ζ : ℂ), 0 < b → 0 < s → 0 ≤ c₁ → 0 < cΓ → ζ ≠ 0 →
    let a := (17 / 16 : ℝ) ^ 2
    a * (1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ / ‖ζ‖) / b)) ≤ 1 →
    ∀ (B : Fin (r + 1) → ENNReal), (∀ i, B i < ⊤) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s ≤ B i) →
    let M := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    let alloc := owner ∘ Fin.cast hw
    let f (d : JetKernelOneStepColorDatum (r + 1)) :=
      ∑ _ : Equiv.Perm (Fin d.external), ∑ _ : ChannelIx d.family,
        ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ)
    (∑' d : JetKernelOneStepColorDatum (r + 1), if r ≤ d.pairs then
      f d * ENNReal.ofReal
        (((r + (d.pairs - r) ^ 2 : ℕ) : ℝ) * (17 / 16 : ℝ) ^ (∑ i, (d.degree i + 2))) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M i (d.degree i) l else 0
      else 0) ≤
      ENNReal.ofReal K * (ENNReal.ofReal (item5InheritedAllocationFactor word alloc) *
        (ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * r) * (c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, B i)) := by
  obtain ⟨K, hK, hpay⟩ := item4_polynomial_paid_by_degree_reserve 2
    (show (0 : ℝ) < 16 / 17 by norm_num) (show (16 / 17 : ℝ) < 1 by norm_num)
  refine ⟨K, hK, ?_⟩
  intro r m hr word hw owner U A ordinary κ b s c₁ cΓ ζ hb hs h₁ hΓ hζ a hreserve B hB hOrd hTest M alloc f
  let labels (d : JetKernelOneStepColorDatum (r + 1)) i :=
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M i (d.degree i) l else 0
  have ha : 0 ≤ a := by unfold a; positivity
  have hpoint (d : JetKernelOneStepColorDatum (r + 1)) (hd : r ≤ d.pairs) :
      ENNReal.ofReal
          (((r + (d.pairs - r) ^ 2 : ℕ) : ℝ) * (17 / 16 : ℝ) ^ (∑ i, (d.degree i + 2))) ≤
        ENNReal.ofReal K * ∏ i, ENNReal.ofReal (a ^ (d.degree i + 2)) := by
    let N := ∑ i, (d.degree i + 2)
    let n : ℝ := ((r + (d.pairs - r) ^ 2 : ℕ) : ℝ)
    have hcnt : n ≤ ((N : ℝ) + 1) ^ 2 := by
      have h := item5_covarianceBirth_count_le_totalDegree d (by simpa using hd)
      have hn : r + (d.pairs - r) ^ 2 ≤ (N + 1) ^ 2 := by
        simpa only [Nat.add_sub_cancel, N, Nat.add_comm 1] using h
      unfold n
      exact_mod_cast hn
    have hρ : 0 ≤ (16 / 17 : ℝ) := by norm_num
    have hpaid := hpay N
    rw [one_pow, mul_one] at hpaid
    have hweighted : n * (16 / 17 : ℝ) ^ N ≤ K :=
      (mul_le_mul_of_nonneg_right hcnt (pow_nonneg hρ N)).trans hpaid
    have hpow : (16 / 17 : ℝ) * a = 17 / 16 := by norm_num [a]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => pow_nonneg ha (d.degree i + 2)),
      Finset.prod_pow_eq_pow_sum, ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (n * (16 / 17 : ℝ) ^ N) * a ^ N := by rw [mul_assoc, ← mul_pow, hpow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hweighted (pow_nonneg ha N)
  have hcount := packet9_fieldBirthColor_count_of_coverMass (by omega) word hw owner U A ordinary ζ hb hs h₁ hΓ hζ
    ha hreserve B hB hOrd hTest
  refine le_trans ?_ (mul_le_mul_right hcount _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun d => ?_
  by_cases hd : r ≤ d.pairs
  · rw [ite_eq_left hd]
    change _ ≤ ENNReal.ofReal K * (f d * ∏ i, ENNReal.ofReal (a ^ (d.degree i + 2)) * labels d i)
    rw [Finset.prod_mul_distrib]
    let p := ∏ i, labels d i
    let n := ENNReal.ofReal (((r + (d.pairs - r) ^ 2 : ℕ) : ℝ) *
      (17 / 16 : ℝ) ^ (∑ i, (d.degree i + 2)))
    let a' := ∏ i, ENNReal.ofReal (a ^ (d.degree i + 2))
    change f d * n * p ≤ ENNReal.ofReal K * (f d * (a' * p))
    calc
      _ = n * f d * p := by rw [mul_comm (f d) n]
      _ ≤ (ENNReal.ofReal K * a') * f d * p :=
        mul_le_mul_left (mul_le_mul_left (hpoint d hd) (f d)) p
      _ = _ := by ac_rfl
  · rw [ite_eq_right hd]
    exact zero_le

/-- The covariance child labels carry no extra allowance in the
engineering identity. The allowance is charged in the colour count. -/
theorem packet9_fieldCovariance_colorFactor {r m : ℕ}
    (d : JetKernelOneStepColorDatum (r + 2)) (first : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (hw : rest.length = m) (owner : Fin (m + 1) → Fin (r + 2))
    (h : ChannelIx d.family) (C : Fin (r + 2) → ENNReal)
    {b s c₁ cΓ θ : ℝ} (ζ : ℂ) (hb : 0 < b) (hs : 0 < s)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hζ : ζ ≠ 0) :
    let word := first :: rest
    let alloc := owner ∘ Fin.cast (congrArg (· + 1) hw : word.length = m + 1)
    let n i := (d.family.words i).length
    let g i := if i ∈ Set.range owner then b ^ n i / (n i).factorial * s ^ ((n i : ℝ) / 2)
      else sineBranchDegreeWeight b s (n i)
    let cap i := ‖ζ⁻¹ ^ (n i / 2)‖ₑ * (ENNReal.ofReal (g i))⁻¹ *
      C i
    let t := s / 2
    let N : ℂ := ((m + 1).factorial : ℂ)⁻¹ * ((r + 2).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d.family * ∏ i, (((item5AllocationSlots owner i).length).factorial : ℂ)
    let E := (d.external.factorial : ENNReal)⁻¹ * ENNReal.ofReal
      (b ^ d.external / d.external.factorial * t ^ (-engineeringDimension d.external (m + 1))) * ‖N‖ₑ
    let S (v : {v : Fin (r + 2) // v ≠ owner 0}) := v.val ∈ Set.range owner
    let p := (Finset.univ.filter S).card
    let a := (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ
    let l := c₁ / s
    let L := ENNReal.ofReal (∏ _v : {v // S v}, a) * ENNReal.ofReal (∏ _v : {v // ¬ S v}, l)
    ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
      ((E * ENNReal.ofReal ((cΓ * s) ^ (d.pairs - h.1.val.toList.length))) * ((∏ i, cap i) * L)) =
      ENNReal.ofReal (item5InheritedColorFactor d word alloc b s (c₁ / ‖ζ‖) (cΓ / ‖ζ‖) ζ *
        ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) - 2) *
          (cΓ / c₁) ^ ((1 - θ) * (p : ℝ)) * s ^ (-(2 * θ * (p : ℝ))))) *
      ∏ i, C i := by
  intro word alloc n g cap t N E S p a l L
  let fee i := ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2))
  let M i := (fee i)⁻¹ * C i
  have hcancel (i) : fee i * M i = C i := by
    have hfee : fee i ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    change fee i * ((fee i)⁻¹ * C i) = C i
    rw [← mul_assoc, ENNReal.mul_inv_cancel hfee ENNReal.ofReal_ne_top, one_mul]
  have h := packet9_fieldBirth_colorFactor_with_degreeAllowance d first rest hw owner h M
    (θ := θ) ζ hb hs h₁ hΓ hζ
  dsimp only at h
  have hcancel' (i) : ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.degree i + 2)) * M i = C i :=
    hcancel i
  simpa only [hcancel'] using h

end TiltedIsing.Impl.RG.Weak51
end
