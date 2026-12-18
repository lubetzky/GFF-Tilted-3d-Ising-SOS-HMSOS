-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorNearQuadrature

import TiltedIsing.Impl.Sector.FreeCentralSectorCellStencil
import TiltedIsing.Impl.Sector.FreeCentralSectorLogTaylor
import TiltedIsing.Impl.Transfer.FreeWeightUniform

/-! # Uniform far-cell and deleted determinant estimates

The centered quadrature is compared with a five-point stencil exact on
quadratics. Its full-period shifts permute the Fourier grid and cancel in
the full sum. Only a bounded number of near centers remain in the
cancellation, and the errors on the far cells are summable by annuli.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Set
open scoped Classical

noncomputable section

private theorem gridSymbol_line (ρ : OpenDensitySimplex) (z : Circle × Circle)
    (v : ℝ × ℝ) (t : ℝ) :
    freeSectorLineJet ((freeWeights ρ 1 : ℂ) * (z.1 : ℂ)) ((freeWeights ρ 2 : ℂ) * (z.2 : ℂ))
      v 0 t = freeSectorGridSymbol ρ (z * freeSectorMomentumPoint (t • v)) := by
  simp [freeSectorLineJet, freeSectorGridSymbol, freeSectorMomentumPoint, Circle.coe_mul, Circle.coe_exp,
    Complex.ofReal_mul, mul_assoc]

private theorem logLinePolynomial_offset (T : RGTorusShape) (a b : ℂ) :
    ∃ c : Fin 6 → ℝ, ∀ u : ℝ × ℝ,
      freeSectorLogLinePolynomial a b (freeSectorReciprocalShift T u) =
        freeSectorOffsetQuadratic c u := by
  let x : ℂ := T.basis.i₁₁
  let y : ℂ := T.basis.i₂₁
  let z : ℂ := -((T.basis.i₁₂ : ℝ) : ℂ)
  let w : ℂ := -((T.basis.i₂₂ : ℝ) : ℂ)
  let s := 1 + a + b
  let l₁ := (a * (x * Complex.I) + b * (z * Complex.I)) / s
  let l₂ := (a * (y * Complex.I) + b * (w * Complex.I)) / s
  let q₁₁ := (a * (x * Complex.I) ^ 2 + b * (z * Complex.I) ^ 2) / s - l₁ ^ 2
  let q₁₂ := (a * (x * Complex.I) * (y * Complex.I) + b * (z * Complex.I) * (w * Complex.I)) / s -
    l₁ * l₂
  let q₂₂ := (a * (y * Complex.I) ^ 2 + b * (w * Complex.I) ^ 2) / s - l₂ ^ 2
  refine ⟨![Real.log ‖s‖, l₁.re, l₂.re, q₁₁.re / 2, q₁₂.re, q₂₂.re / 2], fun u => ?_⟩
  let v := freeSectorReciprocalShift T u
  have hv₁ : ((v.1 : ℝ) : ℂ) = x * (u.1 : ℂ) + y * (u.2 : ℂ) := by
    simp [v, freeSectorReciprocalShift, freeSectorLogWeightTilt, x, y]
  have hv₂ : ((v.2 : ℝ) : ℂ) = z * (u.1 : ℂ) + w * (u.2 : ℂ) := by
    simp [v, freeSectorReciprocalShift, freeSectorLogWeightTilt, z, w]
    ring
  have h₀ : freeSectorLineJet a b v 0 0 = s := by simp [freeSectorLineJet, s]
  have h₁ : freeSectorLineJet a b v 1 0 / s = (u.1 : ℂ) * l₁ + (u.2 : ℂ) * l₂ := by
    simp only [freeSectorLineJet, Nat.one_ne_zero, ite_false, zero_add, pow_one,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, hv₁, hv₂, l₁, l₂]
    simp only [div_eq_mul_inv]
    ring
  have h₂ : freeSectorLineJet a b v 2 0 / s - (freeSectorLineJet a b v 1 0 / s) ^ 2 =
      ((u.1 : ℂ) ^ 2) * q₁₁ + (2 * (u.1 : ℂ) * (u.2 : ℂ)) * q₁₂ + ((u.2 : ℂ) ^ 2) * q₂₂ := by
    rw [h₁]
    norm_num [freeSectorLineJet, hv₁, hv₂, q₁₁, q₁₂, q₂₂, l₁, l₂, div_eq_mul_inv]
    ring
  change freeSectorLogLinePolynomial a b v = _
  unfold freeSectorOffsetQuadratic
  dsimp only [freeSectorLogLinePolynomial]
  rw [h₀, h₂, h₁]
  simp [Complex.add_re, Complex.mul_re, pow_two]
  ring

private theorem freeSectorGridSymbol_upper_distance (ρ : OpenDensitySimplex) (z : Circle × Circle) :
    ‖freeSectorGridSymbol ρ z‖ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * freeSectorNodeDistance ρ z := by
  have h (p : ℝ × ℝ) (hp : freeDispersion (freeWeights ρ) p = 0) :
      ‖freeSectorGridSymbol ρ z‖ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * freeSectorAngularDistance p z := by
    obtain ⟨k, hk, hdist⟩ := freeSectorAngularDistance_exists_lift p z
    simpa only [hp, sub_zero, hdist, ← freeSectorGridSymbol_momentumPoint, hk] using
      freeSectorDispersion_lipschitz ρ k p
  obtain ⟨hp, hn⟩ := Transfer.freeDispersion_prescribed_zeros ρ
  unfold freeSectorNodeDistance
  rw [mul_min_of_nonneg _ _ (by
    exact add_nonneg (Transfer.freeWeights_positive ρ _).le (Transfer.freeWeights_positive ρ _).le)]
  exact le_min (h _ hp) (h _ hn)

private theorem freeSector_compact_weightBound (K : Set OpenDensitySimplex) (hK : IsCompact K) :
    ∃ A : ℝ, 0 < A ∧ ∀ ρ ∈ K, 1 + (freeWeights ρ 1 + freeWeights ρ 2) ≤ A := by
  by_cases hne : K.Nonempty
  · obtain ⟨ρ, _, hm⟩ := hK.exists_isMaxOn hne
      ((Transfer.continuous_freeWeights 1).add (Transfer.continuous_freeWeights 2)).continuousOn
    refine ⟨1 + (freeWeights ρ 1 + freeWeights ρ 2), ?_, fun σ hσ => add_le_add_right (hm hσ) 1⟩
    linarith [Transfer.freeWeights_positive ρ 1, Transfer.freeWeights_positive ρ 2]
  · exact ⟨1, zero_lt_one, fun ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩

private theorem freeSectorReciprocalShift_zero (T : RGTorusShape) :
    freeSectorReciprocalShift T 0 = 0 := by
  apply Prod.ext <;> simp [freeSectorReciprocalShift, freeSectorLogWeightTilt]

private theorem freeSectorMomentumPoint_zero : freeSectorMomentumPoint 0 = 1 := by
  simp [freeSectorMomentumPoint]

private theorem sum_periodStep_translate (T : RGTorusShape) (θ : Circle × Circle)
    (f : Circle × Circle → ℝ) (b : Bool) (inverse : Bool) :
    ∑ z ∈ freeSectorCharacterGrid T θ, f (freeSectorReciprocalCellPoint T z
      (if inverse then -freeSectorPeriodStep b else freeSectorPeriodStep b)) =
        ∑ z ∈ freeSectorCharacterGrid T θ, f z := by
  let a := freeSectorMomentumPoint (freeSectorReciprocalShift T (freeSectorPeriodStep b))
  have h (z : Circle × Circle) :
      z * a ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ :=
    freeSectorPeriodStep_translate_mem T θ z b
  have hinv (z : Circle × Circle) :
      z * a⁻¹ ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ := by
    have he := h (z * a⁻¹)
    simpa only [inv_mul_cancel_right] using he.symm
  have hsum (d : Circle × Circle)
      (hd : ∀ z, z * d ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ)
      (hi : ∀ z, z * d⁻¹ ∈ freeSectorCharacterGrid T θ ↔ z ∈ freeSectorCharacterGrid T θ) :
      (∑ z ∈ freeSectorCharacterGrid T θ, f (z * d)) =
        ∑ z ∈ freeSectorCharacterGrid T θ, f z := by
    apply Finset.sum_nbij' (fun z => z * d) (fun z => z * d⁻¹)
    · exact fun z hz => (hd z).2 hz
    · exact fun z hz => (hi z).2 hz
    · exact fun z _ => mul_inv_cancel_right z d
    · exact fun z _ => inv_mul_cancel_right z d
    · exact fun _ _ => rfl
  cases inverse
  · exact hsum a h hinv
  · simp only [ite_true, freeSectorReciprocalCellPoint, freeSectorReciprocalShift_neg, freeSectorMomentumPoint_neg]
    exact hsum a⁻¹ hinv (by simpa only [inv_inv] using h)

private theorem sum_stencil_cancel (T : RGTorusShape) (θ : Circle × Circle)
    (f : Circle × Circle → ℝ) :
    ∑ z ∈ freeSectorCharacterGrid T θ,
      (f z - freeSectorOffsetStencil (f ∘ freeSectorReciprocalCellPoint T z)) = 0 := by
  have hsteps (b inverse : Bool) :
      ∑ z ∈ freeSectorCharacterGrid T θ, f (freeSectorReciprocalCellPoint T z
        (if inverse then -freeSectorPeriodStep b else freeSectorPeriodStep b)) =
        ∑ z ∈ freeSectorCharacterGrid T θ, f z :=
    sum_periodStep_translate T θ f b inverse
  simp only [freeSectorOffsetStencil, Function.comp_apply, freeSectorReciprocalCellPoint,
    freeSectorReciprocalShift_zero, freeSectorMomentumPoint_zero, mul_one, Finset.sum_sub_distrib,
    div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have h₁ := hsteps true false
  have h₂ := hsteps true true
  have h₃ := hsteps false false
  have h₄ := hsteps false true
  simp only [Bool.false_eq_true, ite_false, ite_true, freeSectorReciprocalCellPoint] at h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  ring

private theorem freeSector_far_cell_stencil (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (H : ℝ) (hshape : rgTorusShapeNorm T ≤ H) (θ z : Circle × Circle)
    (hz : z ∈ freeSectorCharacterGrid T θ \ freeSectorNearGrid T ρ θ H)
    {c A : ℝ} (hc : 0 < c) (hA : 0 < A)
    (hweight : 1 + (freeWeights ρ 1 + freeWeights ρ 2) ≤ A)
    (hlower : ∀ y : Circle × Circle, c * freeSectorNodeDistance ρ y ≤ ‖freeSectorGridSymbol ρ y‖) :
    let cut := fun y => Real.log (max (c * freeSectorFarRadius T H) ‖freeSectorGridSymbol ρ y‖)
    |freeSectorCellLogMean T ρ z - freeSectorOffsetStencil (cut ∘ freeSectorReciprocalCellPoint T z)| ≤
      (2 * (4 * A * max 1 H * Real.pi / c) ^ 3) *
        ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3 := by
  let d := freeSectorNodeDistance ρ z
  let R := freeSectorFarRadius T H
  let δ := c * d / 2
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hf : 2 * R < d := by
    obtain ⟨hzG, hzU⟩ := Finset.mem_sdiff.mp hz
    exact lt_of_not_ge (fun h => hzU (freeSectorNearGrid_iff_radius.mpr ⟨hzG, h⟩))
  have hd : 0 < d := (by linarith [freeSectorFarRadius_pos T H] : 0 < 2 * R).trans hf
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hR : 0 < R := freeSectorFarRadius_pos T H
  have hδR : c * R ≤ δ := by
    dsimp [δ]
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hf.le)]
  let a := (freeWeights ρ 1 : ℂ) * (z.1 : ℂ)
  let b := (freeWeights ρ 2 : ℂ) * (z.2 : ℂ)
  have hnorma : ‖a‖ = freeWeights ρ 1 := by
    simp [a, Complex.norm_real, Circle.norm_coe, Real.norm_eq_abs,
      abs_of_pos (Transfer.freeWeights_positive ρ 1)]
  have hnormb : ‖b‖ = freeWeights ρ 2 := by
    simp [b, Complex.norm_real, Circle.norm_coe, Real.norm_eq_abs,
      abs_of_pos (Transfer.freeWeights_positive ρ 2)]
  have hA' : ‖a‖ + ‖b‖ ≤ A := by rw [hnorma, hnormb]; linarith
  have hδA : δ ≤ A := calc
    _ ≤ c * d := by dsimp [δ]; nlinarith
    _ ≤ ‖freeSectorGridSymbol ρ z‖ := hlower z
    _ ≤ (1 : ℝ) + (‖a‖ + ‖b‖) := by
      change ‖1 + a + b‖ ≤ _
      calc
        _ ≤ ‖1 + a‖ + ‖b‖ := norm_add_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖a‖) + ‖b‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by simp [add_assoc]
    _ ≤ A := by simpa only [hnorma, hnormb] using hweight
  obtain ⟨q, hq⟩ := logLinePolynomial_offset T a b
  let f := freeSectorLogSymbol ρ ∘ freeSectorReciprocalCellPoint T z
  let cut := fun y => Real.log (max (c * R) ‖freeSectorGridSymbol ρ y‖)
  let E := (A / δ) ^ 3 * R ^ 3
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hden (v : ℝ × ℝ) (hv : ‖v‖ ≤ R) :
      δ ≤ ‖freeSectorGridSymbol ρ (z * freeSectorMomentumPoint v)‖ := by
    have hlo := freeSectorNodeDistance_lower_far hz v hv
    exact (by rw [show δ = c * (d / 2) by dsimp [δ]; ring]; exact mul_le_mul_of_nonneg_left hlo hc.le :
      δ ≤ c * freeSectorNodeDistance ρ (z * freeSectorMomentumPoint v)).trans (hlower _)
  have hTaylor (u : ℝ × ℝ) (hu : ‖freeSectorReciprocalShift T u‖ ≤ R) :
      |f u - freeSectorOffsetQuadratic q u| ≤ E := by
    let v := freeSectorReciprocalShift T u
    have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : δ ≤ ‖freeSectorLineJet a b v 0 t‖ := by
      rw [gridSymbol_line]
      apply hden
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)).trans (by simpa using hu)
    have h := freeSector_logLine_taylor_bound a b v hA' hδ hδA hF
    have he : Real.log ‖freeSectorLineJet a b v 0 1‖ = f u := by
      rw [gridSymbol_line, one_smul]
      rfl
    rw [he, hq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 3) (by positivity))
  have hcell (u : ℝ × ℝ) (hu : u ∈ freeSectorPrincipalSquare) :
      |f u - freeSectorOffsetQuadratic q u| ≤ E := by
    apply hTaylor u
    refine (freeSectorReciprocalShift_norm_of_mem T H hshape hu).trans ?_
    exact div_le_div_of_nonneg_right (by gcongr; exact le_max_right 1 H) hn.le
  have hstep (q : Bool) : ‖freeSectorReciprocalShift T (freeSectorPeriodStep q)‖ ≤ R :=
    freeSectorReciprocalShift_periodStep_le T H hshape q
  have hstepNeg (q : Bool) : ‖freeSectorReciprocalShift T (-freeSectorPeriodStep q)‖ ≤ R := by
    rw [freeSectorReciprocalShift_neg, norm_neg]
    exact hstep q
  have hcenter : f 0 = freeSectorOffsetQuadratic q 0 := by
    rw [← hq, freeSectorReciprocalShift_zero]
    change Real.log ‖freeSectorGridSymbol ρ (z * freeSectorMomentumPoint (freeSectorReciprocalShift T 0))‖ = _
    rw [freeSectorReciprocalShift_zero, freeSectorMomentumPoint_zero, mul_one]
    simp [freeSectorLogLinePolynomial, freeSectorLineJet, freeSectorGridSymbol, a, b]
  have hsame (u : ℝ × ℝ) (hu : ‖freeSectorReciprocalShift T u‖ ≤ R) :
      cut (freeSectorReciprocalCellPoint T z u) = f u := by
    change Real.log (max (c * R) ‖freeSectorGridSymbol ρ (z * freeSectorMomentumPoint
      (freeSectorReciprocalShift T u))‖) = _
    rw [max_eq_right (hδR.trans (hden _ hu))]
    rfl
  have hzero : ‖freeSectorReciprocalShift T (0 : ℝ × ℝ)‖ ≤ R := by
    rw [freeSectorReciprocalShift_zero, norm_zero]
    exact hR.le
  have hstencil := freeSectorOffsetMean_sub_stencil_le f q
    (freeSectorLogSymbol_cell_integrable T (Finset.mem_sdiff.mp hz).1) hE hcell hcenter
    (fun b => hTaylor _ (hstep b)) (fun b => hTaylor _ (hstepNeg b))
  have heq : freeSectorOffsetStencil (cut ∘ freeSectorReciprocalCellPoint T z) =
      freeSectorOffsetStencil f := by
    simp only [freeSectorOffsetStencil, Function.comp_apply, hsame 0 hzero,
      hsame _ (hstep true), hsame _ (hstep false), hsame _ (hstepNeg true), hsame _ (hstepNeg false)]
  rw [freeSectorOffsetMean_logSymbol, ← heq] at hstencil
  refine hstencil.trans_eq ?_
  change 2 * E = (2 * (4 * A * max 1 H * Real.pi / c) ^ 3) * ((T.scale : ℝ) * d)⁻¹ ^ 3
  dsimp [E, δ, R, freeSectorFarRadius]
  field_simp [hc.ne', hd.ne', hn.ne']
  ring

private theorem freeSector_near_cell_stencil (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (H : ℝ) (hshape : rgTorusShapeNorm T ≤ H) (θ z : Circle × Circle)
    (hz : z ∈ freeSectorNearGrid T ρ θ H) {c A : ℝ} (hc : 0 < c)
    (hweight : 1 + (freeWeights ρ 1 + freeWeights ρ 2) ≤ A) :
    let R₀ := 2 * max 1 H * Real.pi
    let C := |Real.log (c * R₀)| + |Real.log (max c (3 * A) * R₀)|
    let cut := fun y => Real.log (max (c * freeSectorFarRadius T H) ‖freeSectorGridSymbol ρ y‖)
    |cut z - freeSectorOffsetStencil (cut ∘ freeSectorReciprocalCellPoint T z)| ≤ 2 * C := by
  let R₀ := 2 * max 1 H * Real.pi
  let C := |Real.log (c * R₀)| + |Real.log (max c (3 * A) * R₀)|
  let R := freeSectorFarRadius T H
  let cut := fun y => Real.log (max (c * R) ‖freeSectorGridSymbol ρ y‖)
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hR : 0 < R := freeSectorFarRadius_pos T H
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  have hsum : freeWeights ρ 1 + freeWeights ρ 2 ≤ A := by linarith
  have hnear := (freeSectorNearGrid_iff_radius.mp hz).2
  have hlog (v : ℝ × ℝ) (hv : ‖v‖ ≤ R) :
      |cut (z * freeSectorMomentumPoint v) + Real.log (T.scale : ℝ)| ≤ C := by
    let y := z * freeSectorMomentumPoint v
    have hd : freeSectorNodeDistance ρ y ≤ 3 * R := by
      dsimp [y]
      linarith [freeSectorNodeDistance_mul_le ρ z v]
    have hu : ‖freeSectorGridSymbol ρ y‖ ≤ (3 * A) * R := calc
      _ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * freeSectorNodeDistance ρ y :=
        freeSectorGridSymbol_upper_distance ρ y
      _ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * (3 * R) :=
        mul_le_mul_of_nonneg_left hd (add_pos (Transfer.freeWeights_positive ρ 1)
          (Transfer.freeWeights_positive ρ 2)).le
      _ ≤ A * (3 * R) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = _ := by ring
    have hpos : 0 < max (c * R) ‖freeSectorGridSymbol ρ y‖ :=
      (mul_pos hc hR).trans_le (le_max_left _ _)
    have hlo : c * R₀ ≤ max (c * R) ‖freeSectorGridSymbol ρ y‖ * (T.scale : ℝ) := by
      have he : c * R₀ = c * R * (T.scale : ℝ) := by
        dsimp [R, R₀, freeSectorFarRadius]; field_simp
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hn.le
    have hhi : max (c * R) ‖freeSectorGridSymbol ρ y‖ * (T.scale : ℝ) ≤ max c (3 * A) * R₀ := by
      have he : max c (3 * A) * R₀ = max c (3 * A) * R * (T.scale : ℝ) := by
        dsimp [R, R₀, freeSectorFarRadius]; field_simp
      rw [he, max_mul_of_nonneg c (3 * A) hR.le]
      exact mul_le_mul_of_nonneg_right (max_le_max le_rfl hu) hn.le
    have hlolog := Real.log_le_log (mul_pos hc hR₀) hlo
    have hhilog := Real.log_le_log (mul_pos hpos hn) hhi
    rw [Real.log_mul hpos.ne' hn.ne'] at hlolog hhilog
    have h₁ := neg_abs_le (Real.log (c * R₀))
    have h₂ := le_abs_self (Real.log (max c (3 * A) * R₀))
    dsimp [cut]
    exact abs_le.mpr ⟨by dsimp [C]; linarith [abs_nonneg (Real.log (max c (3 * A) * R₀))],
      by dsimp [C]; linarith [abs_nonneg (Real.log (c * R₀))]⟩
  have hzero : |cut z + Real.log (T.scale : ℝ)| ≤ C := by
    simpa only [freeSectorMomentumPoint_zero, mul_one] using hlog 0 (by simpa using hR.le)
  have hp (b : Bool) := hlog _ (freeSectorReciprocalShift_periodStep_le T H hshape b)
  have hm (b : Bool) : |cut (freeSectorReciprocalCellPoint T z (-freeSectorPeriodStep b)) +
      Real.log (T.scale : ℝ)| ≤ C :=
    hlog _ (by rw [freeSectorReciprocalShift_neg, norm_neg]; exact
      freeSectorReciprocalShift_periodStep_le T H hshape b)
  change |cut z - freeSectorOffsetStencil (cut ∘ freeSectorReciprocalCellPoint T z)| ≤ 2 * C
  simp only [freeSectorOffsetStencil, Function.comp_apply, freeSectorReciprocalCellPoint,
    freeSectorReciprocalShift_zero, freeSectorMomentumPoint_zero, mul_one]
  obtain ⟨h₀l, h₀u⟩ := abs_le.mp hzero
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp (hp true)
  obtain ⟨h₂l, h₂u⟩ := abs_le.mp (hp false)
  obtain ⟨h₃l, h₃u⟩ := abs_le.mp (hm true)
  obtain ⟨h₄l, h₄u⟩ := abs_le.mp (hm false)
  change -C ≤ cut (z * freeSectorMomentumPoint (freeSectorReciprocalShift T (-freeSectorPeriodStep true))) +
    Real.log (T.scale : ℝ) at h₃l
  change cut (z * freeSectorMomentumPoint (freeSectorReciprocalShift T (-freeSectorPeriodStep true))) +
    Real.log (T.scale : ℝ) ≤ C at h₃u
  change -C ≤ cut (z * freeSectorMomentumPoint (freeSectorReciprocalShift T (-freeSectorPeriodStep false))) +
    Real.log (T.scale : ℝ) at h₄l
  change cut (z * freeSectorMomentumPoint (freeSectorReciprocalShift T (-freeSectorPeriodStep false))) +
    Real.log (T.scale : ℝ) ≤ C at h₄u
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. For each compact liquid set and
shape bound, the summed far-cell error has a common upper bound, over
every torus, density and twist. The quadratic contribution cancels by
full reciprocal-period translations, with a bounded correction on the
near cells. The threshold can be zero. -/
theorem freeSectorDeletedQuadrature_far : FreeSectorDeletedFarQuadratureStatement := by
  intro K hK H
  obtain ⟨c, hc, hlower⟩ := freeSectorGridSymbol_uniform_lower K hK
  obtain ⟨A, hA, hweight⟩ := freeSector_compact_weightBound K hK
  obtain ⟨M, hM⟩ := freeSectorNearGrid_card_le H
  let R₀ := 2 * max 1 H * Real.pi
  let C := |Real.log (c * R₀)| + |Real.log (max c (3 * A) * R₀)|
  let B := 2 * (4 * A * max 1 H * Real.pi / c) ^ 3
  let D := 8 * (2 * (2 * max 1 H / Real.pi + 4) ^ 2)
  refine ⟨(M : ℝ) * (2 * C) + B * D, 0, fun T _ hshape ρ hρ θ => ?_⟩
  let G := freeSectorCharacterGrid T θ
  let U := freeSectorNearGrid T ρ θ H
  let S := G \ U
  let R := freeSectorFarRadius T H
  let cut := fun y => Real.log (max (c * R) ‖freeSectorGridSymbol ρ y‖)
  let st := fun z => freeSectorOffsetStencil (cut ∘ freeSectorReciprocalCellPoint T z)
  have hUG : U ⊆ G := Finset.filter_subset _ _
  have hcancel : ∑ z ∈ S, (cut z - st z) = -(∑ z ∈ U, (cut z - st z)) := by
    have h := Finset.sum_sdiff hUG (f := fun z => cut z - st z)
    have he : ∑ z ∈ G, (cut z - st z) = 0 := sum_stencil_cancel T θ cut
    change (∑ z ∈ S, (cut z - st z)) + (∑ z ∈ U, (cut z - st z)) = _ at h
    linarith
  have hU : -(∑ z ∈ U, (cut z - st z)) ≤ (M : ℝ) * (2 * C) := calc
    _ = ∑ z ∈ U, -(cut z - st z) := by rw [Finset.sum_neg_distrib]
    _ ≤ ∑ _z ∈ U, 2 * C := by
      apply Finset.sum_le_sum
      intro z hz
      have h : |cut z - st z| ≤ 2 * C :=
        freeSector_near_cell_stencil T ρ H hshape θ z hz hc (hweight ρ hρ)
      linarith only [(abs_le.mp h).1]
    _ = (U.card : ℝ) * (2 * C) := by simp [nsmul_eq_mul]
    _ ≤ (M : ℝ) * (2 * C) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hM T hshape ρ θ) (by dsimp [C]; positivity)
  have hS : ∑ z ∈ S, (st z - freeSectorCellLogMean T ρ z) ≤ B * D := calc
    _ ≤ ∑ z ∈ S, B * ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3 := by
      apply Finset.sum_le_sum
      intro z hz
      have h : |freeSectorCellLogMean T ρ z - st z| ≤
          B * ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3 :=
        freeSector_far_cell_stencil T ρ H hshape θ z hz hc hA (hweight ρ hρ) (hlower ρ hρ)
      linarith only [(abs_le.mp h).1]
    _ = B * ∑ z ∈ S, ((T.scale : ℝ) * freeSectorNodeDistance ρ z)⁻¹ ^ 3 :=
      (Finset.mul_sum ..).symm
    _ ≤ B * D := mul_le_mul_of_nonneg_left (freeSector_far_inv_cube_sum_le H T hshape θ ρ)
      (by dsimp [B]; positivity)
  have hsame (z : Circle × Circle) (hz : z ∈ S) : freeSectorLogSymbol ρ z = cut z := by
    obtain ⟨hzG, hzU⟩ := Finset.mem_sdiff.mp hz
    have hf : 2 * R < freeSectorNodeDistance ρ z :=
      lt_of_not_ge (fun h => hzU (freeSectorNearGrid_iff_radius.mpr ⟨hzG, h⟩))
    have hr : R ≤ freeSectorNodeDistance ρ z := by linarith [freeSectorFarRadius_pos T H]
    change _ = Real.log (max (c * R) ‖freeSectorGridSymbol ρ z‖)
    rw [max_eq_right ((mul_le_mul_of_nonneg_left hr hc.le).trans (hlower ρ hρ z))]
    rfl
  change (∑ z ∈ S, freeSectorLogSymbol ρ z) - (∑ z ∈ S, freeSectorCellLogMean T ρ z) ≤ _
  rw [Finset.sum_congr rfl hsame, ← Finset.sum_sub_distrib]
  have he : ∑ z ∈ S, (cut z - freeSectorCellLogMean T ρ z) =
      (∑ z ∈ S, (cut z - st z)) + ∑ z ∈ S, (st z - freeSectorCellLogMean T ρ z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, hcancel]
  exact add_le_add hU hS

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Compact density set and shape
bound precede the constants. All twists, including singular characters,
obey the normalized deleted-product bound. -/
theorem freeSectorDeletedGridUpperStatement : FreeSectorDeletedGridUpperStatement :=
  freeSectorDeletedGridUpperStatement_of_farQuadrature freeSectorDeletedQuadrature_far

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Uniform product upper bound
after restoring the two selected factors. Each factor supplies one
distance to its singular character. The statement includes exact zeros. -/
theorem freeSectorGridProduct_le (K : Set OpenDensitySimplex) (hK : IsCompact K) (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
      ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ ρ ∈ K, ∀ θ : Circle × Circle,
          Real.exp (-(freeSectorVolume T * freeSectorPressure ρ)) *
            ‖∏ z ∈ freeSectorCharacterGrid T θ, freeSectorGridSymbol ρ z‖ ≤
              C * dist θ (freeSectorMomentumCharacter T (freeFermiMomentum ρ)) *
                dist θ (freeSectorMomentumCharacter T (-freeFermiMomentum ρ)) :=
  freeSectorGridProduct_le_of_deleted freeSectorDeletedGridUpperStatement K hK H

end

end TiltedIsing.Impl.RG

end
