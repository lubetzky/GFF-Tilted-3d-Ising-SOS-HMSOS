-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOneContourTable
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import all TiltedIsing.Impl.Reference.GMT17NativePlaneLine
import TiltedIsing.Impl.Reference.GMT17NativeCovarianceSymmetry
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-! # The signed one-plaquette kinetic table on the second shell -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open GMT17NativeShell TiltedIsing.Impl.RG MeasureTheory

/-- The original-field line with all four Fermi phases restored at
the first inner shell, with the incoming divisor of (6.45), p. 53. -/
noncomputable def planeSecondPhysicalLine (z : ℂ) (x : Position) : ℂ :=
  ∑ γ : Fin 4, fermiPrefactor γ ^ 2 * fermiPhase γ x *
    planeCovariance 1 z (x, γ) (0, γ)

/-- The scalar numerator of the normalized first inner line. -/
noncomputable def secondDressedProfile (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  (shellLift 1 p : ℂ) * (1 + z) / (1 + z * (cutoffLift 1 p : ℂ))

private theorem planeSecondPhysicalLine_eq_chiral_pair (z : ℂ) (x : Position) :
    let Gplus := planeCovariance 1 z (x, 0) (0, 0)
    let Gminus := planeCovariance 1 z (x, 1) (0, 1)
    planeSecondPhysicalLine z x =
      if x.1 % 2 = 1 ∧ x.2 % 2 = 0 then 2 * (Gplus + Gminus)
      else if x.1 % 2 = 0 ∧ x.2 % 2 = 1 then 2 * (Gplus - Gminus)
      else 0 := by
  intro Gplus Gminus
  have h₂ : planeCovariance 1 z (x, 2) (0, 2) = Gplus := by
    simp only [Gplus, planeCovariance, ite_true, covarianceLift]
    rfl
  have h₃ : planeCovariance 1 z (x, 3) (0, 3) = Gminus := by
    simp only [Gminus, planeCovariance, ite_true, covarianceLift]
    rfl
  unfold planeSecondPhysicalLine
  rw [Fin.sum_univ_four, h₂, h₃, top_fermiPhase_zero]
  change (1 : ℂ) ^ 2 * 1 * Gplus + (-Complex.I) ^ 2 * fermiPhase 1 x * Gminus +
      Complex.I ^ 2 * fermiPhase 2 x * Gplus + (1 : ℂ) ^ 2 * fermiPhase 3 x * Gminus = _
  rw [neg_sq, Complex.I_sq, top_fermiPhase_one, top_fermiPhase_two, top_fermiPhase_three]
  have h₁ : x.1 % 2 = 0 ∨ x.1 % 2 = 1 := by omega
  have h₂ : x.2 % 2 = 0 ∨ x.2 % 2 = 1 := by omega
  obtain h₁ | h₁ := h₁ <;> obtain h₂ | h₂ := h₂ <;>
    rw [Int.add_emod, h₁, h₂] <;> norm_num <;> ring

private theorem secondDressedProfile_neg (z : ℂ) (p : ℝ × ℝ) :
    secondDressedProfile z (-p) = secondDressedProfile z p := by
  simp [secondDressedProfile, shellLift, cutoffLift, GMT17NativeShell.cutoff,
    momentumNorm]

private theorem secondDressedProfile_swap (z : ℂ) (p : ℝ × ℝ) :
    secondDressedProfile z p.swap = secondDressedProfile z p := by
  simp [secondDressedProfile, shellLift, cutoffLift, GMT17NativeShell.cutoff,
    momentumNorm, add_comm]

private theorem secondDressedProfile_zero_of_sine_zero (z : ℂ) (p : ℝ × ℝ)
    (hx : Real.sin p.1 = 0) (hy : Real.sin p.2 = 0) :
    secondDressedProfile z p = 0 := by
  rw [Real.sin_eq_zero_iff] at hx hy
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have h : shellLift 1 p = 0 := by
    by_cases hk₀ : k = 0
    · by_cases hl₀ : l = 0
      · have hp : p = 0 := Prod.ext (by simp [← hk, hk₀]) (by simp [← hl, hl₀])
        have hχ (j : ℕ) : cutoffLift j (0 : ℝ × ℝ) = 1 :=
          cutoffLift_one_of_norm_le j (by simp [momentumNorm]; positivity)
        rw [hp, shellLift, hχ, hχ, sub_self]
      · have hab : (1 : ℝ) ≤ |(l : ℝ)| := by
          have hL : (1 : ℤ) ≤ |l| := Int.one_le_abs hl₀
          exact_mod_cast hL
        have hp : 2 * Real.pi / 3 ≤ |p.2| := by
          rw [← hl, abs_mul, abs_of_pos Real.pi_pos]
          calc
            2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
            _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hab Real.pi_pos.le
        rw [shellLift, cutoffLift_zero_of_axis _ (Or.inr hp),
          cutoffLift_zero_of_axis _ (Or.inr hp), sub_self]
    · have hab : (1 : ℝ) ≤ |(k : ℝ)| := by
        have hK : (1 : ℤ) ≤ |k| := Int.one_le_abs hk₀
        exact_mod_cast hK
      have hp : 2 * Real.pi / 3 ≤ |p.1| := by
        rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
        calc
          2 * Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
          _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hab Real.pi_pos.le
      rw [shellLift, cutoffLift_zero_of_axis _ (Or.inl hp),
        cutoffLift_zero_of_axis _ (Or.inl hp), sub_self]
  simp [secondDressedProfile, h]

private noncomputable def secondHorizontalIntegrand (z : ℂ) (p : ℝ × ℝ) : ℂ :=
  positionCharacter (-p) e₁ * (covarianceLift 1 z 0 p + covarianceLift 1 z 1 p)

private theorem secondHorizontalIntegrand_eq (z : ℂ) (p : ℝ × ℝ) :
    secondHorizontalIntegrand z p =
      ((Real.cos p.1 : ℂ) - (Real.sin p.1 : ℂ) * Complex.I) *
        (secondDressedProfile z p * Complex.I * (Real.sin p.1 : ℂ) /
          ((Real.sin p.1 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2)) := by
  let x : ℂ := (Real.sin p.1 : ℂ)
  let y : ℂ := (Real.sin p.2 : ℂ)
  let f := secondDressedProfile z p
  have hphase : positionCharacter (-p) e₁ = (Real.cos p.1 : ℂ) - x * Complex.I := by
    have he : positionCharacter (-p) e₁ = Complex.exp ((↑(-p.1) : ℂ) * Complex.I) := by
      simp only [positionCharacter, e₁, Prod.fst_neg, Prod.snd_neg, Int.cast_one, Int.cast_zero,
        mul_one, mul_zero, add_zero]
    rw [he, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
      neg_mul, sub_eq_add_neg]
  have hd₀ : dirac true (sineMomentum p) = -Complex.I * x + y := by
    apply Complex.ext <;> simp [-Complex.ofReal_sin, dirac, sineMomentum, x, y, Complex.mul_re,
      Complex.mul_im]
  have hd₁ : dirac false (sineMomentum p) = -Complex.I * x - y := by
    apply Complex.ext <;> simp [-Complex.ofReal_sin, dirac, sineMomentum, x, y, Complex.mul_re,
      Complex.mul_im]
  have hmul : (-Complex.I * x + y) * (-Complex.I * x - y) = -(x ^ 2 + y ^ 2) := by
    calc
      _ = Complex.I ^ 2 * x ^ 2 - y ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [secondHorizontalIntegrand, hphase]
  congr 1
  change f / (2 * dirac true (sineMomentum p)) +
    f / (2 * dirac false (sineMomentum p)) = f * Complex.I * x / (x ^ 2 + y ^ 2)
  rw [hd₀, hd₁]
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hr : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 = 0 := by
      simpa only [x, y, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re,
        Complex.zero_re] using congrArg Complex.re hxy
    have hx : Real.sin p.1 = 0 := by nlinarith [sq_nonneg (Real.sin p.2)]
    have hy : Real.sin p.2 = 0 := by nlinarith [sq_nonneg (Real.sin p.1)]
    simp only [x, y, hx, hy, Complex.ofReal_zero, mul_zero, add_zero,
      sub_zero, div_zero, zero_pow (by decide : 2 ≠ 0)]
  · have hn : (-Complex.I * x + y) * (-Complex.I * x - y) ≠ 0 :=
      hmul ▸ neg_ne_zero.mpr hxy
    rw [div_add_div f f (mul_ne_zero (by norm_num) (left_ne_zero_of_mul hn))
      (mul_ne_zero (by norm_num) (right_ne_zero_of_mul hn))]
    rw [show 2 * (-Complex.I * x + y) * (2 * (-Complex.I * x - y)) =
      4 * ((-Complex.I * x + y) * (-Complex.I * x - y)) by ring, hmul]
    field_simp [hxy]
    ring

private theorem secondHorizontal_reflection_sum (z : ℂ) (p : ℝ × ℝ) :
    secondHorizontalIntegrand z p + secondHorizontalIntegrand z (-p) +
      (secondHorizontalIntegrand z p.swap + secondHorizontalIntegrand z (-p.swap)) =
      2 * secondDressedProfile z p := by
  simp only [secondHorizontalIntegrand_eq, Prod.fst_neg, Prod.snd_neg, Prod.fst_swap,
    Prod.snd_swap, Real.sin_neg, Real.cos_neg, secondDressedProfile_neg,
    secondDressedProfile_swap, Complex.ofReal_neg, neg_sq]
  let x : ℂ := (Real.sin p.1 : ℂ)
  let y : ℂ := (Real.sin p.2 : ℂ)
  let f := secondDressedProfile z p
  have hcomm : y ^ 2 + x ^ 2 = x ^ 2 + y ^ 2 := add_comm ..
  change ((Real.cos p.1 : ℂ) - x * Complex.I) * (f * Complex.I * x / (x ^ 2 + y ^ 2)) +
    ((Real.cos p.1 : ℂ) - (-x) * Complex.I) * (f * Complex.I * (-x) / (x ^ 2 + y ^ 2)) +
    (((Real.cos p.2 : ℂ) - y * Complex.I) * (f * Complex.I * y / (y ^ 2 + x ^ 2)) +
    ((Real.cos p.2 : ℂ) - (-y) * Complex.I) * (f * Complex.I * (-y) / (y ^ 2 + x ^ 2))) = 2 * f
  simp only [hcomm]
  by_cases hxy : x ^ 2 + y ^ 2 = 0
  · have hr : Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 = 0 := by
      simpa only [x, y, ← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re,
        Complex.zero_re] using congrArg Complex.re hxy
    have hx : Real.sin p.1 = 0 := by nlinarith [sq_nonneg (Real.sin p.2)]
    have hy : Real.sin p.2 = 0 := by nlinarith [sq_nonneg (Real.sin p.1)]
    simp [f, secondDressedProfile_zero_of_sine_zero z p hx hy]
  · field_simp [hxy]
    linear_combination (f * (-2) * (x ^ 2 + y ^ 2)) * Complex.I_sq

/-- The first inner horizontal original-field line equals the integral
of its dressed profile. This uses the half in (6.43), p. 53, and both
chiralities and both inversion and coordinate exchange. -/
theorem planeSecondPhysicalLine_e₁ {z : ℂ} (hz : ‖z‖ < 1) :
    planeSecondPhysicalLine z e₁ =
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ p : ℝ × ℝ, secondDressedProfile z p := by
  let F := secondHorizontalIntegrand z
  have h₀ := planeCovariance_integrand_integrable 1 hz 0 e₁
  have h₁ := planeCovariance_integrand_integrable 1 hz 1 e₁
  have hF : Integrable F := by
    have hsplit : F = fun p => positionCharacter (-p) e₁ * covarianceLift 1 z 0 p +
        positionCharacter (-p) e₁ * covarianceLift 1 z 1 p := by
      funext p
      exact mul_add ..
    rw [hsplit]
    exact h₀.add h₁
  have hsum :
      (∫ p : ℝ × ℝ, (2 : ℂ) * secondDressedProfile z p) =
        (∫ p, F p) + (∫ p, F (-p)) +
          ((∫ p : ℝ × ℝ, F p.swap) + (∫ p : ℝ × ℝ, F (-p.swap))) := by
    simp_rw [← secondHorizontal_reflection_sum]
    exact ((integral_add (hF.add hF.comp_neg) (hF.swap.add hF.comp_neg.swap)).trans
      (congrArg₂ (· + ·) (integral_add hF hF.comp_neg)
        (integral_add hF.swap hF.comp_neg.swap)))
  have hswap (g : ℝ × ℝ → ℂ) : (∫ p : ℝ × ℝ, g p.swap) = ∫ p, g p :=
    integral_prod_swap (μ := (volume : Measure ℝ)) (ν := volume) g
  rw [integral_const_mul, integral_neg_eq_self, hswap F,
    hswap (fun p => F (-p)), integral_neg_eq_self] at hsum
  have hmass : 2 * (∫ p, F p) = ∫ p : ℝ × ℝ, secondDressedProfile z p := by
    linear_combination (-1 / 2 : ℂ) * hsum
  rw [planeSecondPhysicalLine_eq_chiral_pair]
  have hp : e₁.1 % 2 = 1 ∧ e₁.2 % 2 = 0 := by decide
  rw [ite_eq_left hp]
  simp only [planeCovariance, ite_true, sub_zero]
  rw [← mul_add, ← integral_add h₀ h₁]
  simp_rw [← mul_add]
  change 2 * (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * ∫ p, F p) = _
  rw [mul_left_comm, hmass]

/-- Reversing the fast displacement reverses the restored signed line. -/
theorem planeSecondPhysicalLine_neg {z : ℂ} (hz : ‖z‖ < 1) (x : Position) :
    planeSecondPhysicalLine z (-x) = -planeSecondPhysicalLine z x := by
  have h (γ : Fin 4) : planeCovariance 1 z (-x, γ) (0, γ) =
      -planeCovariance 1 z (x, γ) (0, γ) := by
    have he : planeCovariance 1 z (-x, γ) (0, γ) = planeCovariance 1 z (0, γ) (x, γ) := by
      simp only [planeCovariance, ite_true, sub_zero, zero_sub]
    rw [he, planeCovariance_skew_of_norm_lt_one 1 hz]
  rw [planeSecondPhysicalLine_eq_chiral_pair, planeSecondPhysicalLine_eq_chiral_pair]
  dsimp only [Prod.fst_neg, Prod.snd_neg]
  have h₁ : (-x.1) % 2 = x.1 % 2 := by omega
  have h₂ : (-x.2) % 2 = x.2 % 2 := by omega
  simp only [h₁, h₂, h]
  split_ifs <;> ring

/-- The signed one-plaquette kinetic displacement table on the second
shell, before the field rescaling of the inherited four-leg word. -/
theorem secondKineticSignTable_integral {z : ℂ} (hz : ‖z‖ < 1) :
    (-1 / 16 : ℂ) * (topKineticSignTable.map (fun dc =>
      (dc.2 : ℂ) * planeSecondPhysicalLine z dc.1)).sum =
      (-1 / 8 : ℂ) * (((2 * (Real.pi : ℂ)) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, secondDressedProfile z p) := by
  have hneg : planeSecondPhysicalLine z (-1, 0) = -planeSecondPhysicalLine z e₁ :=
    planeSecondPhysicalLine_neg hz e₁
  rw [topKineticSignTable_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_neg, Int.cast_one,
    hneg, planeSecondPhysicalLine_e₁ hz]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
