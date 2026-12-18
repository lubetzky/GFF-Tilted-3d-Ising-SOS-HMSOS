-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
import Mathlib.Tactic

/-! # Field-volume factors for the selected last modes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The inverse-period part of the shape bound controls the inverse volume
in the last-mode Fourier coefficients (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessLastMode_inverseVolume_le (T : RGTorusShape) (H : ℝ)
    (hH : rgTorusShapeNorm T ≤ H) :
    (T.scale : ℝ)^2 / rgTorusVolume T ≤ H^2 / 2 := by
  let B := T.basis
  let N : ℝ := T.scale
  let d : ℝ := ((B.a * B.d - B.b * B.c : ℤ) : ℝ)
  have hd : |d| = (rgTorusVolume T : ℝ) := by
    change |((B.a * B.d - B.b * B.c : ℤ) : ℝ)| =
      ((B.a * B.d - B.b * B.c).natAbs : ℝ)
    let z := B.a * B.d - B.b * B.c
    change |(z : ℝ)| = (z.natAbs : ℝ)
    rcases Int.natAbs_eq z with h | h
    · rw [abs_of_nonneg (by exact_mod_cast (show 0 ≤ z by omega))]
      simpa only [Int.cast_natCast] using congrArg (fun t : ℤ => (t : ℝ)) h
    · rw [abs_of_nonpos (by exact_mod_cast (show z ≤ 0 by omega))]
      have he : (z : ℝ) = -(z.natAbs : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun t : ℤ => (t : ℝ)) h
      rw [he, neg_neg]
  have hv : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos B
  have hd₀ : d ≠ 0 := abs_pos.mp (by rw [hd]; exact hv)
  obtain ⟨h11,_,h21,_⟩ := rgPeriodBasis_det_mul_inv B
  have hdet : d * (B.i₁₁*B.i₂₂ - B.i₁₂*B.i₂₁) = 1 := by
    calc
      _ = (d*B.i₁₁)*B.i₂₂ - B.i₁₂*(d*B.i₂₁) := by ring
      _ = _ := by
        rw [h11,h21]
        linarith [B.left₂₂]
  have hinv : B.i₁₁*B.i₂₂ - B.i₁₂*B.i₂₁ = d⁻¹ := by
    apply mul_left_cancel₀ hd₀
    rw [hdet,mul_inv_cancel₀ hd₀]
  let a := N*B.i₁₁
  let b := N*B.i₁₂
  let c := N*B.i₂₁
  let e := N*B.i₂₂
  have hnorm : Real.sqrt (a^2+b^2+c^2+e^2) ≤ H :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hH
  have hnormSq : a^2+b^2+c^2+e^2 ≤ H^2 := by
    nlinarith [Real.sq_sqrt (show 0 ≤ a^2+b^2+c^2+e^2 by positivity),
      Real.sqrt_nonneg (a^2+b^2+c^2+e^2)]
  have hdetScaled : |a*e-b*c| = N^2 / rgTorusVolume T := by
    have heq : a*e-b*c = N^2 * (B.i₁₁*B.i₂₂ - B.i₁₂*B.i₂₁) := by
      dsimp [a,b,c,e]
      ring
    rw [heq,hinv,abs_mul,abs_inv,hd,abs_of_nonneg (sq_nonneg _),div_eq_mul_inv]
  change N^2 / rgTorusVolume T ≤ H^2/2
  rw [← hdetScaled]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg (a+e),sq_nonneg (a-e),sq_nonneg (b+c),sq_nonneg (b-c)]

/-- Statement for the Fourier-volume part of the proof of Lemma 5.47 [`lem:one-insertion-rg`].
After each normalized Fourier generator is rescaled by `√N`, a black
and white pair has coefficient modulus `N/V`. A word with `m` pairs
therefore contributes `(N/V)^m`, at most `(H²/2)^m N⁻ᵐ` on the
bounded-shape family. The characters only enter through unit phases.
In particular, the quadratic and quartic degrees give `N⁻¹` and `N⁻²`. -/
theorem witnessLastMode_balancedFourierVolume_bound
    (T : RGTorusShape) (H : ℝ) (hH : rgTorusShapeNorm T ≤ H)
    (m : ℕ) (phase : Fin (2*m) → ℂ) (hphase : ∀ j, ‖phase j‖ = 1) :
    ‖∏ j, (Real.sqrt ((T.scale : ℝ) / rgTorusVolume T) : ℂ) * phase j‖ ≤
      (H^2/2)^m * ((T.scale : ℝ)^m)⁻¹ := by
  let N : ℝ := T.scale
  let V : ℝ := rgTorusVolume T
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hV : 0 < V := by dsimp [V, rgTorusVolume]; exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hNV : N / V ≤ H^2/2 / N := by
    apply (le_div_iff₀ hN).mpr
    calc
      N / V * N = N^2 / V := by ring
      _ ≤ H^2/2 := witnessLastMode_inverseVolume_le T H hH
  simp only [norm_prod,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),hphase,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  change (Real.sqrt (N/V))^(2*m) ≤ _
  rw [pow_mul,Real.sq_sqrt (div_nonneg hN.le hV.le),← div_eq_mul_inv,← div_pow]
  exact pow_le_pow_left₀ (div_nonneg hN.le hV.le) hNV _

/-- At the stopping scale, the Fourier-volume factor turns the summed
kernel estimate in degree `2*m` into the source's `N⁻ᵏ`
remainder (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The premise `κ ≤ m` covers both
retained degrees for the source's `κ = 1/2`. -/
theorem witnessLastMode_stoppingScale_power
    (s N A κ : ℝ) (hN : 0 < N) (hA : 0 < A)
    (m : ℕ) (hκ : κ ≤ m) (hs : A/N ≤ s) :
    (N^m)⁻¹ * s ^ (κ-m) ≤ A ^ (κ-m) * N ^ (-κ) := by
  have hscale := Real.rpow_le_rpow_of_nonpos (div_pos hA hN) hs
    (sub_nonpos.mpr hκ)
  have hcombine : N^m * N^(κ-(m:ℝ)) = N^κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN]
    congr 1
    ring
  calc
    _ ≤ (N^m)⁻¹ * (A/N) ^ (κ-m) :=
      mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = A ^ (κ-m) / (N^m * N^(κ-(m:ℝ))) := by
      rw [Real.div_rpow hA.le hN.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by rw [hcombine, Real.rpow_neg hN.le, div_eq_mul_inv]

end TiltedIsing.Impl.Transfer
