-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicDensityFromSignedRowsOn
public import TiltedIsing.Impl.RG.C3OrdinaryHistoryMark
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceReadout

/-! # The physical one-source carry in the signed density comparison -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Finset Lozenge
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The ordinary-history scalar comparison controls the difference of the
two outgoing carries when both normalization divisors have norm at least
one half. The reference field is evaluated on its certified real interval. -/
theorem packet8_densityCarry_sub_le_of_fieldMark
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (inv : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hfield : ∀ g, |g| < ρ → ∀ j, 0 < (packet7C3Field T.native g j).re)
    {g : ℝ} (hg : |g| < ρ) (hreal : ∀ j, (packet7C3Field T.native g j).im = 0)
    (j : ℕ) {ε : ℝ}
    (hPhysical : 1 / 2 ≤ ‖T.prescription.normalization j‖)
    (hReference : 1 / 2 ≤ ‖nativeDivisor T.native g (j + 1)‖)
    (hMark : let R := packet7C3ReferenceDensityHistory T.native inv ρ hρ hfield
      |T.normalization.z (j + 1) -
        ((R.field g (j + 2)).val / (R.field g (j + 1)).val - 1)| ≤ ε) :
    ‖(T.prescription.normalization j)⁻¹ - nativeCarry T.native j g‖ ≤ 4 * ε := by
  have hRatio := packet7C3ReferenceDensityHistory_field_succ_div_sub_one
    T.native inv hρ hfield hg hreal (j + 1)
  dsimp only at hMark hRatio
  rw [hRatio] at hMark
  have hn := nativeField_succ T.native g (j + 1)
  have hIm := congrArg Complex.im hn
  rw [hreal, Complex.mul_im, hreal, zero_mul, add_zero] at hIm
  have hDivIm : (nativeDivisor T.native g (j + 1)).im = 0 :=
    (mul_eq_zero.mp hIm.symm).resolve_left (hfield g hg (j + 1)).ne'
  have hStepIm : (nativeStepRatio T.native g (j + 1)).im = 0 := by
    simpa [nativeDivisor, nativeStepRatio, Complex.add_im] using hDivIm
  have hStep : ((nativeStepRatio T.native g (j + 1)).re : ℂ) =
      nativeStepRatio T.native g (j + 1) := by
    apply Complex.ext <;> simp [hStepIm]
  let a := T.prescription.normalization j
  let b := nativeDivisor T.native g (j + 1)
  have hab : ‖a - b‖ ≤ ε := by
    change ‖1 + (T.normalization.z (j + 1) : ℂ) -
      (1 + nativeStepRatio T.native g (j + 1))‖ ≤ ε
    rw [← hStep, add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hMark
  have ha : 0 < ‖a‖ := lt_of_lt_of_le (by norm_num) hPhysical
  have hb' : 0 < ‖b‖ := lt_of_lt_of_le (by norm_num) hReference
  have hProd : 1 / 4 ≤ ‖a‖ * ‖b‖ := by
    calc
      1 / 4 = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ ‖a‖ * ‖b‖ := mul_le_mul hPhysical hReference (by norm_num) ha.le
  have hε : 0 ≤ ε := (norm_nonneg _).trans hab
  change ‖a⁻¹ - b⁻¹‖ ≤ 4 * ε
  rw [inv_sub_inv (norm_pos_iff.mp ha) (norm_pos_iff.mp hb'), norm_div, norm_mul, norm_sub_rev]
  apply (div_le_iff₀ (mul_pos ha hb')).mpr
  exact hab.trans (by nlinarith [mul_le_mul_of_nonneg_left hProd hε])

/-- The physical local readout gives the signed defect as the sum of the
carry difference and the difference of the marked contraction from the
reference birth columns. The marked contraction retains all chiralities
of the physical input. -/
theorem packet8_densityDefect_eq_carry_and_marked_sub_memory_of_readout
    (T : Packet8NativeTrajectoryAt hb hx w d) (g : ℝ) (r : Fin 3) (ω : Fin 2) (j : ℕ)
    (h : CoefficientRgPhysicalSourceReadoutInputs T.native T.shells T.prescription
      T.compensated T.sourceField (F := {(0, r)}) (fun _ => 1)) :
    let K := sourceRGRawOneSource
      (sourceRGSourceFieldDifference T.native T.shells T.prescription
        T.compensated T.sourceField j) (F := {(0, r)}) (fun _ => 1)
    let marked := sourceRGRawMarkedContraction (sourceRGPairing T.native T.shells j)
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).value K
    packet8DensityDefect T g r ω j =
      ((T.prescription.normalization j)⁻¹ - nativeCarry T.native j g) * T.density j r ω +
        ((T.prescription.normalization j)⁻¹ * sourceRGRawBilinearReadout marked ω ω -
          ∑ t ∈ range (j + 1), packet8ReferenceMemory T.native g ω j t * T.density t r ω) := by
  intro K marked
  have hstep : T.density (j + 1) r ω = (T.prescription.normalization j)⁻¹ *
      (T.density j r ω + sourceRGRawBilinearReadout marked ω ω) :=
    coefficientRgPhysicalSourceReadout_succ_of_inputs T.native T.shells T.prescription
      T.compensated T.sourceField (fun _ => 1) h j ω ω
  unfold packet8DensityDefect
  rw [hstep]
  ring

end TiltedIsing.Impl.RG.Weak51
