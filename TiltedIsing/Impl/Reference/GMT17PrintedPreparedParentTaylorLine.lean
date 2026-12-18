-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentTaylorProfile
public import TiltedIsing.Impl.Reference.GMT17NativeShellLine
import Mathlib.Tactic

/-! # The physical Taylor line on the common inner momentum -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 GMT17NativeShell

private theorem preparedParentTaylorLinear_eq_dirac (D : AdaptedInfraredCutoffData)
    (ω : Fin 2) (p : ℝ × ℝ) (c : ℝ) :
    linearDispersion (physicalNativeShellChart D).shell ω (D.A.symm (c • p)) =
      ((if ω = 0 then Complex.I else -Complex.I) * (c : ℂ)) * dirac (ω == 0) p := by
  let q := D.A.symm (c • p)
  have h₀ : linearDispersion D.shell 0 q = ((c * p.1 : ℝ) : ℂ) + Complex.I * (c * p.2 : ℝ) := by
    rw [D.linear_plus_coordinates, show D.A q = c • p from D.A.apply_symm_apply _]
    rfl
  change linearDispersion D.shell ω q = _
  fin_cases ω
  · change linearDispersion D.shell 0 q = (Complex.I * (c : ℂ)) * dirac true p
    rw [h₀]
    apply Complex.ext <;> simp [dirac, Complex.mul_re, Complex.mul_im]
  · change linearDispersion D.shell 1 q = (-Complex.I * (c : ℂ)) * dirac false p
    rw [D.linear_minus_reflection, h₀]
    apply Complex.ext <;> simp [dirac, Complex.mul_re, Complex.mul_im]

/-- After the physical linear change, its scalar dilation, and the
chirality phase, the actual Taylor multiplier is the `taylorLine`
of the signed common-shell comparison at every positive shell. -/
theorem preparedParentTaylorNativeLine_eq (D : AdaptedInfraredCutoffData)
    (j : ℕ) (Z z : ℝ) (hZ : Z ≠ 0) (ω : Fin 2) (p : ℝ × ℝ) :
    let A := physicalNativeShellChart D
    let c := 3 * D.shell.dStar.val / Real.pi
    let q := A.A.symm (c • p)
    let a := (if ω = 0 then Complex.I else -Complex.I) * (c : ℂ)
    a * criticalAbsorbedShell (criticalHalfCutoff A) j Z z true ω q =
      taylorLine (j + 1) z (ω == 0) p := by
  intro A c q a
  have hA : 0 < c := div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos
  have ha : a ≠ 0 := by
    have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
    exact mul_ne_zero (by split_ifs <;> simp [Complex.I_ne_zero]) hc
  have hlin : linearDispersion A.shell ω q = a * dirac (ω == 0) p :=
    preparedParentTaylorLinear_eq_dirac D ω p c
  have hcancel (u v d : ℂ) : a * (u / (v * (a * d))) = u / (v * d) := by
    rw [← mul_div_assoc, mul_left_comm v a, mul_div_mul_left _ _ ha]
  rw [preparedParentTaylorNativeAbsorbedShell_eq D j Z z hZ, hlin, hcancel, taylorLine, dressed,
    div_div, mul_comm (1 + (z : ℂ))]

/-- Hence on the common profile the physical Taylor-to-native change
is the same signed defect consumed by the inner-shell line bounds. -/
theorem preparedParentTaylorNativeLine_sub_eq (D : AdaptedInfraredCutoffData)
    (j : ℕ) (Z z : ℝ) (hZ : Z ≠ 0) (ω : Fin 2) (p : ℝ × ℝ) :
    let A := physicalNativeShellChart D
    let c := 3 * D.shell.dStar.val / Real.pi
    let q := A.A.symm (c • p)
    let a := (if ω = 0 then Complex.I else -Complex.I) * (c : ℂ)
    a * criticalAbsorbedShell (criticalHalfCutoff A) j Z z true ω q -
      phiLine (j + 1) z (ω == 0) p =
      taylorMinusSine (j + 1) z (ω == 0) p := by
  intro A c q a
  rw [preparedParentTaylorNativeLine_eq D j Z z hZ, taylorLine, phiLine, taylorMinusSine,
    mul_sub, div_eq_mul_inv, div_eq_mul_inv]

end TiltedIsing.Impl.Reference.GMT17Printed
