-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryKernel
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryKernel
import Mathlib.Tactic

/-! # Receiving the printed quadratic subtraction in cell coordinates -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

/-- The two-leg Taylor polynomial of GMT17 (6.10), folded into the
checkerboard chart. The constant and the two slopes are the jets in cell
coordinates of the raw symbol, including its white-site phase. -/
@[expose] noncomputable def preparedParentPrintedQuadraticLocal
    (c v₀ v₁ : ℂ) (q : Momentum) : ℂ :=
  let p := chartCellMomentum q
  Complex.exp ((p.1 : ℂ) * Complex.I) *
    (c + (v₀ + v₁ - Complex.I * c) * (Real.sin p.1 : ℂ) +
      (v₀ - v₁) * (Real.sin p.2 : ℂ))

/-- The printed localizer has the same constant on the receiver as
the raw kernel from which the cell jets were read. -/
theorem preparedParentPrintedQuadraticLocal_zero (c v₀ v₁ : ℂ) :
    preparedParentPrintedQuadraticLocal c v₀ v₁ 0 = c := by
  simp [preparedParentPrintedQuadraticLocal, chartCellMomentum]

/-- The physical sine subtraction and the cell sine subtraction have
the same first jets in both directions, including for a nonzero constant. -/
theorem preparedParentPrintedQuadraticLocal_hasDerivAt
    (c v₀ v₁ : ℂ) (a : Fin 2) :
    HasDerivAt (fun t : ℝ => preparedParentPrintedQuadraticLocal c v₀ v₁
      (t • jetMomentumBasis a)) (if a = 0 then v₀ else v₁) 0 := by
  have half := (hasDerivAt_id (0 : ℝ)).div_const 2
  have e := (half.ofReal_comp.mul_const Complex.I).cexp
  have h (a' : ℝ) :
      HasDerivAt (fun t : ℝ => (Real.sin (a' * t / 2) : ℂ)) (a' / 2 : ℝ) 0 := by
    simpa using ((Real.hasDerivAt_sin (a' * 0 / 2)).comp 0
      (((hasDerivAt_id (0 : ℝ)).const_mul a').div_const 2)).ofReal_comp
  have h' (a' : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp ((t / 2 : ℝ) * Complex.I) *
        (c + (v₀ + v₁ - Complex.I * c) * (Real.sin (1 * t / 2) : ℂ) +
          (v₀ - v₁) * (Real.sin (a' * t / 2) : ℂ)))
        (Complex.I / 2 * c + (v₀ + v₁ - Complex.I * c) / 2 + (v₀ - v₁) * a' / 2) 0 := by
    convert e.mul (((h 1).const_mul (v₀ + v₁ - Complex.I * c)).const_add c |>.add
      ((h a').const_mul (v₀ - v₁))) using 1
    · rfl
    · dsimp only [id_eq, Pi.add_apply]
      push_cast
      norm_num
      ring
  fin_cases a
  · convert h' 1 using 1
    · funext t
      simp [preparedParentPrintedQuadraticLocal, chartCellMomentum, jetMomentumBasis, Prod.smul_def]
    · norm_num
      ring
  · convert h' (-1) using 1
    · funext t
      simp [preparedParentPrintedQuadraticLocal, chartCellMomentum, jetMomentumBasis, Prod.smul_def, neg_div]
    · norm_num
      ring

/-- For one oriented displacement, the two physical gradients use
the same difference of sites as the raw symbol. These are its cell
jets after restoring the white-site offset. -/
theorem preparedParentPrintedQuadraticLocal_of_displacement
    (c : ℂ) (x : Position) (q : Momentum) :
    preparedParentPrintedQuadraticLocal c
        (Complex.I * c * (1 - (x.1 : ℂ) - (x.2 : ℂ)) / 2)
        (Complex.I * c * (1 - (x.1 : ℂ) + (x.2 : ℂ)) / 2) q =
      let p := chartCellMomentum q
      c * Complex.exp ((p.1 : ℂ) * Complex.I) *
        (1 - Complex.I * ((x.1 : ℂ) * (Real.sin p.1 : ℂ) + (x.2 : ℂ) * (Real.sin p.2 : ℂ))) := by
  unfold preparedParentPrintedQuadraticLocal
  ring

/-- The correction uses the jets of that same raw displacement. The
white offset stays in the symbol before its first derivative is taken. -/
theorem preparedParentRawQuadraticDisplacement_hasDerivAt
    (c : ℂ) (x : Position) (a : Fin 2) :
    HasDerivAt (fun t : ℝ =>
      c * Complex.exp (Complex.I * (momentumPairing (t • jetMomentumBasis a)
        ((1 - (x.1 : ℝ) - (x.2 : ℝ)) / 2, (1 - (x.1 : ℝ) + (x.2 : ℝ)) / 2) : ℂ)))
      (Complex.I * c * (jetMomentumCoordinate
        ((1 - (x.1 : ℝ) - (x.2 : ℝ)) / 2, (1 - (x.1 : ℝ) + (x.2 : ℝ)) / 2) a : ℂ)) 0 := by
  let r : ℝ := jetMomentumCoordinate
    ((1 - (x.1 : ℝ) - (x.2 : ℝ)) / 2, (1 - (x.1 : ℝ) + (x.2 : ℝ)) / 2) a
  have h (t : ℝ) : momentumPairing (t • jetMomentumBasis a)
      ((1 - (x.1 : ℝ) - (x.2 : ℝ)) / 2, (1 - (x.1 : ℝ) + (x.2 : ℝ)) / 2) = r * t := by
    fin_cases a <;> simp [r, momentumPairing, jetMomentumBasis, jetMomentumCoordinate, Prod.smul_def] <;> ring
  simp_rw [h]
  have hh := ((((hasDerivAt_id (0 : ℝ)).const_mul r).ofReal_comp.const_mul Complex.I).cexp).const_mul c
  convert hh using 1
  · rfl
  · change Complex.I * c * (r : ℂ) =
      c * (Complex.exp (Complex.I * ((r * (0 : ℝ) : ℝ) : ℂ)) * (Complex.I * (↑(r * 1) : ℂ)))
    simp
    ring

end TiltedIsing.Impl.Reference.GMT17Printed
