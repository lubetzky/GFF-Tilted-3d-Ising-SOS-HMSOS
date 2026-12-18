-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjection
import Mathlib.Tactic

/-! # The folded quadratic localization of a Taylor symbol -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The slope of the folded symbol on either cell axis includes the
derivative of the white-site phase multiplied by the constant jet. -/
theorem foldedTaylorQuadratic_hasDerivAt
    (F : (ℝ × ℝ) → ℂ) (L : (ℝ × ℝ) →L[ℝ] ℂ) (hF : HasFDerivAt F L 0) (i : Fin 2) :
    HasDerivAt (fun t : ℝ =>
      Complex.exp (((chartCellMomentum (t • jetMomentumBasis i)).1 : ℝ) * Complex.I) *
        F (t • jetMomentumBasis i)) (L (jetMomentumBasis i) + Complex.I * F 0 / 2) 0 := by
  have hp (t : ℝ) : (chartCellMomentum (t • jetMomentumBasis i)).1 = t / 2 := by
    fin_cases i <;> simp [chartCellMomentum, jetMomentumBasis, Prod.smul_def]
  simp only [hp]
  have hE := (((hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hvec : HasDerivAt (fun t : ℝ => t • jetMomentumBasis i) (jetMomentumBasis i) 0 := by
    simpa only [id, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (jetMomentumBasis i)
  have hF' : HasFDerivAt F L ((0 : ℝ) • jetMomentumBasis i) := by simpa only [zero_smul] using hF
  have h := hE.mul (HasFDerivAt.comp_hasDerivAt (0 : ℝ) hF' hvec)
  convert h using 1
  · ext t
    change Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) * F (t • jetMomentumBasis i) =
      Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) * F (t • jetMomentumBasis i)
    rfl
  · simp only [id, Function.comp_apply, zero_div, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul, zero_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

/-- The actual folded Taylor polynomial in the receiver projection is
the physical affine Taylor polynomial multiplied by the white-site
phase. In particular the term involving the constant jet compensates
for differentiating the phase (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem preparedParentFoldedTaylorQuadraticLocal_eq_phased_affine
    (F : (ℝ × ℝ) → ℂ) (L : (ℝ × ℝ) →L[ℝ] ℂ) (hF : HasFDerivAt F L 0)
    (q : ℝ × ℝ) :
    let U (p : ℝ × ℝ) := Complex.exp (((chartCellMomentum p).1 : ℝ) * Complex.I) * F p
    let v (i : Fin 2) := deriv (fun t : ℝ => U (t • jetMomentumBasis i)) 0
    preparedParentFoldedTaylorQuadraticLocal (F 0) (v 0) (v 1) q =
      Complex.exp (((chartCellMomentum q).1 : ℝ) * Complex.I) * (F 0 + L q) := by
  intro U v
  have hv (i : Fin 2) : v i = L (jetMomentumBasis i) + Complex.I * F 0 / 2 :=
    (foldedTaylorQuadratic_hasDerivAt F L hF i).deriv
  have hq : q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1 = q := by
    apply Prod.ext <;> simp [jetMomentumBasis, Prod.smul_def]
  have hL : L q = (q.1 : ℂ) * L (jetMomentumBasis 0) + (q.2 : ℂ) * L (jetMomentumBasis 1) := by
    calc
      _ = L (q.1 • jetMomentumBasis 0 + q.2 • jetMomentumBasis 1) := congrArg L hq.symm
      _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hv, hv, hL]
  unfold preparedParentFoldedTaylorQuadraticLocal
  push_cast
  congr 1
  simp only [chartCellMomentum, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
