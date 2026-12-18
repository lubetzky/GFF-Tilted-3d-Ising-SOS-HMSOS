-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralPeriodicParseval
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Coordinate derivatives of the periodic source in the shape chart -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A finite Fourier polynomial with a multiplier on its coefficients.
The physical momentum and Fourier normalization stay those of `B`. -/
noncomputable def referenceLatticeChiralWeightedSource
    (B : Matrix (Fin 2) (Fin 2) ℝ) (A : (ℤ × ℤ) →₀ ℂ)
    (w : (ℤ × ℤ) → ℂ) (x : ℝ × ℝ) : ℂ :=
  ∑ p ∈ A.support, (w p * A p) * referenceLatticeDifferencePhase B (-x) p

/-- The two coordinate derivative multipliers of the source pulled back by
the shape matrix. -/
noncomputable def referenceLatticeChiralChartMultipliers
    (S B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) : ℂ × ℂ :=
  let q := referenceLatticeMatrixApply S.transpose (referenceLatticePeriodicMomentum B p)
  (Complex.I * (q.1 : ℂ), Complex.I * (q.2 : ℂ))

/-- The variable weights leave the smoothness of the finite sum unchanged. -/
theorem referenceLatticeChiralWeightedSource_continuous
    (B : Matrix (Fin 2) (Fin 2) ℝ) (A : (ℤ × ℤ) →₀ ℂ)
    (w : (ℤ × ℤ) → ℂ) : Continuous (referenceLatticeChiralWeightedSource B A w) := by
  unfold referenceLatticeChiralWeightedSource
  apply continuous_finsetSum
  intro p _
  unfold referenceLatticeDifferencePhase
  fun_prop

private theorem chiral_chart_phase
    (S B : Matrix (Fin 2) (Fin 2) ℝ) (p : ℤ × ℤ) (x y : ℝ) :
    referenceLatticeDifferencePhase B (-referenceLatticeMatrixApply S (x, y)) p =
      Complex.exp ((referenceLatticeChiralChartMultipliers S B p).1 * (x : ℂ) +
        (referenceLatticeChiralChartMultipliers S B p).2 * (y : ℂ)) := by
  unfold referenceLatticeDifferencePhase referenceLatticeChiralChartMultipliers
  congr 1
  simp only [referenceLatticeMatrixApply, Matrix.transpose_apply, Prod.fst_neg, Prod.snd_neg]
  push_cast
  ring

private theorem chiral_realCast_hasDerivAt (x : ℝ) :
    HasDerivAt (fun s : ℝ => (s : ℂ)) 1 x := by
  rw [hasDerivAt_iff_isLittleO]
  have hzero : (fun s : ℝ => (s : ℂ) - (x : ℂ) - (s - x) • (1 : ℂ)) = fun _ => 0 := by
    funext s
    simp [Complex.real_smul]
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- Differentiating the shape-chart pullback in its first coordinate
multiplies by the first entry of (i S^T p). -/
theorem referenceLatticeChiralWeightedSource_chart_first
    (S B : Matrix (Fin 2) (Fin 2) ℝ) (A : (ℤ × ℤ) →₀ ℂ)
    (w : (ℤ × ℤ) → ℂ) (x y : ℝ) :
    HasDerivAt (fun s => referenceLatticeChiralWeightedSource B A w
      (referenceLatticeMatrixApply S (s, y)))
      (referenceLatticeChiralWeightedSource B A
        (fun p => (referenceLatticeChiralChartMultipliers S B p).1 * w p)
        (referenceLatticeMatrixApply S (x, y))) x := by
  unfold referenceLatticeChiralWeightedSource
  simp_rw [chiral_chart_phase]
  apply HasDerivAt.fun_sum
  intro p _
  let c := referenceLatticeChiralChartMultipliers S B p
  have h := (((chiral_realCast_hasDerivAt x).const_mul c.1).add_const (c.2 * (y : ℂ))).cexp
  convert h.const_mul (w p * A p) using 1
  simp only [c, mul_one]
  ring

/-- Differentiating the shape-chart pullback in its second coordinate
multiplies by the second entry of (i S^T p). -/
theorem referenceLatticeChiralWeightedSource_chart_second
    (S B : Matrix (Fin 2) (Fin 2) ℝ) (A : (ℤ × ℤ) →₀ ℂ)
    (w : (ℤ × ℤ) → ℂ) (x y : ℝ) :
    HasDerivAt (fun s => referenceLatticeChiralWeightedSource B A w
      (referenceLatticeMatrixApply S (x, s)))
      (referenceLatticeChiralWeightedSource B A
        (fun p => (referenceLatticeChiralChartMultipliers S B p).2 * w p)
        (referenceLatticeMatrixApply S (x, y))) y := by
  unfold referenceLatticeChiralWeightedSource
  simp_rw [chiral_chart_phase]
  apply HasDerivAt.fun_sum
  intro p _
  let c := referenceLatticeChiralChartMultipliers S B p
  have h := (((chiral_realCast_hasDerivAt y).const_mul c.2).const_add (c.1 * (x : ℂ))).cexp
  convert h.const_mul (w p * A p) using 1
  simp only [c, mul_one]
  ring

end TiltedIsing.Impl.RG
