-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualStencilRows
public import TiltedIsing.Impl.RG.TorusFirstTreesSelectedSupportBound
import Mathlib.Tactic

/-! # Actual selected-column entries on the physical quotient

The chart ordering can repeat positions across distinct inputs. The
original covariance depends on the physical site positions, while
the column operator is diagonal in the input label (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section
open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Dimers

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Ordinary shifted fast covariance on all original patch slots. As
in the actual Fourier pullback, the white site carries its unit gauge. -/
noncomputable def torusFirstTreesPhysicalPatchCovariance {T : RGTorusShape} {n t : V → ℕ}
    (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    Matrix (Fin (Fintype.card (Σ v, Fin (n v))))
      (Fin (Fintype.card (Σ v, Fin (n v)))) ℂ :=
  Matrix.of fun i j =>
    let u := firstTreePatchEnum n i
    let v := firstTreePatchEnum n j
    torusFirstStepModeGauge y * torusFirstStepActualFastPhysicalValue D y
      (((S u.1).white u.2).val.1 - ((S v.1).black v.2).val.1)

/-- The assigned position of an active column is its patch white site.
The identity complement keeps the black site. -/
noncomputable def torusFirstTreesFatColumnSite {T : RGTorusShape} {n t : ℕ}
    (S : RGTorusPatchSupport T n t) (j : Fin n) : QuotientHexVertex (rgPeriodLattice T.basis) :=
  if S.patch j = none then (S.black j).val else (S.white j).val

/-- The selected covariance at each actual cross-input slot is bounded
by the common spatial contraction row. This includes active patch
white centres and identity columns, with repeated input labels kept. -/
theorem torusFirstTrees_actualSelectedCovariance_le_stencil
    {T : RGTorusShape} {n t : V → ℕ} (S : ∀ i, RGTorusPatchSupport T (n i) (t i))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (D : FirstIntegrationCutoff) (a : ℝ) (i j : Σ v, Fin (n v)) :
    let Γ := rgPeriodLattice T.basis
    let x := ((S i.1).white i.2).val
    let z := torusFirstTreesFatColumnSite (S j.1) j.2
    let K v := rgTorusPatchMatrix (S v) (torusEntropyPatches_actualBerezinPatchKernel T w y)
    ENNReal.ofReal (‖torusFirstTreesSelectedCovariance K
      (torusFirstTreesPhysicalPatchCovariance S D y) ((firstTreePatchEnum n).symm i)
      ((firstTreePatchEnum n).symm j)‖ *
        Real.exp (a * torusFirstTreesQuotientEdgeCost Γ x.1 z.1)) ≤
      torusFirstTreesStencilEdge Γ a (torusFirstStepActualFastPhysicalValue D y) x z := by
  intro Γ x z K
  let g := torusFirstStepActualFastPhysicalValue (T := T) D y
  let f := torusFirstTreesPhysicalPatchCovariance S D y ((firstTreePatchEnum n).symm i)
  have hlocal := torusFirstTrees_inputColumnMatrix_sum K f j.1 j.2
  simp only [smul_eq_mul] at hlocal
  have hlocal' :
      torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance S D y)
        ((firstTreePatchEnum n).symm i) ((firstTreePatchEnum n).symm j) =
        torusFirstStepModeGauge y *
          ∑ k, K j.1 k j.2 * g (x.1 - ((S j.1).black k).val.1) := by
    rw [torusFirstTreesSelectedCovariance, Matrix.of_apply]
    change (∑ k, torusFirstTreesInputColumnMatrix K ((firstTreePatchEnum n).symm j) k * f k) = _
    rw [hlocal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [f, torusFirstTreesPhysicalPatchCovariance, Matrix.of_apply, g, x]
    rw [(firstTreePatchEnum n).apply_symm_apply i,
      (firstTreePatchEnum n).apply_symm_apply ⟨j.1, k⟩]
    ring
  have hz : z.1 = torusFirstTreesFatColumnCentre (S j.1) j.2 := by
    dsimp [z, torusFirstTreesFatColumnSite, torusFirstTreesFatColumnCentre]
    split <;> rfl
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  rw [hlocal', norm_mul, hg, one_mul, mul_comm]
  exact torusFirstTrees_selectedContraction_le_stencilEdge (S j.1) w y hy g a x z j.2 hz

end TiltedIsing.Impl.RG
