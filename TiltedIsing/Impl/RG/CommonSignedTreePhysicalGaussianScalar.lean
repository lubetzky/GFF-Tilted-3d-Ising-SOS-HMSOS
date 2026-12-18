-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
import Mathlib.Tactic

/-! # Gaussian normalization on the regular modes

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The diagonal determinant from moving
the kinetic term is tracked independently of the connected interaction.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- Determinant ratio for a finite regular set of diagonal modes when
the kinetic jet is moved into the Gaussian. Each factor uses the curvature
in the old normalized fields. -/
noncomputable def physicalKineticGaussianFactor
    (A : AdaptedInfraredCutoffData) (j : ℕ) (z Z : ℂ)
    (M : Finset (Fin 2 × (ℝ × ℝ))) : ℂ :=
  ∏ m ∈ M,
    let L := linearDispersion A.shell m.1 m.2
    let E := localDispersion A.shell m.1 m.2 - L
    ((1+z*(nativeAdaptedInfraredCutoff A j m.2 : ℂ))*L + E/Z) / (L+E/Z)

/-- At the actual initial history the regular Gaussian determinant ratio
is one. The regular-mode restriction ensures that the determinant
denominator excludes the moving zero. -/
theorem physicalKineticGaussianFactor_initial
    (A : AdaptedInfraredCutoffData) (M : Finset (Fin 2 × (ℝ × ℝ)))
    (hM : ∀ m ∈ M, m.2 ∈ adaptedInfraredMomentumAnnulus A 0) :
    physicalKineticGaussianFactor A 0 0 1 M = 1 := by
  unfold physicalKineticGaussianFactor
  refine Finset.prod_eq_one ?_
  intro m hm
  have h := movingNativeCorrection_denominator_ne_zero A m.1 (hM m hm)
  simp only [zero_mul, add_zero, one_mul, div_one]
  rw [add_sub_cancel, div_self h]

end TiltedIsing.Impl.RG.Packet3

