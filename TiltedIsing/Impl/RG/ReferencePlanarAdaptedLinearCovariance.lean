-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedCutoffIdentification
import Mathlib.Tactic

/-! # Linear reference covariance in adapted coordinates

This is the momentum-symbol part of the coordinate bridge. The remaining
Fourier measure and interaction transport are separate obligations.
-/

public section

namespace TiltedIsing.Impl.RG

/-- The two linearized lattice dispersions match the reference Dirac
conventions after the adapted coordinate change, with their chiral phases. -/
theorem referencePlanar_adapted_linearDispersion
    (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    linearDispersion D.shell 0 q =
        Complex.I * referenceDensityShellDispersion true (D.A q) ∧
    linearDispersion D.shell 1 q =
        -Complex.I * referenceDensityShellDispersion false (D.A q) := by
  constructor
  · rw [D.linear_plus_coordinates]
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
    ring_nf
    simp [Complex.I_sq]
  · rw [D.linear_minus_reflection, D.linear_plus_coordinates]
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]

end TiltedIsing.Impl.RG
