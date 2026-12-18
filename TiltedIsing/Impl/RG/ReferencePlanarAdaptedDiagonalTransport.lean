-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedGrassmannTransport
import Mathlib.Tactic

/-! # Diagonal field normalization for reference transport

A mode-dependent colour rescaling pulls the covariance back by the product
of its two field factors. This is a finite-dimensional step toward matching
the chiral factors in the adapted Fourier frame; it does not identify the
continuum interaction or endpoint.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann

/-- The explicit covariance pullback for diagonal colour rescalings. -/
theorem referencePlanar_diagonal_covariance_pullback {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (b w : Fin n → ℂ) :
    (Matrix.of fun i j => ∑ a, ∑ c,
      (if i = a then b i else 0) * C a c * (if j = c then w j else 0)) =
      Matrix.of (fun i j => b i * C i j * w j) := by
  ext i j
  simp

/-- Every finite connected coefficient transports under diagonal colour
rescalings, with the covariance factors displayed mode by mode. -/
theorem referencePlanar_connectedCoefficient_diagonal {n : ℕ}
    (Cs : List (Matrix (Fin n) (Fin n) ℂ)) (b w : Fin n → ℂ)
    (V : Algebra n) (k : ℕ) :
    diracSuccessiveConnectedCoefficient Cs
        (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
          (fun i a => if i = a then b i else 0)
          (fun i a => if i = a then w i else 0)) V) k =
      ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
          (fun i a => if i = a then b i else 0)
          (fun i a => if i = a then w i else 0))
        (diracSuccessiveConnectedCoefficient
          (Cs.map fun C => Matrix.of (fun i j => b i * C i j * w j)) V k) := by
  simpa only [referencePlanar_diagonal_covariance_pullback] using
    referencePlanar_connectedCoefficient_colourLinear Cs
      (fun i a => if i = a then b i else 0)
      (fun i a => if i = a then w i else 0) V k

end TiltedIsing.Impl.RG
