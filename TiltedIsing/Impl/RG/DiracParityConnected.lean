-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityExternal
import Mathlib.Tactic

/-! # Coefficientwise reflection of the connected effective interaction

Finite coefficients of `log E exp(λV)`, constructed
from the actual Berezin Gaussian moments. Ordered nonempty partition
blocks give the logarithmic coefficient `(-1)^(r-1)/r`, and the factor
`1/n!` converts the labeled cumulant to an ordinary Taylor coefficient.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The coefficient of `λ^n` in the formal normalized source functional's
logarithm, built from the actual Gaussian moments of `V`.
The `n=0` coefficient is zero. Products of block moments retain their
order in the external Grassmann algebra.
-/
@[expose] noncomputable def diracConnectedCoefficient {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (V : GaussianExternalAlgebra n d) (order : ℕ) : Algebra d :=
  ((Nat.factorial order : ℂ)⁻¹) •
    ∑ r ∈ (Finset.range (order + 1)).erase 0,
      (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
        ∑ f : Fin order → Fin r, if Function.Surjective f then
          (List.ofFn fun j : Fin r => externalCovarianceFunctional C
            (V ^ (Finset.univ.filter fun i => f i = j).card)).prod else 0

/-- Covariance-preserving reflection of an invariant actual interaction
passes to every connected coefficient. No analyticity or convergence
assumption is used in this coefficientwise finite statement.
-/
theorem diracParity_connected_reflection {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (r : Fin n → Fin n) (t : Fin d → Fin d)
    (hodd : ∀ i j, C (r i) (r j) = -C i j)
    (V : GaussianExternalAlgebra n d)
    (hV : ExteriorAlgebra.map (diracJointGeneratorMap Complex.I r t) V = V)
    (order : ℕ) :
    ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I t t)
      (diracConnectedCoefficient C V order) = diracConnectedCoefficient C V order := by
  have hmoment (k : ℕ) :
      ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I t t)
        (externalCovarianceFunctional C (V ^ k)) = externalCovarianceFunctional C (V ^ k) := by
    rw [← diracParity_external_reflection C r t hodd, map_pow, hV]
  simp only [diracConnectedCoefficient, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  split_ifs with hsurj
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def, hmoment]
  · simp

end TiltedIsing.Impl.RG
