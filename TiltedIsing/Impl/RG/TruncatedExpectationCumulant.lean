-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationGaussianExternal
import Mathlib.Tactic

/-!
# Actual Gaussian joint moments and truncated expectations

Source the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. Joint moments use the actual normalized
Berezin functional, with the external Grassmann coefficients retained.
The joint cumulant is defined by the usual ordered-partition formula:

`∑_{r=1}^n (-1)^(r-1)/r ∑_{ordered partitions into r blocks} ∏_{blocks} moment`.

The coefficient `1/r` and ordered blocks are the finite logarithmic-series
convention. For commuting moments it is the usual unordered-partition
coefficient `(-1)^(r-1) (r-1)!`. Complete even vertices are central by the
proved exterior-algebra lemma. This definition does not use the replica
projection, forest formula, or tree expansion.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Actual Gaussian moment of the indicated vertex subfamily. The fixed
vertex ordering specifies the product also for inputs that are not even;
the source uses complete even monomials. -/
@[expose] noncomputable def gaussianJointMoment {n d : ℕ} {V : Type*} [LinearOrder V]
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) (S : Finset V) : Algebra d :=
  externalGaussianExpectation K hK ((S.sort (· ≤ ·)).map X).prod

/-- Actual coefficient-valued Gaussian joint cumulant, by the ordered-
partition form of the logarithmic moment–cumulant formula. Surjections label
ordered nonempty blocks; each block contains its actual vertex insertion
and is evaluated by the normalized Berezin Gaussian functional. -/
@[expose] noncomputable def gaussianJointCumulant {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) : Algebra d :=
  ∑ r ∈ (Finset.range (Fintype.card V + 1)).erase 0,
    (((-1 : ℂ) ^ (r - 1)) / (r : ℂ)) •
      ∑ f : V → Fin r, if Function.Surjective f then
        (List.ofFn fun j : Fin r => gaussianJointMoment K hK X
          (Finset.univ.filter fun i => f i = j)).prod else 0

/-- The prescribed external coefficient of the actual Gaussian cumulant.
This is the source's convention for external fields (Theorem 5.10 [`thm:truncated_expectation_bound`]). -/
@[expose] noncomputable def gaussianTruncatedExternalCoefficient {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V]
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) (externalMonomial : Finset (Fin (2 * d))) : ℂ :=
  (monomialBasis d).coord externalMonomial (gaussianJointCumulant K hK X)

@[simp] theorem gaussianJointMoment_empty {n d : ℕ} {V : Type*} [LinearOrder V]
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) : gaussianJointMoment K hK X ∅ = 1 := by
  simp [gaussianJointMoment]

@[simp] theorem gaussianJointMoment_singleton {n d : ℕ} {V : Type*} [LinearOrder V]
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : V → GaussianExternalAlgebra n d) (i : V) :
    gaussianJointMoment K hK X {i} = externalGaussianExpectation K hK (X i) := by
  simp [gaussianJointMoment]

/-- The one-input actual Gaussian cumulant equals its actual Gaussian
expectation, independently of replica projection or tree expansion. -/
theorem gaussianJointCumulant_singleton {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0)
    (X : Fin 1 → GaussianExternalAlgebra n d) :
    gaussianJointCumulant K hK X = externalGaussianExpectation K hK (X 0) := by
  have hr : (Finset.range (Fintype.card (Fin 1) + 1)).erase 0 = {1} := by decide
  rw [gaussianJointCumulant, hr, Finset.sum_singleton]
  have hs : ∀ f : Fin 1 → Fin 1, Function.Surjective f := fun f b =>
    ⟨0, Subsingleton.elim _ _⟩
  simp only [Nat.sub_self, pow_zero, Nat.cast_one, div_one, one_smul,
    hs, ite_true, Fintype.sum_unique]
  have hf : (Finset.univ.filter fun i : Fin 1 => (default : Fin 1 → Fin 1) i = 0) = {0} := by
    ext i
    simp [Subsingleton.elim i 0]
  simp [List.ofFn_succ, hf]

/-- The source's one-input unit clause for the actual Berezin Gaussian
cumulant, not merely for its replica projection. -/
theorem gaussianJointCumulant_unit_singleton {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    gaussianJointCumulant (d := d) K hK
      (fun _ : Fin 1 => (1 : GaussianExternalAlgebra n d)) = 1 := by
  rw [gaussianJointCumulant_singleton, externalGaussianExpectation_one]

end TiltedIsing.Impl.RG
