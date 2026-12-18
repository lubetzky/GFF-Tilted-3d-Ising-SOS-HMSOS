-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesColourGauge
import Mathlib.Tactic

/-! # Unbalanced fast choices vanish in the actual Berezin cumulant

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Opposite colour scaling preserves
the actual covariance functional. Multilinearity then forces a
role-labelled cumulant with unequal retained fast-colour counts to
vanish. External occurrences are not counted as integrated colours.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Homogeneous colour factor of one chosen occurrence role. -/
@[expose] noncomputable def firstTreeRoleScalar (c : ℂ) : FirstTreeFieldRole → ℂ
  | .fastBlack => c
  | .fastWhite => c⁻¹
  | .external => 1

theorem firstTreeRoleScalar_prod {N : ℕ}
    (role : Fin N → FirstTreeFieldRole) (c : ℂ) :
    (∏ i, firstTreeRoleScalar c (role i)) =
      c^(firstTreeRoleCount role .fastBlack) * (c⁻¹)^(firstTreeRoleCount role .fastWhite) := by
  rw [← Fintype.prod_fiberwise' role (firstTreeRoleScalar c)]
  simp only [Finset.prod_const, Finset.card_univ]
  have hroles (f : FirstTreeFieldRole → ℂ) :
      (∏ r, f r) = f .fastBlack*f .fastWhite*f .external := by
    change (∏ r ∈ {FirstTreeFieldRole.fastBlack,.fastWhite,.external}, f r) = _
    simp [mul_assoc]
  rw [hroles]
  simp only [firstTreeRoleScalar, one_pow, mul_one, firstTreeRoleCount]

/-- The actual source vectors have their prescribed colour degrees. -/
theorem firstTreeRoleVectors_colourScale {N m d : ℕ}
    (role : Fin N → FirstTreeFieldRole) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (c : ℂ) :
    firstTreeExternalColourMap m d c ∘ firstTreeRoleVectors role b w e =
      fun i => firstTreeRoleScalar c (role i) • firstTreeRoleVectors role b w e i := by
  funext i
  cases h : role i <;>
    simp [Function.comp_apply, firstTreeRoleVectors, h, firstTreeRoleScalar,
      firstTreeExternalColourMap, gaussianDiagonalScale_black, gaussianDiagonalScale_white]

section Cumulant
variable {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
variable (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
variable (role : Fin N → FirstTreeFieldRole) (b w : Fin N → Fin m)
variable (e : Fin N → GeneratorSpace d)

/-- Every globally unbalanced retained-fast choice has zero actual
connected Berezin coefficient, before external extraction. -/
theorem firstTreeUnbalancedChoice_cumulant
    (hbalance : firstTreeRoleCount role .fastBlack ≠ firstTreeRoleCount role .fastWhite) :
    gaussianCovarianceJointCumulant C (a.insertion (firstTreeRoleVectors role b w e)) = 0 := by
  let v := firstTreeRoleVectors role b w e
  let T := firstTreeExternalColourMap m d (2 : ℂ)
  let z := gaussianCovarianceJointCumulant C (a.insertion v)
  let s := (2 : ℂ)^(firstTreeRoleCount role .fastBlack) *
    ((2 : ℂ)⁻¹)^(firstTreeRoleCount role .fastWhite)
  have hm : a.insertion (T ∘ v) = fun i => ExteriorAlgebra.map T (a.insertion v i) := by
    funext i
    simp only [GaussianOccurrenceFamily.insertion, map_list_prod, List.map_map,
      Function.comp_def, ExteriorAlgebra.map_apply_ι]
  have hinv : gaussianCovarianceJointCumulant C (a.insertion (T ∘ v)) = z := by
    rw [hm]
    exact firstTreeCumulant_map_of_functional_invariant C T
      (firstTreeExternalCovarianceFunctional_colourScale C 2 (by norm_num)) _
  have hhom : gaussianCovarianceJointCumulant C (a.insertion (T ∘ v)) = s • z := by
    rw [← firstTreeCumulantMultilinear_apply]
    change firstTreeCumulantMultilinear C a
      (firstTreeExternalColourMap m d 2 ∘ firstTreeRoleVectors role b w e) = _
    rw [firstTreeRoleVectors_colourScale, MultilinearMap.map_smul_univ,
      firstTreeRoleScalar_prod, firstTreeCumulantMultilinear_apply]
  have hs : s ≠ 1 := by
    intro h
    have heq : (2 : ℂ)^(firstTreeRoleCount role .fastBlack) =
        (2 : ℂ)^(firstTreeRoleCount role .fastWhite) := by
      have h' := congrArg (fun x : ℂ => x*(2 : ℂ)^(firstTreeRoleCount role .fastWhite)) h
      simpa [s, mul_assoc, ← mul_pow] using h'
    have heq' : (2 : ℕ)^(firstTreeRoleCount role .fastBlack) =
        (2 : ℕ)^(firstTreeRoleCount role .fastWhite) := by exact_mod_cast heq
    exact hbalance ((pow_right_injective₀ (by norm_num : (0 : ℕ) < 2) (by norm_num)) heq')
  have hz : (s-1) • z = 0 := by
    rw [sub_smul, one_smul, ← hhom, hinv, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hs)

end Cumulant

end TiltedIsing.Impl.RG
