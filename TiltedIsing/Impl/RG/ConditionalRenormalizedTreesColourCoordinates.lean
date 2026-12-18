-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourGauge
import Mathlib.Tactic

/-! # Vanishing of unbalanced actual output coordinates

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The two colour counts refer to actual
finite output generators; coincident sites of different colours remain distinct.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Diagonal generator scaling retains the exact support and its sign. -/
theorem initialEndpoint_diagonal_monomial {d : ℕ}
    (a : Fin (2*d) → ℂ) (U : Finset (Fin (2*d))) :
    ExteriorAlgebra.map (gaussianDiagonalScale a) (monomialBasis d U) =
      (∏ j ∈ U, a j) • monomialBasis d U := by
  let v := Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard (rfl : U.card = U.card))
  have hscale (i : Fin U.card) : gaussianDiagonalScale a ((Pi.basisFun ℂ (Fin (2*d))) (v i)) =
      a (v i) • (Pi.basisFun ℂ (Fin (2*d))) (v i) := by
    funext j
    by_cases h : j = v i <;> simp [gaussianDiagonalScale, Pi.basisFun_apply, Pi.single_apply, h]
  rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.map_apply_ιMulti]
  change ExteriorAlgebra.ιMulti ℂ U.card
    (fun i => gaussianDiagonalScale a ((Pi.basisFun ℂ (Fin (2*d))) (v i))) = _
  simp_rw [hscale]
  rw [AlternatingMap.map_smul_univ]
  congr 1
  have him : Finset.univ.image v = U := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard (rfl : U.card = U.card)) j)
  conv_rhs => rw [← him]
  rw [Finset.prod_image (fun i _ j _ h => v.injective h)]

/-- Exact diagonal coordinate law for arbitrary finite polynomials. -/
theorem initialEndpoint_diagonal_coordinate {d : ℕ}
    (a : Fin (2*d) → ℂ) (U : Finset (Fin (2*d))) (z : Algebra d) :
    (monomialBasis d).coord U (ExteriorAlgebra.map (gaussianDiagonalScale a) z) =
      (∏ j ∈ U, a j) * (monomialBasis d).coord U z := by
  have he : ((monomialBasis d).coord U).comp
      (ExteriorAlgebra.map (gaussianDiagonalScale a)).toLinearMap =
      (∏ j ∈ U, a j) • (monomialBasis d).coord U := by
    apply (monomialBasis d).ext
    intro V
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      initialEndpoint_diagonal_monomial, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · subst V; rfl
    · simp
  exact LinearMap.congr_fun he z

/-- Colour gauge invariance forces unequal black/white coordinate
counts to vanish, without any determinant or convergence premise. -/
theorem initialEndpoint_coordinate_eq_zero_of_unbalanced {d : ℕ}
    (z : Algebra d)
    (hz : ExteriorAlgebra.map (gaussianDiagonalScale (gaussianColourWeights d 2)) z = z)
    (U : Finset (Fin (2*d)))
    (hU : (U.filter (fun j => j.val < d)).card ≠
      (U.filter (fun j => ¬ j.val < d)).card) :
    (monomialBasis d).coord U z = 0 := by
  have he := congrArg ((monomialBasis d).coord U) hz
  rw [initialEndpoint_diagonal_coordinate] at he
  have hp : (∏ j ∈ U, gaussianColourWeights d (2 : ℂ) j) =
      (2 : ℂ) ^ (U.filter (fun j => j.val < d)).card *
        ((2 : ℂ)⁻¹) ^ (U.filter (fun j => ¬ j.val < d)).card := by
    simp [gaussianColourWeights, Finset.prod_ite]
  rw [hp] at he
  have hne : (2 : ℂ) ^ (U.filter (fun j => j.val < d)).card *
      ((2 : ℂ)⁻¹) ^ (U.filter (fun j => ¬ j.val < d)).card ≠ 1 := by
    intro h
    have h' := congrArg (fun z : ℂ => z * (2 : ℂ) ^
      (U.filter (fun j => ¬ j.val < d)).card) h
    simp only [mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      one_pow, mul_one, one_mul] at h'
    have hn : (2 : ℕ) ^ (U.filter (fun j => j.val < d)).card =
        (2 : ℕ) ^ (U.filter (fun j => ¬ j.val < d)).card := by exact_mod_cast h'
    exact hU ((pow_right_injective₀ (by norm_num : (0 : ℕ) < 2) (by norm_num)) hn)
  exact (mul_eq_zero.mp (show
    ((2 : ℂ) ^ (U.filter (fun j => j.val < d)).card *
        ((2 : ℂ)⁻¹) ^ (U.filter (fun j => ¬ j.val < d)).card - 1) *
      (monomialBasis d).coord U z = 0 by rw [sub_mul, one_mul, he, sub_self])).resolve_left
    (sub_ne_zero.mpr hne)

/-- Every unbalanced coordinate of the actual mixed connected cumulant
vanishes, including all repeated input vertices. -/
theorem initialEndpoint_combinedCumulant_unbalanced
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d r : ℕ} (site : Fin d → ℤ × ℤ)
    (p : Fin (r+1) → FirstSourceCombinedInput) (coefficient : Fin (r+1) → ℂ)
    (U : Finset (Fin (2*d)))
    (hU : (U.filter (fun j => j.val < d)).card ≠
      (U.filter (fun j => ¬ j.val < d)).card) :
    (monomialBasis d).coord U
      (firstSourceCombinedCumulant L T D ζ radius c site p coefficient) = 0 :=
  initialEndpoint_coordinate_eq_zero_of_unbalanced _
    (initialEndpoint_combinedCumulant_colourInvariant L T D ζ radius c site p coefficient
      2 (by norm_num)) U hU

end TiltedIsing.Impl.RG
