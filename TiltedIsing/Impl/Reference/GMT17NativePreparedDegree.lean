-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChargedRescaleMass
public import TiltedIsing.Impl.Reference.GMT17NativeGeneratedDegree
public import TiltedIsing.Impl.Reference.GMT17NativeKineticActivity
import all TiltedIsing.Impl.Reference.GMT17NativeChargedRescaleMass
import all TiltedIsing.Impl.Reference.GMT17NativeChargedConnected
import all TiltedIsing.Impl.Reference.GMT17NativeKineticActivity
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # Exterior support of the prepared native potential

The charged lift preserves the homogeneous degree, and the extracted
kinetic subtraction is homogeneous of degree two. These facts give
the even and scalar-free hypotheses of the next connected expansion.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster

private theorem charged_coord_basis_eq_zero_of_ne (n : ℕ)
    (S : Finset (Fin (4 * pairCount n))) (U : Finset (Fin (2 * (2 * pairCount n))))
    (h : U.card ≠ S.card) :
    (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n (basis (pairCount n) S)) = 0 := by
  rw [basis_eq_ιMulti_self, nativeChargedInput, ExteriorAlgebra.map_apply_ιMulti]
  exact coord_ιMulti_eq_zero_of_card_ne _ h

private theorem charged_coord_eq_zero_of_degree (n : ℕ) (V : Alg (pairCount n))
    (U : Finset (Fin (2 * (2 * pairCount n))))
    (h : ∀ S : Finset (Fin (4 * pairCount n)), S.card = U.card → (basis (pairCount n)).coord S V = 0) :
    (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n V) = 0 := by
  let b := basis (pairCount n)
  have hV : V = ∑ S, b.coord S V • b S := (b.sum_repr V).symm
  conv_lhs => rw [hV]
  simp only [map_sum, map_smul]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hs : S.card = U.card
  · rw [h S hs, zero_smul]
  · rw [charged_coord_basis_eq_zero_of_ne n S U (Ne.symm hs), smul_zero]

private theorem charged_coord_pair_eq_zero (n : ℕ) (x y : Position) (a : Fin 4)
    (U : Finset (Fin (2 * (2 * pairCount n)))) (h : U.card ≠ 2) :
    (monomialBasis (2 * pairCount n)).coord U
      (ExteriorAlgebra.ι ℂ (chargeMajorana n x a) * ExteriorAlgebra.ι ℂ (chargeMajorana n y a)) = 0 := by
  let e : Fin 2 → GeneratorSpace (2 * pairCount n) := ![chargeMajorana n x a, chargeMajorana n y a]
  have he : ExteriorAlgebra.ιMulti ℂ 2 e =
      ExteriorAlgebra.ι ℂ (chargeMajorana n x a) * ExteriorAlgebra.ι ℂ (chargeMajorana n y a) := by
    rw [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ, List.ofFn_succ]
    simp [e]
  rw [← he]
  exact coord_ιMulti_eq_zero_of_card_ne _ h

private theorem charged_coord_kinetic_eq_zero (n : ℕ) (V : Alg (pairCount n))
    (U : Finset (Fin (2 * (2 * pairCount n)))) (h : U.card ≠ 2) :
    (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n (kineticPotential n V)) = 0 := by
  unfold kineticPotential
  simp only [map_sum, map_add, map_smul]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun a _ => ?_
  change (Complex.I * kineticA n V a) •
      (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n (kineticWord n a (liftSite x) e₁)) +
    (Complex.I * kineticB n V a) •
      (monomialBasis (2 * pairCount n)).coord U (nativeChargedInput n (kineticWord n a (liftSite x) e₂)) = 0
  simp only [charged_kineticWord, map_smul, map_sub, charged_coord_pair_eq_zero n _ _ a U h,
    sub_zero, smul_zero, add_zero]

/-- The actual prepared charged potential carries only positive even
degrees when the incoming generated potential has zero scalar part. -/
theorem prepared_charged_coord_zero_of_scalar (n j : ℕ) (v : ℝ)
    (hscalar : scalarPart (finitePotential n v j) = 0)
    (U : Finset (Fin (2 * (2 * pairCount n)))) (hU : U = ∅ ∨ ¬Even U.card) :
    (monomialBasis (2 * pairCount n)).coord U
      (nativeChargedInput n (preparedPotential n (finitePotential n v j))) = 0 := by
  have h₂ : U.card ≠ 2 := by
    rcases hU with rfl | hodd
    · simp
    · exact fun he => hodd (by rw [he]; decide)
  have hV := charged_coord_eq_zero_of_degree n (finitePotential n v j) U (fun S hS => by
    rcases hU with rfl | hodd
    · have he : S = ∅ := Finset.card_eq_zero.mp (hS.trans Finset.card_empty)
      subst S
      exact hscalar
    · by_contra h
      exact hodd (hS ▸ finitePotential_even_support n j v S h))
  rw [preparedPotential, coord_nativeChargedInput_rescaleEven, map_sub, map_sub,
    hV, charged_coord_kinetic_eq_zero n _ U h₂, sub_zero, mul_zero]

end TiltedIsing.Impl.Reference.GMT17Native
