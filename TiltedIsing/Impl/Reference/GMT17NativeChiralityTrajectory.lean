-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChiralityInterchange
public import TiltedIsing.Impl.Reference.GMT17NativeBlockTrajectory
public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalTrajectory
import Mathlib.Tactic

/-! # Generated slope transport under (B.3)

The reflected chirality exchange changes the sign of the second
centered moment. The reflected symmetric difference changes that
same sign in the subtracted polynomial.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem liftedLegEval_chiral (n : ℕ) (a : Leg) (U : Gen (pairCount n)) :
    liftedLegEval n (reflectY a.1, interchangeChiralities a.2) (chiralInterchangeGen n U) =
      chiralFieldSign a.2 * liftedLegEval n a U := by
  change ((liftedLegLinear n (reflectY a.1, interchangeChiralities a.2)).comp
      (chiralInterchangeGen n)) U = (chiralFieldSign a.2 • liftedLegLinear n a) U
  apply LinearMap.congr_fun
  refine (Pi.basisFun ℂ _).ext fun i => ?_
  rw [Pi.basisFun_apply]
  change liftedLegEval n (reflectY a.1, interchangeChiralities a.2)
    (chiralInterchangeGen n (Pi.single i 1)) = chiralFieldSign a.2 * liftedLegEval n a (Pi.single i 1)
  have hs (c : ℂ) (u : Gen (pairCount n)) (b : Leg) :
      liftedLegEval n b (c • u) = c * liftedLegEval n b u :=
    (liftedLegLinear n b).map_smul c u
  by_cases hi : InPhiBlock i
  · obtain ⟨y, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
    rw [← majoranaVector_lift, chiralInterchangeGen_majorana, hs,
      liftedLegEval_majorana n (reflectY a.1, interchangeChiralities a.2)
        (reflectY (liftSite y), interchangeChiralities γ),
      liftedLegEval_majorana n a (liftSite y, γ)]
    have h (x : Position) : reduceSite n (reflectY x) = reflectY (reduceSite n x) := by
      simp [reduceSite, reflectY]
    have hr (p q : Site n) : reflectY p = reflectY q ↔ p = q := by
      simp only [reflectY, Prod.mk.injEq, neg_inj]
      exact Prod.ext_iff.symm
    simp only [h, hr, Equiv.apply_eq_iff_eq]
    split_ifs with he
    · rw [reflected_seam_product n _ _ he.1, he.2]
    · simp
  · obtain ⟨y, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
    rw [← internalVector_lift, chiralInterchangeGen_internal, hs,
      liftedLegEval_internal n (reflectY a.1, interchangeChiralities a.2)
        (reflectY (liftSite y), interchangeChiralities γ),
      liftedLegEval_internal n a (liftSite y, γ)]
    simp

/-- The actual finite quadratic row under the spatial and flavor
transformation (B.3). -/
theorem shiftedQuadraticRow_chiralInterchange (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4) (r : Position) :
    shiftedQuadraticRow n (chiralInterchange n V) (interchangeChiralities γ) (reflectY r) =
      shiftedQuadraticRow n V γ r := by
  let w : Fin 2 → Leg := ![(0, γ), (-r, γ)]
  let τ : Leg → Leg := fun a => (reflectY a.1, interchangeChiralities a.2)
  have hw : τ ∘ w =
      (![(0, interchangeChiralities γ), (-reflectY r, interchangeChiralities γ)] : Fin 2 → Leg) := by
    funext i
    fin_cases i <;> simp [τ, w, reflectY]
  simp only [shiftedQuadraticRow_eq_liftedKernel, ← hw, chiralInterchange]
  rw [liftedKernel_map_of_legEval n _ τ (fun a => chiralFieldSign a.2) (liftedLegEval_chiral n)]
  change (∏ _ : Fin 2, chiralFieldSign γ) * liftedKernel n w V = _
  simp only [Fin.prod_univ_two, ← pow_two, chiralFieldSign_sq, one_mul]
  rfl

private theorem chiralInterchange_kineticWord (n : ℕ) (γ : Fin 4) (x e : Position) :
    chiralInterchange n (kineticWord n γ x e) =
      kineticWord n (interchangeChiralities γ) (reflectY x) (reflectY e) := by
  have h : chiralInterchangeGen n (symmetricDifference n x e γ) =
      chiralFieldSign γ •
        symmetricDifference n (reflectY x) (reflectY e) (interchangeChiralities γ) := by
    unfold symmetricDifference
    simp only [map_smul, map_sub, chiralInterchangeGen_majorana, reflectY_add,
      reflectY_sub_position, ← smul_sub]
    rw [smul_comm (1 / 2 : ℂ)]
  simp only [chiralInterchange, kineticWord, map_mul, ExteriorAlgebra.map_apply_ι,
    chiralInterchangeGen_majorana, h, map_smul]
  rw [smul_mul_smul_comm, ← pow_two, chiralFieldSign_sq, one_smul]

private theorem chiralInterchange_kineticPotential_of_invariant (n : ℕ) (V : Alg (pairCount n))
    (hV : chiralInterchange n V = V) :
    chiralInterchange n (kineticPotential n V) = kineticPotential n V := by
  unfold kineticPotential
  rw [map_sum]
  refine Fintype.sum_equiv (reflectSiteY n) _ _ fun x => ?_
  rw [map_sum]
  refine Fintype.sum_equiv interchangeChiralities _ _ fun γ => ?_
  have h := kinetic_moments_eq_of_interchangeChiralities_reflectY n V γ (fun r => by
    simpa only [hV] using shiftedQuadraticRow_chiralInterchange n V γ r)
  change chiralInterchange n
      ((Complex.I * kineticA n V γ) • kineticWord n γ (liftSite x) e₁ +
        (Complex.I * kineticB n V γ) • kineticWord n γ (liftSite x) e₂) =
    (Complex.I * kineticA n V (interchangeChiralities γ)) •
        kineticWord n (interchangeChiralities γ) (liftSite (reflectSiteY n x)) e₁ +
      (Complex.I * kineticB n V (interchangeChiralities γ)) •
        kineticWord n (interchangeChiralities γ) (liftSite (reflectSiteY n x)) e₂
  simp only [map_add, map_smul, chiralInterchange_kineticWord, h.1, h.2,
    show reflectY e₁ = e₁ from rfl, show reflectY e₂ = -e₂ from rfl,
    kineticWord_neg_direction, kineticWord_reflect_lift, mul_neg, smul_neg, neg_smul]

/-- Each actual generated potential has the chirality exchange (B.3). -/
theorem chiralInterchange_finitePotential (n j : ℕ) (v : ℝ) :
    chiralInterchange n (finitePotential n v j) = finitePotential n v j := by
  induction j with
  | zero => exact chiralInterchange_barePotential n v
  | succ j ih =>
    change chiralInterchange n (connectedStep n j (finitePotential n v j)) = _
    let τ : Leg → Leg := fun a => (reflectY a.1, interchangeChiralities a.2)
    let s : Leg → ℂ := fun a => chiralFieldSign a.2
    apply map_connectedStep_of_fieldSymmetry n j (finitePotential n v j)
      (chiralInterchangeGen n) τ s
    · exact fun a => chiralInterchangeGen_majorana n a.1 a.2
    · exact fun a => chiralInterchangeGen_internal n a.1 a.2
    · intro a b
      rw [show finiteCovariance n j _ (τ a) (τ b) = finiteCovariance n j _ a b from
        finiteCovariance_interchangeChiralities_reflectY n j _ a b]
      by_cases hab : a.2 = b.2
      · dsimp only [s]
        rw [← hab, ← pow_two, chiralFieldSign_sq, one_mul]
      · rw [finiteCovariance, if_neg hab, mul_zero]
    · exact ih
    · exact chiralInterchange_kineticPotential_of_invariant n _ ih

/-- The first centered kinetic moment is equal in the two chiralities.
The second centered kinetic moment reverses sign. -/
theorem finitePotential_kinetic_moments_interchangeChiralities (n j : ℕ) (v : ℝ)
    (γ : Fin 4) :
    kineticA n (finitePotential n v j) (interchangeChiralities γ) =
      kineticA n (finitePotential n v j) γ ∧
    kineticB n (finitePotential n v j) (interchangeChiralities γ) =
      -kineticB n (finitePotential n v j) γ := by
  apply kinetic_moments_eq_of_interchangeChiralities_reflectY
  intro r
  simpa only [chiralInterchange_finitePotential] using
    shiftedQuadraticRow_chiralInterchange n (finitePotential n v j) γ r

end TiltedIsing.Impl.Reference.GMT17Native
