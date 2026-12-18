-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBlockInterchange
public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalKernel
public import TiltedIsing.Impl.Reference.GMT17NativeLinearSymmetryStep
import Mathlib.Tactic

/-! # Equal generated slopes in the two Majorana blocks

Use (B.2) on each actual ordered kernel, then reindex the two terms of
the sine subtraction. The field signs cancel in every surviving pair.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

private theorem liftedLegEval_block (n : ℕ) (a : Leg) (U : Gen (pairCount n)) :
    liftedLegEval n (a.1, interchangeBlocks a.2) (blockInterchangeGen n U) =
      blockFieldSign a.2 * liftedLegEval n a U := by
  change ((liftedLegLinear n (a.1, interchangeBlocks a.2)).comp (blockInterchangeGen n)) U =
    (blockFieldSign a.2 • liftedLegLinear n a) U
  apply LinearMap.congr_fun
  refine (Pi.basisFun ℂ _).ext fun i => ?_
  rw [Pi.basisFun_apply]
  change liftedLegEval n (a.1, interchangeBlocks a.2) (blockInterchangeGen n (Pi.single i 1)) =
    blockFieldSign a.2 * liftedLegEval n a (Pi.single i 1)
  have hs (c : ℂ) (u : Gen (pairCount n)) (b : Leg) :
      liftedLegEval n b (c • u) = c * liftedLegEval n b u :=
    (liftedLegLinear n b).map_smul c u
  by_cases hi : InPhiBlock i
  · obtain ⟨y, γ, rfl⟩ := exists_fieldIndex_of_inPhi n i hi
    rw [← majoranaVector_lift, blockInterchangeGen_majorana, hs,
      liftedLegEval_majorana n (a.1, interchangeBlocks a.2) (liftSite y, interchangeBlocks γ),
      liftedLegEval_majorana n a (liftSite y, γ)]
    simp only [Equiv.apply_eq_iff_eq]
    split_ifs with he
    · rw [he.2]
    · simp
  · obtain ⟨y, γ, rfl⟩ := exists_internalIndex_of_not_inPhi n i hi
    rw [← internalVector_lift, blockInterchangeGen_internal, hs,
      liftedLegEval_internal n (a.1, interchangeBlocks a.2) (liftSite y, interchangeBlocks γ),
      liftedLegEval_internal n a (liftSite y, γ)]
    simp

/-- The color exchange of the actual signed diagonal kernel, without
assuming any equality of slopes. -/
theorem shiftedQuadraticRow_blockInterchange (n : ℕ) (V : Alg (pairCount n))
    (γ : Fin 4) (r : Position) :
    shiftedQuadraticRow n (blockInterchange n V) (interchangeBlocks γ) r =
      shiftedQuadraticRow n V γ r := by
  let w : Fin 2 → Leg := ![(0, γ), (-r, γ)]
  let τ : Leg → Leg := fun a => (a.1, interchangeBlocks a.2)
  have hw : τ ∘ w = (![(0, interchangeBlocks γ), (-r, interchangeBlocks γ)] : Fin 2 → Leg) := by
    funext i
    fin_cases i <;> rfl
  simp only [shiftedQuadraticRow_eq_liftedKernel, ← hw, blockInterchange]
  rw [liftedKernel_map_of_legEval n _ τ (fun a => blockFieldSign a.2) (liftedLegEval_block n)]
  change (∏ _ : Fin 2, blockFieldSign γ) * liftedKernel n w V = _
  simp only [Fin.prod_univ_two, ← pow_two, blockFieldSign_sq, one_mul]
  rfl

private theorem blockInterchange_kineticWord (n : ℕ) (γ : Fin 4) (x e : Position) :
    blockInterchange n (kineticWord n γ x e) = kineticWord n (interchangeBlocks γ) x e := by
  have h : blockInterchangeGen n (symmetricDifference n x e γ) =
      blockFieldSign γ • symmetricDifference n x e (interchangeBlocks γ) := by
    unfold symmetricDifference
    simp only [map_smul, map_sub, blockInterchangeGen_majorana, ← smul_sub]
    rw [smul_comm (1 / 2 : ℂ)]
  simp only [blockInterchange, kineticWord, map_mul, ExteriorAlgebra.map_apply_ι,
    blockInterchangeGen_majorana, h, map_smul]
  rw [smul_mul_smul_comm, ← pow_two, blockFieldSign_sq, one_smul]

private theorem blockInterchange_kineticPotential_of_invariant (n : ℕ) (V : Alg (pairCount n))
    (hV : blockInterchange n V = V) :
    blockInterchange n (kineticPotential n V) = kineticPotential n V := by
  unfold kineticPotential
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_sum]
  refine Fintype.sum_equiv interchangeBlocks _ _ fun γ => ?_
  have h := kinetic_moments_eq_of_interchangeBlocks n V γ (fun r => by
    simpa only [hV] using shiftedQuadraticRow_blockInterchange n V γ r)
  change blockInterchange n
      ((Complex.I * kineticA n V γ) • kineticWord n γ (liftSite x) e₁ +
        (Complex.I * kineticB n V γ) • kineticWord n γ (liftSite x) e₂) =
    (Complex.I * kineticA n V (interchangeBlocks γ)) •
        kineticWord n (interchangeBlocks γ) (liftSite x) e₁ +
      (Complex.I * kineticB n V (interchangeBlocks γ)) •
        kineticWord n (interchangeBlocks γ) (liftSite x) e₂
  simp only [map_add, map_smul, blockInterchange_kineticWord, h.1, h.2]

/-- Each generated potential has the block exchange symmetry (B.2). -/
theorem blockInterchange_finitePotential (n j : ℕ) (v : ℝ) :
    blockInterchange n (finitePotential n v j) = finitePotential n v j := by
  induction j with
  | zero => exact blockInterchange_barePotential n v
  | succ j ih =>
    change blockInterchange n (connectedStep n j (finitePotential n v j)) = _
    let τ : Leg → Leg := fun a => (a.1, interchangeBlocks a.2)
    let s : Leg → ℂ := fun a => blockFieldSign a.2
    apply map_connectedStep_of_fieldSymmetry n j (finitePotential n v j)
      (blockInterchangeGen n) τ s
    · exact fun a => blockInterchangeGen_majorana n a.1 a.2
    · exact fun a => blockInterchangeGen_internal n a.1 a.2
    · intro a b
      rw [show finiteCovariance n j _ (τ a) (τ b) = finiteCovariance n j _ a b from
        finiteCovariance_interchangeBlocks n j _ a b]
      by_cases hab : a.2 = b.2
      · dsimp only [s]
        rw [← hab, ← pow_two, blockFieldSign_sq, one_mul]
      · rw [finiteCovariance, if_neg hab, mul_zero]
    · exact ih
    · exact blockInterchange_kineticPotential_of_invariant n _ ih

/-- The first and second slopes agree across the identical blocks
of every generated finite potential, as required after (B.8). -/
theorem finitePotential_kinetic_moments_interchangeBlocks (n j : ℕ) (v : ℝ) (γ : Fin 4) :
    kineticA n (finitePotential n v j) (interchangeBlocks γ) = kineticA n (finitePotential n v j) γ ∧
      kineticB n (finitePotential n v j) (interchangeBlocks γ) = kineticB n (finitePotential n v j) γ := by
  apply kinetic_moments_eq_of_interchangeBlocks
  intro r
  simpa only [blockInterchange_finitePotential] using
    shiftedQuadraticRow_blockInterchange n (finitePotential n v j) γ r

end TiltedIsing.Impl.Reference.GMT17Native
