-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRootedComparison
import TiltedIsing.Impl.RG.FirstTreesExternalWords

/-! # Retained support of the grouped shell difference

The signed comparison has no external generator outside the union
of its input supports. In a pinned norm this charges an output pin
to one of the incoming endpoints.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster

/-- A coordinate of the signed tuple comparison vanishes if it
contains a generator absent from all the incoming supports. -/
theorem coord_taylorTupleLiftDefect_eq_zero_of_not_subset
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ) {r : ℕ}
    (U : Fin (r+1) → Finset (Fin (2*taylorJetDim N))) (heven : ∀ i, Even (U i).card)
    (anchor : Fin (r+1) → ℝ × ℝ) (S : Finset (Fin (2*taylorJetDim N)))
    (hS : ¬ S ⊆ Finset.univ.biUnion U) :
    (monomialBasis (taylorJetDim N)).coord S
      (P.taylorTupleLiftDefect c0 L N k z U anchor) = 0 := by
  classical
  rw [taylorTupleLiftDefect, gaussianCovarianceJointCumulant_taylorTuple_sub_eq_liftDefect
    P c0 L N k z U heven anchor, map_sum]
  refine Finset.sum_eq_zero fun E _ => ?_
  let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
  let f := tupleGen U ∘ firstTreeRoleExternalSlot role E.property
  have hsub : Finset.univ.image f ⊆ Finset.univ.biUnion U := by
    intro g hg
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, tupleGen_mem U _⟩
  have hne : S ≠ Finset.univ.image f := fun he => hS (he ▸ hsub)
  have hz : (monomialBasis (taylorJetDim N)).coord S
      (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
        (fun i => Pi.single (f i) 1)) = 0 := by
    have h := firstTreeExternalBasisWord_coord_norm f S
    rw [ite_eq_right hne] at h
    simpa only [Function.comp_def, Pi.basisFun_apply] using (norm_le_zero_iff.mp h)
  rw [balancedWickSum, map_smul]
  change _ • (monomialBasis (taylorJetDim N)).coord S
    (ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
      (fun i => Pi.single (f i) 1)) = 0
  rw [hz, smul_zero]

end TiltedIsing.Impl.Reference.GMT20Parameters
