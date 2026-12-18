-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSupportSeries
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSupportTransport
public import TiltedIsing.Impl.RG.FirstTreesPatternRooting
import TiltedIsing.Impl.RG.FirstTreesPatternFubini
import Mathlib.Tactic

/-! # Root marks and the top-shell insertion factorial

The readout fixes the first position but lets its color vary over the
four native fields. Rooting the symmetric complete tree sum at an
input vertex pays the conversion from the insertion factorial to the
rooted factorial.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical TiltedIsing.Impl.RG
open scoped ENNReal

/-- The four possible colors of the root at the origin. -/
noncomputable def planeTopOriginMark (S : Finset Leg) : ℝ≥0∞ :=
  ∑ γ : Fin 4, if (0, γ) ∈ S then 1 else 0

/-- The geometric support-order estimate applies to the complete
tree sum over ordered bare words with the origin marked anywhere. -/
theorem planeTopBareVertex_tree_originMass_eq (a R : ℝ) (p : ℕ)
    (M : Position → ℝ) (s : ℕ) :
    let k := fun x y : Leg => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1))
    (∑' V : Fin (s + 1) → PlaneTopBareVertex,
      firstTreePatternTupleWeight planeTopBareVertexSupport (planeTopBareVertexMass a R p) k V *
        ∑ i, planeTopOriginMark (planeTopBareVertexSupport (V i))) /
          ((s + 1).factorial : ℝ≥0∞) =
      ∑ γ : Fin 4, planeTopRootedSupportOrder a R p M (0, γ) s := by
  intro k
  have hk (x y : Leg) : k x y = k y x := by
    dsimp only [k]; rw [add_comm]
  refine (firstTreePatternMarkedInput_factorial (r := s) planeTopBareVertexSupport
    (planeTopBareVertexMass a R p) k hk (planeTopOriginMark ∘ planeTopBareVertexSupport)).trans ?_
  simp only [Function.comp_apply, planeTopOriginMark, Finset.mul_sum, div_eq_mul_inv]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro γ _
  rw [planeTopRootedSupportOrder, div_eq_mul_inv]
  congr 1
  simp only [firstTreePatternTupleWeight, Finset.sum_mul]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable), tsum_fintype]
  apply Finset.sum_congr rfl
  intro T _
  refine (tsum_congr fun V => ?_).trans
    (firstTreePatternParentTerm_tsum (firstTreeLabelledParent T) planeTopBareVertexSupport
      (planeTopBareVertexMass a R p) k (0, γ))
  unfold firstTreePatternUnrootedTerm firstTreePatternParentTerm
  split_ifs <;> simp

end TiltedIsing.Impl.Reference.GMT17Native
