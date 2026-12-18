-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.RouteBReferenceRelativeFourier
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BilinearSector

/-! # The neutral character at the rooted matching offsets -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Under neutral source momenta the offset of the first source from
its field pivot cancels out of the product of characters. Each source
keeps the relative center of its allocated child. -/
theorem packet9RouteB_relativeSourcePhase_eq_centerOffsets
    {r N m : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (m+1) → Fin r)
    (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) A pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0})
    (η : Fin (m+1) → ReferenceSamplingPlane) (hη : ∑ l, η l = 0) :
    let e := ((item5PinnedBranchEquiv A pivot owner 0).symm (z,x)).2.val
    let coord := (finTwoArrowEquiv ℤ).symm
    (∏ l, Complex.exp (referenceLatticeFourierPairing (η l) (coord (selectedPatchFourierCoord (e l).1)))) =
      ∏ l, Complex.exp (referenceLatticeFourierPairing (η l)
        (coord (x.val (owner l)) + coord (anchor (item5BranchSourceOffsets z l)))) := by
  intro e coord
  let shift := coord (-anchor (item5BranchSourceOffsets z 0))
  have hPos (l : Fin (m+1)) :
      coord (selectedPatchFourierCoord (e l).1) =
        (coord (x.val (owner l)) + coord (anchor (item5BranchSourceOffsets z l))) + shift := by
    rw [← physicalT2_anchor_coord, show e l =
      item5TranslateSource (item5BranchAbsolutePivot 0 z x (owner l)) (item5BranchSourceOffsets z l)
      from item5PinnedBranchEquiv_symm_source A pivot owner 0 z x l]
    rw [show anchor (item5TranslateSource (item5BranchAbsolutePivot 0 z x (owner l))
      (item5BranchSourceOffsets z l)) =
      anchor (item5BranchSourceOffsets z l) + item5BranchAbsolutePivot 0 z x (owner l)
      from item5SourceAt_anchor _ _]
    funext i
    fin_cases i <;> simp [coord, shift, item5BranchAbsolutePivot, finTwoArrowEquiv] <;> abel
  simp_rw [hPos, map_add, Complex.exp_add, Finset.prod_mul_distrib]
  have hSum : (∑ l, referenceLatticeFourierPairing (η l) shift) = 0 := by
    let ev : ((Fin 2 → ℤ) →+ ℂ) →+ ℂ :=
      { toFun := fun f => f shift, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change (∑ l, (ev.comp referenceLatticeFourierPairing) (η l)) = 0
    rw [← map_sum, hη, map_zero]
  have hProduct : (∏ l, Complex.exp (referenceLatticeFourierPairing (η l) shift)) = 1 := by
    rw [← Complex.exp_sum, hSum, Complex.exp_zero]
  rw [hProduct, mul_one]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
