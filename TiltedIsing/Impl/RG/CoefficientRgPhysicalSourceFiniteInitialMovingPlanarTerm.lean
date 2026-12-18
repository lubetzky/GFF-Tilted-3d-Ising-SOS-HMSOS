-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarMark

/-! # The planar term of the moving derivative retains the physical source labels -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann

/-- Summing the original thin/fat source labels at each eligible slot,
then summing the eligible slots, gives exactly the planar marked term
used in the finite-to-bulk comparison (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstTrees_movingMarkedPlanarTerm_eq_sum_labels
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ}
    (site : Fin d → HexCoord) (U : Finset (Fin (2*d)))
    (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :
    let x j := ((i.2 j).combined false).map Prod.fst id
    let B j := MovingSourceVertexLabels (x j)
    let input (b : ∀ j, B j) j := movingSourceLabelInput (x j) (movingSourceVertexLabel (x j) (b j))
    let active : Finset (Fin (i.1+1)) := Finset.univ.filter fun v =>
      E.val ∈ (i.2 v).edges ∧ ∀ j ≠ v, (i.2 j).isLeft
    (∑ v ∈ active, ∑ b : ∀ j, B j,
      (∏ j, movingSourceMarkedSlotCoefficient Q K.weights E.toFirstSourceEdge
        (decide (j = v)) (x j) (b j)) *
        (monomialBasis d).coord U (movingFirstSourceUnitTerm L M K q site ⟨i.1, input b⟩)) =
      torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E site U i := by
  intro x B input active
  let a j := (i.2 j).bareCoefficient A β ξ *
    ∏ f ∈ (i.2 j).edges, rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) f
  let z := (monomialBasis d).coord U (movingFirstSourceCombinedCumulant L M K q 1 site
    (fun j => (i.2 j).combined false) a)
  calc
    _ = ∑ _v ∈ active, z / ((i.1+1).factorial : ℂ) := by
      apply Finset.sum_congr rfl
      intro v hv
      have hact := (Finset.mem_filter.mp hv).2
      exact movingFirstSourceMarkedTuple_sum_planar_of_active Q K q L M site U i.2 E v hact.1 hact.2
    _ = torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E site U i := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      rfl

end TiltedIsing.Impl.RG
