-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
public import TiltedIsing.Impl.RG.FirstTreesOutputWindows
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTranslation
import TiltedIsing.Impl.RG.FirstTreesExteriorRestriction

/-! # Window independence of the planar marked coefficient -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann

/-- Extending an ordered window on the plane preserves the exact
one-edge marked term, including the free singleton and the original
logarithmic factorial (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingMarkedPlanarTerm_extend
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) (sites : ℕ ≃ HexCoord) {m n : ℕ} (h : m ≤ n)
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites m)
    (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :
    torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E
      (firstTreeWindowSite sites m) (firstTreeWindowLabels sites m S) i =
    torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E
      (firstTreeWindowSite sites n) (firstTreeWindowLabels sites n S) i := by
  let f : Fin m → Fin n := Fin.castLE h
  let p j := (i.2 j).combined false
  let a j := (i.2 j).bareCoefficient A β ξ *
    ∏ e ∈ (i.2 j).edges, rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) e
  let U := firstTreeWindowLabels sites m S
  have hsite : firstTreeWindowSite sites n ∘ f = firstTreeWindowSite sites m := by
    funext j
    rfl
  have hf : StrictMono f := fun _ _ hj => hj
  have he := firstTreeOrderedRestriction_coordinate
    (OrderEmbedding.ofStrictMono (firstTreeOutputIndex f)
      (firstTreeOutputIndex_strictMono f hf)) U
    (movingFirstSourceCombinedCumulant L M K q c (firstTreeWindowSite sites n) p a)
  change (monomialBasis m).coord U (ExteriorAlgebra.map (firstTreeOutputRestriction f)
      (movingFirstSourceCombinedCumulant L M K q c (firstTreeWindowSite sites n) p a)) =
    (monomialBasis n).coord (U.image (firstTreeOutputIndex f))
      (movingFirstSourceCombinedCumulant L M K q c (firstTreeWindowSite sites n) p a) at he
  rw [movingFirstSourceCombinedCumulant_restrict, hsite] at he
  have hlabel : U.image (firstTreeOutputIndex f) = firstTreeWindowLabels sites n S :=
    firstTreeWindowLabels_extend sites h S hS
  rw [hlabel] at he
  unfold torusFirstTreesMovingMarkedPlanarTerm
  dsimp only
  rw [show (monomialBasis m).coord (firstTreeWindowLabels sites m S)
      (movingFirstSourceCombinedCumulant L M K q c (firstTreeWindowSite sites m) p a) = _ from he]

end TiltedIsing.Impl.RG
