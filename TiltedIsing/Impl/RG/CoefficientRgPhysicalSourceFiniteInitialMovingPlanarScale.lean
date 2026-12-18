-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingUniformPiece
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylorWeight

/-! # Degree reserve on the signed one-edge planar series -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The same field-degree reserve multiplies the ordinary marked
terms and the bare singleton. Only the retained exterior generators
are scaled (Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingMarkedPlanarTerm_scale
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ} (site : Fin d → ℤ × ℤ) (U : Finset (Fin (2*d)))
    (i : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput) :
    torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U i =
      (c : ℂ)^U.card * torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E site U i := by
  unfold torusFirstTreesMovingMarkedPlanarTerm
  dsimp only
  rw [movingFirstSourceCombinedCumulant_scale_coordinate]
  rw [← mul_div_assoc, ← mul_assoc, mul_comm _ ((c : ℂ)^U.card), mul_assoc]

/-- Scaling the retained fields gives the exact degree reserve of the
whole interacting-minus-bare derivative at each planar support
(Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingMarkedPlanarDefect_scale_norm
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ) (hc : 0 ≤ c)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ} (site : Fin d → ℤ × ℤ) (U : Finset (Fin (2*d))) :
    let j : FirstTreeInputTupleIndex TorusFirstTreesPlanarInput := ⟨0, fun _ => .inr E⟩
    let f c := torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U
    ‖(∑' i, f c i) - f c j‖ = c^U.card * ‖(∑' i, f 1 i) - f 1 j‖ := by
  intro j f
  have hf (i) : f c i = (c : ℂ)^U.card * f 1 i :=
    torusFirstTrees_movingMarkedPlanarTerm_scale A β ξ K q L M c E site U i
  simp_rw [hf, tsum_mul_left]
  rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc]

end TiltedIsing.Impl.RG
