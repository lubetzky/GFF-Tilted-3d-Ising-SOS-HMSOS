-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialBareTerm
import TiltedIsing.Impl.RG.FirstTreesExternalWords

/-! # Weighted finite-window bound for the original bare source -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The two slow rows pay any finite nonempty bare-source output sum
whose spatial weight is bounded by their product weight
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingMarkedPlanarTerm_singleton_weighted_le
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (E : TorusFirstTreesPlanarSourceEdge) {d : ℕ} (site : Fin d → HexCoord)
    (V : Finset (Finset (Fin (2 * d)))) (hne : ∀ U ∈ V, U.Nonempty)
    (weight : Finset (Fin (2 * d)) → ℝ) (hw : ∀ U, 0 ≤ weight U)
    (rowWeight : Fin 2 → Fin (2 * d) → ℝ) (B : ℝ)
    (hcover : ∀ f : Fin 2 → Fin (2 * d), weight (Finset.univ.image f) ≤
      B * ∏ i, rowWeight i (f i)) :
    let S : Fin 1 → SelectedPatchSupport 1 0 := fun _ => firstSourceFreePatch E.toFirstSourceEdge
    let ext := firstStepFamilyPatchOriginalExternal S K q c site
    let v : Fin 2 → GeneratorSpace d := ![ext (⟨0, 0⟩, true), ext (⟨0, 0⟩, false)]
    (∑ U ∈ V, ‖torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M c E site U
        ⟨0, fun _ => .inr E⟩‖ * weight U) ≤
      ‖rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val‖ *
        (B * ∏ i : Fin 2, ∑ j : Fin (2 * d), ‖v i j‖ * rowWeight i j) := by
  classical
  intro S ext v
  let activity := rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) E.val
  let word := ExteriorAlgebra.ιMulti ℂ 2 v
  have hword : word =
      ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, true)) * ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, false)) := by
    simp [word, v, ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]
  have hsum :
      (∑ U ∈ V, ‖(monomialBasis d).coord U word‖ * weight U) ≤
        ∑ U, ‖(monomialBasis d).coord U word‖ * weight U :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun U _ _ =>
      mul_nonneg (norm_nonneg _) (hw U))
  calc
    _ = ‖activity‖ * ∑ U ∈ V, ‖(monomialBasis d).coord U word‖ * weight U := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro U hU
      rw [torusFirstTrees_movingMarkedPlanarTerm_singleton_nonempty _ _ _ _ _ _ _ _ _ _ _
        (hne U hU)]
      change ‖activity * (monomialBasis d).coord U
        (ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, true)) *
          ExteriorAlgebra.ι ℂ (ext (⟨0, 0⟩, false)))‖ * weight U = _
      rw [hword, norm_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hsum.trans (firstTreeExternalWord_product_bound v weight hw rowWeight B hcover))
      (norm_nonneg _)

end TiltedIsing.Impl.RG
