-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageProjectedExternal
public import TiltedIsing.Impl.RG.TorusFirstStepImageTreeMinor
import Mathlib.Tactic

/-! # Joint images of the tree lines and external lines of projected patches

The lifted contraction tree of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] carries one period image per
tree line and one per external line. For the projected canonical patches of the
regular class, with images centred at a lift `z` of the inputs and lifts `o` of
the output generators, this file expands the product of the selected tree lines
and the product of the assigned external lines into absolutely summable series
over the joint image carrier (`torusFirstStep_projectedLines_hasSum`). These are
the hypotheses `hfast`, `hext` and `hline` of
`torusFirstStep_bbfCoordinateSummand_hasSum_of_jointImages`, with unit weights;
the tree product is in the selected-line form of
`torusFirstStep_contractionCovarianceProduct_eq_selectedLines`.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The image of one selected fast line of the projected canonical patches,
centred at the lift `z`: the line from the black column `b` to the white row `a`. -/
@[expose] noncomputable def torusFirstStepProjectedFastImage
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    (a b : Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (γ : torusFirstStepModePeriodLattice T) : ℂ :=
  let n v := (firstTreeCanonicalInputData L M (p v)).1
  let i := firstTreePatchEnum n a
  let j := firstTreePatchEnum n b
  let S'' v := ((firstTreeCanonicalInputData L M (p v)).2.2).translate (z v).val
  let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
  ∑ l, K j.1 l j.2 * torusFirstStepFastPairImage T D y ((S'' j.1).black l)
    ((S'' i.1).white i.2) γ

/-- Absolute summability of a product over a product carrier. -/
theorem summable_norm_mul_prod_of_summable_norm {A B : Type*} (f : A → ℂ) (g : B → ℂ)
    (hf : Summable (fun a => ‖f a‖)) (hg : Summable (fun b => ‖g b‖)) :
    Summable (fun x : A × B => ‖f x.1 * g x.2‖) := by
  let x : A → ℝ := fun a => ‖f a‖
  let w : B → ℝ := fun b => ‖g b‖
  have h : Summable (fun p : A × B => x p.1 * w p.2) := by
    apply (summable_prod_of_nonneg (f := fun p : A × B => x p.1 * w p.2)
      (fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
    refine ⟨fun a => hg.mul_left (x a), ?_⟩
    simp only [tsum_mul_left]
    exact hf.mul_right (∑' b, w b)
  simpa only [norm_mul] using h

/-- **The joint line images.** On the regular class, for lifts `z` of the inputs,
selected fast lines `(rowL l, colL l)` and external lines from the slots `slot j`
to the output generators `gen j` with lifts `o j`, the products of the line
images over the joint carrier `(Fin m → Γ) × (Fin t → Γ)` are absolutely summable
and sum to the product of the selected torus covariance entries times the
product of the transformed torus external entries. -/
theorem torusFirstStep_projectedLines_hasSum {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (z : Fin (r + 1) → rgPeriodLattice T.basis)
    {m t : ℕ}
    (rowL colL : Fin m → Fin (Fintype.card (Σ v, Fin ((firstTreeCanonicalInputData L M (p v)).1))))
    (slot : Fin t → FirstTreePatchLabel (fun v => (firstTreeCanonicalInputData L M (p v)).1))
    (gen : Fin t → Fin (2 * d)) (o : Fin t → HexVertex)
    (ho : ∀ j, quotientHex (rgPeriodLattice T.basis) (o j) = out (gen j)) :
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesSelectedCovariance K (torusFirstTreesPhysicalPatchCovariance ST D.cutoff y)
    let e := torusFirstTreesTransformExternal K
      (torusFirstTreesPhysicalExternalVector ST D y rB rW out)
    let Γm := torusFirstStepModePeriodLattice T
    let fast (γ : Fin m → Γm) := ∏ l, torusFirstStepProjectedFastImage T L M D y p hi z
      (rowL l) (colL l) (γ l)
    let ext (β : Fin t → Γm) := ∏ j,
      torusFirstStepProjectedExternalImage T L M D y rB rW p hi z (slot j) (o j) (β j)
    Summable (fun γ => ‖fast γ‖) ∧ HasSum fast (∏ l, C (rowL l) (colL l)) ∧
      Summable (fun β => ‖ext β‖) ∧ HasSum ext (∏ j, e (slot j) (gen j)) ∧
      Summable (fun x : (Fin m → Γm) × (Fin t → Γm) => ‖fast x.1 * ext x.2‖) := by
  intro ST K C e Γm fast ext
  have hF (l : Fin m) :
      Summable (fun γ => ‖torusFirstStepProjectedFastImage T L M D y p hi z (rowL l) (colL l) γ‖) ∧
      HasSum (torusFirstStepProjectedFastImage T L M D y p hi z (rowL l) (colL l))
        (C (rowL l) (colL l)) := by
    have h := torusFirstStep_projectedSelectedFast_images_of_small F T hT L M D y
      hy0 hy1 hy2 p hi hsmall z (rowL l) (colL l)
    dsimp only at h
    unfold torusFirstStepProjectedFastImage
    exact ⟨h.1, h.2.1⟩
  have hE (j : Fin t) :
      Summable (fun β =>
        ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi z (slot j) (o j) β‖) ∧
      HasSum (torusFirstStepProjectedExternalImage T L M D y rB rW p hi z (slot j) (o j))
        (e (slot j) (gen j)) := by
    have h := torusFirstStep_projectedExternal_images T L M D y rB rW out p hi z
      (slot j) (gen j) (o j) (ho j)
    dsimp only at h
    exact h
  have hfs : Summable (fun γ => ‖fast γ‖) := by
    simp only [fast, norm_prod]
    exact (jetKernelOneStep_fintype_product_rows
      (fun l γ => ‖torusFirstStepProjectedFastImage T L M D y p hi z (rowL l) (colL l) γ‖)
      (fun l => ∑' γ, ‖torusFirstStepProjectedFastImage T L M D y p hi z (rowL l) (colL l) γ‖)
      (fun _ _ => norm_nonneg _) (fun l => (hF l).1) (fun _ => le_rfl)).1
  have hes : Summable (fun β => ‖ext β‖) := by
    simp only [ext, norm_prod]
    exact (jetKernelOneStep_fintype_product_rows
      (fun j β => ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi z (slot j) (o j) β‖)
      (fun j => ∑' β,
        ‖torusFirstStepProjectedExternalImage T L M D y rB rW p hi z (slot j) (o j) β‖)
      (fun _ _ => norm_nonneg _) (fun j => (hE j).1) (fun _ => le_rfl)).1
  refine ⟨hfs, ?_, hes, ?_, ?_⟩
  · exact jetWick_split_product_hasSum
      (fun l γ => torusFirstStepProjectedFastImage T L M D y p hi z (rowL l) (colL l) γ)
      (fun l => C (rowL l) (colL l)) (fun l => (hF l).1) (fun l => (hF l).2)
  · exact jetWick_split_product_hasSum
      (fun j β => torusFirstStepProjectedExternalImage T L M D y rB rW p hi z (slot j) (o j) β)
      (fun j => e (slot j) (gen j)) (fun j => (hE j).1) (fun j => (hE j).2)
  · exact summable_norm_mul_prod_of_summable_norm fast ext hfs hes

end TiltedIsing.Impl.RG
