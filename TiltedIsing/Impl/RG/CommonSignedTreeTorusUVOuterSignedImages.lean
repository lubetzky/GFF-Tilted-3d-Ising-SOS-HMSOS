-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterResidualImages
import Mathlib.Tactic

/-! # Signed first changes with individual images on the outer lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- The first changed selected line carries one nonprincipal image.
Earlier lines use their principal entries; later lines use full
entries. Endpoint factors and the residual integral are unchanged
through this line expansion. -/
@[expose] noncomputable def outerSelectedLineImageRow
    {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q tree.toList.length)
    (sign : ℂ) (endpoint : Fin ne → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ)
    (i : Fin tree.toList.length) (g : ℂ) : ℂ :=
  let line (M : Matrix (Fin q) (Fin q) ℂ) (j : Fin tree.toList.length) :=
    M (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)
  (sign * (∏ v, endpoint v) * outerResidualIntegral tree b w h C *
    (∏ j ∈ Finset.univ.erase i, if j < i then line C₀ j else line C j)) * g

private theorem selectedLineFirstChange_eq_imageRow
    {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (tree : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q tree.toList.length) (sign : ℂ)
    (endpoint principal : Fin ne → ℂ) (C C₀ : Matrix (Fin q) (Fin q) ℂ)
    (i : Fin tree.toList.length) :
    let a := jetKernelOneStepHistoryBlackEmbedding h i
    let d := jetKernelOneStepHistoryWhiteEmbedding h i
    outerBBFFirstChange tree b w h sign endpoint principal C C₀ (.inr (.inl i)) =
      outerSelectedLineImageRow tree b w h sign principal C C₀ i (C a d - C₀ a d) := by
  intro a d
  simp only [outerBBFFirstChange, outerFirstChangedFactor, outerSelectedLineImageRow]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ite_false, ite_true]
  rw [show (∏ j ∈ Finset.univ.erase i, if j < i then
      C₀ (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)
      else if j = i then
        C (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j) -
          C₀ (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)
      else C (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)) =
    ∏ j ∈ Finset.univ.erase i, if j < i then
      C₀ (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j)
      else C (jetKernelOneStepHistoryBlackEmbedding h j) (jetKernelOneStepHistoryWhiteEmbedding h j) from
    Finset.prod_congr rfl (fun j hj => by simp only [ite_eq_right (Finset.ne_of_mem_erase hj)])]
  dsimp only [a, d]
  ring

/-- On any compatible common lift, the signed fixed-history difference
is exactly the sum of its endpoint changes, the nonprincipal images
of its distinguished tree lines, and the nonprincipal images inside
its distinguished residual cofactors. Each image fibre is absolutely
summable. The formula keeps the original history sign, carries the
sign through the actual fast covariance, and requires no nonzero minor.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterBBF_sub_eq_sum_signedImages
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {V : Type*} [Fintype V] [LinearOrder V] {q ne : ℕ}
    (tree : Finset (ForestPair V)) (htree : tree ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q tree.toList.length)
    (l r : Fin q → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (left right : Fin q → HexCoord)
    (hl : ∀ i, (left i : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (l i))
    (hr : ∀ j, (right j : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (r j))
    (sign : ℂ) (endpoint principal : Fin ne → ℂ) :
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      witnessMovingPhysicalSiteCovariance T S.family S.member y (l i) (r j)
    let C₀ : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      physicalTorusOuterFastImage S (left i) (right j) 0
    let Γ := torusFirstStepModePeriodLattice T
    let Z := {γ : Γ // γ ≠ 0}
    let d := q - tree.toList.length
    let edge (i : Fin tree.toList.length) (γ : Z) :=
      outerSelectedLineImageRow tree b w h sign principal C C₀ i
        (physicalTorusOuterFastImage S (left (jetKernelOneStepHistoryBlackEmbedding h i))
          (right (jetKernelOneStepHistoryWhiteEmbedding h i)) γ.val)
    let residual (j : Fin d) (a : Fin d × Z) :=
      (sign * (∏ v, principal v) * contractionCovarianceProduct C₀ h) *
        (physicalTorusOuterFastImage S (left (contractionResidualBlack h a.1))
            (right (contractionResidualWhite h j)) a.2.val *
          shellResidualMarkedColumn tree b w h C C₀ j (Pi.single a.1 1))
    (∀ i, Summable (fun γ => ‖edge i γ‖)) ∧
    (∀ j, Summable (fun a => ‖residual j a‖)) ∧
    outerBBFProduct tree b w h sign endpoint C - outerBBFProduct tree b w h sign principal C₀ =
      (∑ i, outerBBFFirstChange tree b w h sign endpoint principal C C₀ (.inl i)) +
      (∑ i, ∑' γ, edge i γ) + ∑ j, ∑' a, residual j a := by
  intro C C₀ Γ Z d edge residual
  have hedge (i : Fin tree.toList.length) : Summable (fun γ => ‖edge i γ‖) ∧
      HasSum (edge i) (outerBBFFirstChange tree b w h sign endpoint principal C C₀ (.inr (.inl i))) := by
    let a := jetKernelOneStepHistoryBlackEmbedding h i
    let u := jetKernelOneStepHistoryWhiteEmbedding h i
    let f := physicalTorusOuterFastImage S (left a) (right u)
    have hF := physicalTorusOuterFastImage_hasSum S (l a) (r u) (left a) (right u) (hl a) (hr u)
    let c := outerSelectedLineImageRow tree b w h sign principal C C₀ i 1
    have hc (g : ℂ) : outerSelectedLineImageRow tree b w h sign principal C C₀ i g = c * g := by
      simp only [outerSelectedLineImageRow, mul_one, c]
    have he (γ : Z) : edge i γ = c * f γ.val := hc _
    have hi : Function.Injective (Subtype.val : Z → Γ) := Subtype.val_injective
    have ha : Summable (fun γ : Z => ‖f γ.val‖) := hF.1.comp_injective hi
    have hf : HasSum (fun γ : Z => f γ.val) (C a u - C₀ a u) := by
      convert ha.of_norm.hasSum using 1
      have hs := hF.2.summable.tsum_eq_add_tsum_ite 0
      rw [hF.2.tsum_eq] at hs
      symm
      refine (tsum_subtype {γ : Γ | γ ≠ 0} f).trans ?_
      have hind (γ : Γ) : Set.indicator {γ : Γ | γ ≠ 0} f γ =
          if γ = 0 then 0 else f γ := by
        by_cases hz : γ = 0 <;> simp [Set.indicator, hz]
      rw [tsum_congr hind]
      exact (eq_sub_iff_add_eq').mpr hs.symm
    rw [show edge i = _ from funext he]
    refine ⟨by simpa only [norm_mul] using ha.mul_left ‖c‖, ?_⟩
    rw [selectedLineFirstChange_eq_imageRow, hc]
    exact hf.mul_left c
  have hres (j : Fin d) : Summable (fun a => ‖residual j a‖) ∧
      HasSum (residual j) (outerBBFFirstChange tree b w h sign endpoint principal C C₀ (.inr (.inr j))) := by
    have h0 := physicalTorusOuterResidualColumn_hasSum_nonprincipal S tree htree b w h
      l r left right hl hr 1 j
    simp only [one_mul] at h0
    refine ⟨?_, h0.2.mul_left _⟩
    simpa only [residual, norm_mul] using h0.1.mul_left
      ‖sign * (∏ v, principal v) * contractionCovarianceProduct C₀ h‖
  refine ⟨fun i => (hedge i).1, fun j => (hres j).1, ?_⟩
  rw [outerBBFProduct_sub_eq_sum_firstChanges tree htree, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [fun i => (hedge i).2.tsum_eq, fun j => (hres j).2.tsum_eq]
  rw [add_assoc]

end TiltedIsing.Impl.RG.Packet3

