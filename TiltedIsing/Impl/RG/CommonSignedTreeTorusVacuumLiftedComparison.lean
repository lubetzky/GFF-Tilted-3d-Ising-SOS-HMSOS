-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumLiftedResidual
import Mathlib.Tactic

/-! # Signed vacuum comparison on the common lifted history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The sampled residual cofactor is compared on the lift of the selected
tree. Each row keeps either a changed endpoint, a changed selected line,
or a nonprincipal image of a single residual entry. The tree order and
the residual cofactor's column order remain the original ones. -/
@[expose] noncomputable def vacuumLiftedFirstChange
    {Γ : Type*} [AddCommGroup Γ]
    {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ}
    (S : Finset (ForestPair V)) (b w : Fin q → V)
    (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint principal : Fin k → ℂ) (line₀ : Fin S.toList.length → ℂ)
    (C : Matrix (Fin q) (Fin q) ℂ) (image : Fin q → Fin q → Γ → ℂ)
    (shift : V → Γ) :
    (Fin k ⊕ Fin S.toList.length ⊕
      ((Fin (q - S.toList.length) × Fin (q - S.toList.length)) × {γ : Γ // γ ≠ 0})) → ℂ :=
  let L : Matrix (Fin q) (Fin q) ℂ := fun i j => image i j (shift (b i) - shift (w j))
  let line (l : Fin S.toList.length) :=
    L (jetKernelOneStepHistoryBlackEmbedding h l) (jetKernelOneStepHistoryWhiteEmbedding h l)
  fun
  | .inl i =>
      sign * outerFirstChangedFactor endpoint principal i *
        (∏ l, line l) * outerResidualIntegral S b w h C
  | .inr (.inl l) =>
      sign * (∏ i, principal i) * outerFirstChangedFactor line line₀ l *
        outerResidualIntegral S b w h C
  | .inr (.inr ((i,j),γ)) =>
      (sign * (∏ t, principal t) * ∏ l, line₀ l) *
        vacuumResidualImageRow S b w h C image shift i j γ

/-- The signed first changes on one common lift reconstruct the full
difference. The scaled or restricted selected lines may be compared
separately from the residual line images, for example on a short-lift class.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem vacuumLiftedFirstChange_hasSum_of_images
    {Γ : Type*} [AddCommGroup Γ]
    {V : Type*} [Fintype V] [LinearOrder V] {q k : ℕ}
    (S : Finset (ForestPair V)) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → V) (h : ContractionHistory q S.toList.length) (sign : ℂ)
    (endpoint principal : Fin k → ℂ) (line₀ : Fin S.toList.length → ℂ)
    (C : Matrix (Fin q) (Fin q) ℂ) (image : Fin q → Fin q → Γ → ℂ)
    (habs : ∀ i j, Summable (fun γ => ‖image i j γ‖))
    (himage : ∀ i j, HasSum (image i j) (C i j))
    (shift : V → Γ) :
    let L : Matrix (Fin q) (Fin q) ℂ := fun i j => image i j (shift (b i) - shift (w j))
    let full := sign * (∏ i, endpoint i) * contractionCovarianceProduct L h *
      outerResidualIntegral S b w h C
    let planar := sign * (∏ i, principal i) * (∏ l, line₀ l) * outerResidualIntegral S b w h L
    let row := vacuumLiftedFirstChange S b w h sign endpoint principal line₀ C image shift
    Summable (fun i => ‖row i‖) ∧ HasSum row (full - planar) := by
  intro L full planar row
  let D := Fin (q - S.toList.length)
  let Z := {γ : Γ // γ ≠ 0}
  let K := sign * (∏ i, principal i) * ∏ l, line₀ l
  let res (u : D × Z) (j : D) := K * vacuumResidualImageRow S b w h C image shift u.1 j u.2
  have hr (j : D) :
      Summable (fun u => ‖res u j‖) ∧
        HasSum (fun u => res u j) (K * shellResidualColumnIntegral S b w h C L j) := by
    have H := vacuumResidualImageRow_hasSum_of_images S hS b w h C image habs himage shift j
    refine ⟨?_, H.2.mul_left K⟩
    simpa only [res, norm_mul] using H.1.mul_left ‖K‖
  let e : ((D × D) × Z) ≃ (D × (D × Z)) :=
    (Equiv.prodCongr (Equiv.prodComm D D) (Equiv.refl Z)).trans (Equiv.prodAssoc D D Z)
  have he (u : (D × D) × Z) : row (.inr (.inr u)) = res (e u).2 (e u).1 := rfl
  have hs : Summable (fun u : (D × D) × Z => ‖row (.inr (.inr u))‖) := by
    simp_rw [he]
    have hn : Summable (fun x : D × (D × Z) => ‖res x.2 x.1‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun j => (hr j).1, Summable.of_finite⟩
    exact hn.comp_injective e.injective
  have hs₂ : Summable (fun i => ‖row (.inr i)‖) :=
    Summable.sum _ Summable.of_finite hs
  have hRow : Summable (fun i => ‖row i‖) := Summable.sum _ Summable.of_finite hs₂
  refine ⟨hRow, hRow.of_norm.hasSum_iff.mpr ?_⟩
  rw [Summable.tsum_sum (f := row) Summable.of_finite hs₂.of_norm,
    Summable.tsum_sum (f := fun i => row (.inr i)) Summable.of_finite hs.of_norm,
    tsum_fintype, tsum_fintype]
  have ht : (∑' u : (D × D) × Z, row (.inr (.inr u))) =
      K * (outerResidualIntegral S b w h C - outerResidualIntegral S b w h L) := by
    simp_rw [he]
    rw [e.tsum_eq (fun x : D × (D × Z) => res x.2 x.1)]
    have hz : Summable (fun u : D × (D × Z) => ‖res u.2 u.1‖) :=
      (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
        ⟨fun j => (hr j).1, Summable.of_finite⟩
    rw [hz.of_norm.tsum_prod, tsum_fintype]
    simp_rw [fun j => (hr j).2.tsum_eq, ← Finset.mul_sum]
    congr 1
    exact (wickResidualIntegral_sub_eq_sum_columnIntegrals S hS b w h C L).symm
  rw [ht]
  let line (l : Fin S.toList.length) :=
    L (jetKernelOneStepHistoryBlackEmbedding h l) (jetKernelOneStepHistoryWhiteEmbedding h l)
  change
    (∑ i, sign * outerFirstChangedFactor endpoint principal i * (∏ l, line l) *
      outerResidualIntegral S b w h C) +
      ((∑ l, sign * (∏ i, principal i) * outerFirstChangedFactor line line₀ l *
        outerResidualIntegral S b w h C) + K *
        (outerResidualIntegral S b w h C - outerResidualIntegral S b w h L)) = full - planar
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  have he := product_sub_product_first endpoint principal
  change _ = ∑ i, outerFirstChangedFactor endpoint principal i at he
  have hl := product_sub_product_first line line₀
  change _ = ∑ i, outerFirstChangedFactor line line₀ i at hl
  rw [← he, ← hl]
  have hline : contractionCovarianceProduct L h = ∏ l, line l :=
    torusFirstStep_contractionCovarianceProduct_eq_selectedLines L h
  simp only [full, planar, K, hline]
  ring

/-- Sum the first changes only after reindexing all selected tree images.
The common lift of source zero, the relative source images, the full
endpoint translations, and the marked residual entry all occur in the
summation carrier. Absolute mass of the complete comparison is the
remaining analytic input to this signed identity. -/
theorem vacuumLiftedComparison_hasSum_of_mass
    {Γ : Type*} [AddCommGroup Γ] {r m q : ℕ}
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (b w : Fin q → Fin (r + 1)) (h : ContractionHistory q S.toList.length)
    (hc : ContractionHistoryCompatible S.toList b w h)
    (owner : Fin (m + 1) → Fin (r + 1)) (offset : Fin (m + 1) → Γ)
    (sign : ℂ) (endpoint : Fin (r + 1) → ℂ)
    (principal : VacuumSourceLifts Γ owner offset → Fin (r + 1) → ℂ)
    (line₀ : VacuumSourceLifts Γ owner offset → Fin S.toList.length → ℂ)
    (C : Matrix (Fin q) (Fin q) ℂ) (image : Fin q → Fin q → Γ → ℂ)
    (habs : ∀ i j, Summable (fun γ => ‖image i j γ‖))
    (himage : ∀ i j, HasSum (image i j) (C i j)) :
    let U := VacuumSourceLifts Γ owner offset
    let J := Fin (r + 1) ⊕ Fin S.toList.length ⊕
      ((Fin (q - S.toList.length) × Fin (q - S.toList.length)) × {γ : Γ // γ ≠ 0})
    let row (i : U × J) :=
      vacuumLiftedFirstChange S b w h sign endpoint (principal i.1) (line₀ i.1) C image i.1.val.1 i.2
    let L (u : U) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => image i j (u.val.1 (b i) - u.val.1 (w j))
    let planar (u : U) :=
      sign * (∏ i, principal u i) * (∏ j, line₀ u j) * outerResidualIntegral S b w h (L u)
    Summable (fun i => ‖row i‖) →
    Summable (fun u => ‖planar u‖) ∧
      HasSum row (outerBBFProduct S b w h sign endpoint C - ∑' u, planar u) := by
  intro U J row L planar hrow
  let A := sign * (∏ i, endpoint i)
  let I := outerResidualIntegral S b w h C
  let full (u : U) := A * contractionCovarianceProduct (L u) h * I
  let difference (u : U) := ∑' j, row (u,j)
  have hline := vacuumSourceLift_product_hasSum_of_images S hS b w h hc owner offset image C habs himage
  have hfullMass : Summable (fun u => ‖full u‖) := by
    simp only [full, norm_mul]
    exact (hline.1.mul_left ‖A‖).mul_right ‖I‖
  have hfull : HasSum full (outerBBFProduct S b w h sign endpoint C) :=
    (hline.2.mul_left A).mul_right I
  have hfibre (u : U) : difference u = full u - planar u :=
    (vacuumLiftedFirstChange_hasSum_of_images S hS b w h sign endpoint (principal u)
      (line₀ u) C image habs himage u.val.1).2.tsum_eq
  obtain ⟨hloc, htotal⟩ :=
    (summable_prod_of_nonneg (fun i => norm_nonneg (row i))).mp hrow
  have hDiffMass : Summable (fun u => ‖difference u‖) := by
    apply htotal.of_nonneg_of_le (fun _ => norm_nonneg _)
    exact fun u => norm_tsum_le_tsum_norm (hloc u)
  have hplanar' (u : U) : planar u = full u - difference u := by
    rw [hfibre, sub_sub_cancel]
  have hplanarMass : Summable (fun u => ‖planar u‖) := by
    apply (hfullMass.add hDiffMass).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro u
    rw [hplanar']
    exact norm_sub_le _ _
  refine ⟨hplanarMass, hrow.of_norm.hasSum_iff.mpr ?_⟩
  rw [hrow.of_norm.tsum_prod]
  change (∑' u, difference u) = _
  simp_rw [hfibre]
  rw [hfull.summable.tsum_sub hplanarMass.of_norm, hfull.tsum_eq]

end TiltedIsing.Impl.RG.Packet3

