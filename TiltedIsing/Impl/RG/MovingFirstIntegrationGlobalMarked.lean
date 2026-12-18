-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationOutputWindows
public import TiltedIsing.Impl.RG.FirstTreesGlobalMarked
import Mathlib.Tactic

/-! # Global marked norms of the moving first step

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`].
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge
variable {ι : Type*} {C : FirstStepFamilyConstants}

theorem firstStepFamilySourceGlobalCoefficient_finite_marked_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (a : ℝ)
    (A : Finset (Finset FieldOccurrence)) (root : Fin (2*n))
    (hA : ∀ S ∈ A, FirstTreePhysicalSupport S → S ⊆ firstTreeWindowSupport sites n) :
    (∑ S ∈ A, if firstTreeWindowOutput sites n root ∈ S then ENNReal.ofReal
      (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S‖ *
        Real.exp (a*anchoredTreeLength S)) else 0) ≤
      firstTreeMarkedPolynomialNorm
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (firstTreeWindowSite sites n) i)
        (firstTreeWindowOutput sites n) a root := by
  let B := A.filter FirstTreePhysicalSupport
  let localTerm := fun U : Finset (Fin (2*n)) => ENNReal.ofReal
    (if root ∈ U then
      ‖(monomialBasis n).coord U
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (firstTreeWindowSite sites n) i)‖ *
        Real.exp (a*anchoredTreeLength (U.image (firstTreeWindowOutput sites n))) else 0)
  have hB (S : Finset FieldOccurrence) (hS : S ∈ B) : S ⊆ firstTreeWindowSupport sites n :=
    hA S (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2
  have hinj : Set.InjOn (firstTreeWindowLabels sites n) (↑B : Set (Finset FieldOccurrence)) := by
    intro S hS V hV he
    have hs := firstTreeWindowLabels_image sites n S (hB S hS)
    have hv := firstTreeWindowLabels_image sites n V (hB V hV)
    rw [he] at hs
    exact hs.symm.trans hv
  calc
    _ = ∑ S ∈ B, if firstTreeWindowOutput sites n root ∈ S then ENNReal.ofReal
        (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S‖ *
          Real.exp (a*anchoredTreeLength S)) else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hp : FirstTreePhysicalSupport S
      · simp only [hp,ite_true]
      · simp [firstStepFamilySourceGlobalCoefficient,hp]
    _ = ∑ S ∈ B, localTerm (firstTreeWindowLabels sites n S) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [firstStepFamilySourceGlobalCoefficient_eq_window Q L T D y twist c sites n i S (hB S hS)]
      unfold firstStepFamilySourceWindowCoefficient localTerm
      rw [firstTreeWindowLabels_image sites n S (hB S hS)]
      simp only [firstTreeWindowLabels,Finset.mem_preimage]
      split_ifs <;> simp
    _ = ∑ U ∈ B.image (firstTreeWindowLabels sites n), localTerm U :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ U : Finset (Fin (2*n)), localTerm U := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros; exact bot_le
    _ = _ := rfl

/-- An actual bound in every finite output window controls all global
complex source summands, absolutely and with the positive spatial weight. -/
theorem firstStepFamilySourceGlobalCoefficient_absolute_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (a : ℝ) (δ : ℝ≥0∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a root) ≤ δ)
    (x : FieldOccurrence) :
    (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
        (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S‖ *
          Real.exp (a*anchoredTreeLength S)) else 0) ≤ δ := by
  by_cases hx : x.1 = 0 ∨ x.1 = 1
  · rw [ENNReal.tsum_comm]
    apply ENNReal.summable.tsum_le_of_sum_le
    intro A
    let V := insert x (A.biUnion id)
    let n := firstTreeSupportWindowSize sites V
    have hxV : FirstTreePhysicalSupport ({x} : Finset FieldOccurrence) := by
      intro y hy
      simpa only [Finset.mem_singleton.mp hy] using hx
    have hxsize : firstTreeSupportWindowSize sites {x} ≤ n := by
      exact Finset.sup_mono (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    have hxwin : x ∈ firstTreeWindowSupport sites n := by
      have hsmall := firstTreePhysicalSupport_subset_window sites {x} hxV (Finset.mem_singleton_self x)
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hsmall
      exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hxsize) j,
        Finset.mem_univ _,(firstTreeWindowOutput_extend sites hxsize j).trans hj⟩
    obtain ⟨root,_,hroot⟩ := Finset.mem_image.mp hxwin
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    apply le_trans _ (hbound n root)
    apply ENNReal.tsum_le_tsum
    intro i
    rw [← hroot]
    apply firstStepFamilySourceGlobalCoefficient_finite_marked_le Q L T D y twist c sites n i a A root
    intro S hS hp
    have hle : firstTreeSupportWindowSize sites S ≤ n := by
      apply Finset.sup_mono
      intro y hy
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨S,hS,hy⟩)
    intro y hy
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (firstTreePhysicalSupport_subset_window sites S hp hy)
    exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hle) j,Finset.mem_univ _,
      (firstTreeWindowOutput_extend sites hle j).trans hj⟩
  · have hz (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
        (if x ∈ S then ENNReal.ofReal
          (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S‖ *
            Real.exp (a*anchoredTreeLength S)) else 0) = 0 := by
      by_cases hS : x ∈ S
      · have hp : ¬ FirstTreePhysicalSupport S := fun h => hx (h x hS)
        simp [firstStepFamilySourceGlobalCoefficient,hS,hp]
      · simp [hS]
    simp only [hz,tsum_zero]
    exact bot_le

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstStepFamilySourceGlobalCoefficient_finite_marked_le`

```lean
theorem firstStepFamilySourceGlobalCoefficient_finite_marked_le
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (n : ℕ)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (a : ℝ)
    (A : Finset (Finset FieldOccurrence)) (root : Fin (2*n))
    (hA : ∀ S ∈ A, FirstTreePhysicalSupport S → S ⊆ firstTreeWindowSupport sites n) :
    (∑ S ∈ A, if firstTreeWindowOutput sites n root ∈ S then ENNReal.ofReal
      (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S‖ *
        Real.exp (a*anchoredTreeLength S)) else 0) ≤
      firstTreeMarkedPolynomialNorm
        (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (firstTreeWindowSite sites n) i)
        (firstTreeWindowOutput sites n) a root
```

All supports in the finite family `A` that can carry a nonzero term are in the window by `hA`. The positive rooted sum is bounded by the finite-window marked norm.

### `firstStepFamilySourceGlobalCoefficient_absolute_bound`

```lean
theorem firstStepFamilySourceGlobalCoefficient_absolute_bound
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstStepFamilyData ι C)
    (y : ι) (twist : Fin 3 → ℂ) (c : ℝ)
    (sites : ℕ ≃ (ℤ × ℤ)) (a : ℝ) (δ : ℝ≥0∞)
    (hbound : ∀ n (root : Fin (2*n)),
      (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm
          (firstStepFamilyCanonicalSourceSeriesTerm Q L T D y twist c (firstTreeWindowSite sites n) i)
          (firstTreeWindowOutput sites n) a root) ≤ δ)
    (x : FieldOccurrence) :
    (∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
      ∑' S : Finset FieldOccurrence, if x ∈ S then ENNReal.ofReal
        (‖firstStepFamilySourceGlobalCoefficient Q L T D y twist c sites i S‖ *
          Real.exp (a*anchoredTreeLength S)) else 0) ≤ δ
```

The bound `hbound` serves every finite output window. The conclusion sums the absolute global coefficient over all supports attached to `x`.
-/
