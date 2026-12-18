-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceWindowNorm
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTranslation
public import TiltedIsing.Impl.RG.BulkFirstStepMarkedResummation
import Mathlib.Tactic

/-! # Passage from moving tuple bounds in finite output windows

Theorem 5.13 [`thm:bulk-first-step`]; Lemma 5.27 [`lem:moving-first-integration`]. The comparison uses the physical signed
coefficient in each containing output window, with all source marks
retained even when there are no external fields.
-/

public section

namespace TiltedIsing.Impl.RG

open Classical Grassmann Lozenge
open scoped ENNReal

variable [LinearOrder FieldOccurrence]
variable {ι : Type*} {C : FirstStepFamilyConstants}
variable {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
variable {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}

/-- The positive-degree Taylor summand of the actual moving tuple, read in
the smallest output prefix containing the physical support. -/
@[expose] noncomputable def movingFirstStepMarkedTuple
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) : ℂ :=
  if m = 0 ∨ ¬ FirstTreePhysicalSupport S then 0 else
    movingSourceTupleTaylor Q K.weights m i *
      movingSourceUnitSignedWindowCoefficient L T K y sites
        (firstTreeSupportWindowSize sites S) i S

/-- On any containing output prefix, the unsigned norm of a signed tuple
coefficient is obtained from the same polynomial coordinate. -/
theorem norm_movingFirstStepMarkedTuple_of_window
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
    (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) (hm : m ≠ 0)
    (n : ℕ) (hS : S ⊆ firstTreeWindowSupport sites n) :
    ‖movingFirstStepMarkedTuple Q K L T sites y i S m‖ =
      ‖(monomialBasis n).coord (firstTreeWindowLabels sites n S)
        (movingSourceTupleTaylor Q K.weights m i •
          movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)‖ := by
  have hp := firstTreeWindowSupport_physical sites n S hS
  rw [movingFirstStepMarkedTuple, ite_eq_right (by simp [hm, hp]),
    movingSourceUnitSignedWindowCoefficient_independent L T K y sites sites _ n i S
      (firstTreePhysicalSupport_subset_window sites S hp) hS]
  unfold movingSourceUnitSignedWindowCoefficient
  have he := initialEndpoint_windowInteraction_coordinate sites n
    (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)
    (firstTreeWindowLabels sites n S)
  rw [firstTreeWindowLabels_image sites n S hS] at he
  rw [he, map_smul, smul_eq_mul]
  simp only [norm_mul (movingSourceTupleTaylor Q K.weights m i)]
  congr 1
  exact initialEndpoint_windowCoefficient_norm sites n _ _

/-- The exact window coefficient is the corresponding sum of signed
physical tuples whose full input supports lie inside the window. -/
theorem movingFirstStepMarkedWindowCoefficient_eq_tsum
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (S : Finset FieldOccurrence)
    (m : FirstBulkSourceMultiIndex) (window : Finset HexVertex) :
    movingFirstStepMarkedWindowCoefficient Q K L T sites y S m window =
      ∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        if ∀ v, firstTreePatchSupport (firstSourceCombinedData L T (i.2 v)).2.2 ⊆ window then
          movingFirstStepMarkedTuple Q K L T sites y i S m else 0 := by
  by_cases h : m = 0 ∨ ¬ FirstTreePhysicalSupport S
  · simp [movingFirstStepMarkedWindowCoefficient, movingFirstStepMarkedTuple, h]
  rw [movingFirstStepMarkedWindowCoefficient, ite_eq_right h, ← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [movingFirstStepMarkedTuple, ite_eq_right h]
  split_ifs
  · let n := firstTreeSupportWindowSize sites S
    have hS : FirstTreePhysicalSupport S := Classical.not_not.mp (fun hn => h (Or.inr hn))
    have he := initialEndpoint_windowInteraction_coordinate sites n
      (movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)
      (firstTreeWindowLabels sites n S)
    rw [firstTreeWindowLabels_image sites n S
      (firstTreePhysicalSupport_subset_window sites S hS)] at he
    change _ = _ * movingSourceUnitSignedWindowCoefficient L T K y sites n i S
    unfold movingSourceUnitSignedWindowCoefficient
    rw [he]
    unfold initialEndpoint_supportSign
    change _ * (_ * (monomialBasis n).repr _ _) = _
    ring
  · simp

/-- A bound on the absolute moving tuple series in every finite output
window gives the same bound for each finite input window. The factor
(c^{|S|}) is retained under the injection of output supports and the
sum still includes repeated source marks (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem movingFirstStepMarkedWindowNorm_le_of_outputBounds
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (K : FirstStepFamilyData ι C) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ (ℤ × ℤ)) (y : ι) (a c : {x : ℝ // 0 < x}) (ρ : NNReal)
    (B : ℝ≥0∞)
    (hbound : ∀ n (root : FieldOccurrence),
      (∑' i : FirstTreeInputTupleIndex FirstSourceCombinedInput,
        ∑' m : FirstBulkSourceMultiIndex, ∑ U : Finset (Fin (2*n)),
          let S := U.image (firstTreeWindowOutput sites n)
          if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
            (‖(monomialBasis n).coord U (movingSourceTupleTaylor Q K.weights m i •
              movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)‖ *
              c.val ^ U.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
              Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m)))
          else 0) ≤ B)
    (window : Finset HexVertex) :
    firstBulkSourceMarkedNorm (fun S m => movingFirstStepMarkedWindowCoefficient
      Q K L T sites y S m window) a c ρ ≤ B := by
  let X := movingFirstStepMarkedTuple Q K L T sites y
  let restricted (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) S m :=
    if ∀ v, firstTreePatchSupport (firstSourceCombinedData L T (i.2 v)).2.2 ⊆ window then X i S m else 0
  have he : (fun S m => movingFirstStepMarkedWindowCoefficient Q K L T sites y S m window) =
      fun S m => ∑' i, restricted i S m := by
    funext S m
    exact movingFirstStepMarkedWindowCoefficient_eq_tsum Q K L T sites y S m window
  rw [he]
  refine (firstBulkSourceMarkedNorm_tsum_le restricted a c ρ).trans ?_
  unfold firstBulkSourceMarkedAbsoluteSeries
  refine iSup_le fun root => ?_
  let term (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
      (S : Finset FieldOccurrence) (m : FirstBulkSourceMultiIndex) :=
    if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖X i S m‖ * c.val ^ S.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0
  refine le_trans (b := ∑' i, ∑' S, ∑' m, term i S m) ?_ ?_
  · apply ENNReal.tsum_le_tsum
    intro i
    apply ENNReal.tsum_le_tsum
    intro S
    apply ENNReal.tsum_le_tsum
    intro m
    by_cases h : ∀ v, firstTreePatchSupport (firstSourceCombinedData L T (i.2 v)).2.2 ⊆ window
    · simp only [restricted, ite_eq_left h, term, le_refl]
    · simp [restricted, h, term]
  rw [ENNReal.tsum_comm]
  apply ENNReal.summable.tsum_le_of_sum_le
  intro A
  let n := firstTreeSupportWindowSize sites (A.biUnion id)
  let valid := A.filter FirstTreePhysicalSupport
  have hvalid (S : Finset FieldOccurrence) (hS : S ∈ valid) :
      S ⊆ firstTreeWindowSupport sites n := by
    obtain ⟨hSA, hp⟩ := Finset.mem_filter.mp hS
    have hle : firstTreeSupportWindowSize sites S ≤ n :=
      Finset.sup_mono (fun x hx => Finset.mem_biUnion.mpr ⟨S, hSA, hx⟩)
    intro x hx
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp
      (firstTreePhysicalSupport_subset_window sites S hp hx)
    exact Finset.mem_image.mpr ⟨firstTreeOutputIndex (Fin.castLE hle) j, Finset.mem_univ _,
      (firstTreeWindowOutput_extend sites hle j).trans hj⟩
  have hinj : Set.InjOn (firstTreeWindowLabels sites n) (↑valid : Set (Finset FieldOccurrence)) := by
    intro S hS V hV he
    have hs := firstTreeWindowLabels_image sites n S (hvalid S hS)
    rw [he] at hs
    exact hs.symm.trans (firstTreeWindowLabels_image sites n V (hvalid V hV))
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine le_trans ?_ (hbound n root)
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  apply ENNReal.tsum_le_tsum
  intro m
  let localTerm (U : Finset (Fin (2*n))) : ℝ≥0∞ :=
    let S := U.image (firstTreeWindowOutput sites n)
    if root ∈ firstBulkSourceMarkedSupport S m then ENNReal.ofReal
      (‖(monomialBasis n).coord U (movingSourceTupleTaylor Q K.weights m i •
        movingFirstSourceUnitTerm L T K y (firstTreeWindowSite sites n) i)‖ *
        c.val ^ U.card * (ρ : ℝ) ^ firstBulkSourceDegree m *
        Real.exp (a.val * anchoredTreeLength (firstBulkSourceMarkedSupport S m))) else 0
  change (∑ S ∈ A, term i S m) ≤ ∑ U, localTerm U
  calc
    _ = ∑ S ∈ valid, term i S m := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S hS
      by_cases hp : FirstTreePhysicalSupport S
      · simp only [hp, ite_true]
      · simp [term, X, movingFirstStepMarkedTuple, hp]
    _ ≤ ∑ S ∈ valid, localTerm (firstTreeWindowLabels sites n S) := by
      apply Finset.sum_le_sum
      intro S hS
      have him := firstTreeWindowLabels_image sites n S (hvalid S hS)
      have hcard : (firstTreeWindowLabels sites n S).card = S.card := by
        rw [← Finset.card_image_of_injective _ (firstTreeWindowOutput_injective sites n), him]
      dsimp only [localTerm, term]
      rw [him, hcard]
      by_cases hm : m = 0
      · simp [X, movingFirstStepMarkedTuple, hm]
      · rw [norm_movingFirstStepMarkedTuple_of_window Q K L T sites y i S m hm n (hvalid S hS)]
    _ = ∑ U ∈ valid.image (firstTreeWindowLabels sites n), localTerm U :=
      (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => bot_le)

end TiltedIsing.Impl.RG
