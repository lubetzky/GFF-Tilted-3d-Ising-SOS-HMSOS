-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyBBFData
public import TiltedIsing.Impl.RG.FirstStepFamilyMarkedLeg
public import TiltedIsing.Impl.RG.FirstTreesConvolutionBudgets
import Mathlib.Tactic

/-! # Actual class external vectors and common marked convolution budgets

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. These are the actual family kernels,
with class balancing scale and spatial exponent fixed before the member.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann
variable {ι : Type*} {C : FirstStepFamilyConstants}

/-- Actual balanced external fields, including the degree weight `c`.
White rows use the ordinary cutoff; black columns use the actual
selected-matrix convolution, not its majorant. -/
noncomputable def firstStepFamilyPatchConvolutionVector
    {V : Type*} [Fintype V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (site : Fin d → ℤ × ℤ)
    (x : FirstTreePatchLabel n) : GeneratorSpace d :=
  if x.2 then firstTreeTwoColourVector
    (fun j => ((c*Real.sqrt C.scale : ℝ) : ℂ) *
      D.externalKernel member
        ((firstTreePatchWhitePosition (S x.1.1) x.1.2).1-site j))
    (fun _ : Fin d => 0)
  else firstTreeTwoColourVector (fun _ : Fin d => 0)
    (fun j => ((c/Real.sqrt C.scale : ℝ) : ℂ) *
      firstStepFamilyBlackKernel (S x.1.1) D.weights (D.externalKernel member) x.1.2
        ((firstTreePatchBlackPosition (S x.1.1) x.1.2).1-site j))

/-- The kernel and balancing scale of the actual external row/column
occurrence, before evaluating it at an output site. -/
noncomputable def firstStepFamilyPatchLegKernel
    {V : Type*} {n t : V → ℕ} (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (D : FirstStepFamilyData ι C) (member : ι) 
    (x : FirstTreePatchLabel n) : (ℤ × ℤ) → ℂ :=
  if x.2 then D.externalKernel member
  else firstStepFamilyBlackKernel (S x.1.1) D.weights (D.externalKernel member) x.1.2

theorem firstStepFamilyPatchExternalBudget_eq_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (x : FirstTreePatchLabel n) :
    firstStepFamilyPatchExternalBudget S D member c x =
      firstTreePatchLegScale C.scale c x *
        firstIntegrationExternalWeightedL1 C.externalExponent (firstStepFamilyPatchLegKernel S D member x) := by
  unfold firstStepFamilyPatchExternalBudget firstTreePatchLegScale firstStepFamilyPatchLegKernel
  split_ifs
  · unfold firstStepFamilyWhiteCost
    ring
  · unfold firstStepFamilyBlackCost
    ring

/-- Actual finite-window coefficients obey the pointwise scalar-kernel
bound with their own physical row/column centers. -/
theorem firstStepFamilyPatchConvolutionVector_pointwise
    {V : Type*} [Fintype V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (c : ℝ) (hc : 0 ≤ c)
    (site : Fin d → ℤ × ℤ) (x : FirstTreePatchLabel n) (j : Fin (2*d)) :
    ‖firstStepFamilyPatchConvolutionVector S D member c site x j‖ ≤
      firstTreePatchLegScale C.scale c x * ‖firstStepFamilyPatchLegKernel S D member x
        ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site j)‖ := by
  have h := firstTreeTwoColourVector_norm_le site (firstTreePatchLabelPosition S x).1
    (firstStepFamilyPatchLegKernel S D member x) (firstTreePatchLegScale C.scale c x)
    (firstTreePatchLegScale_nonneg C.scale c hc x) x.2 j
  cases hx : x.2 <;> simpa only [firstStepFamilyPatchConvolutionVector,firstTreePatchLegScale,
    firstStepFamilyPatchLegKernel,firstTreePatchLabelPosition,hx,Bool.false_eq_true,ite_false,ite_true] using h

/-- Every actual white row and transformed black column uses the same
common marked profile, while retaining exactly its original external
budget in the completed node product. -/
theorem firstStepFamilyPatchConvolutionVector_marked_budget
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (b c : ℝ) (ha : 0 ≤ C.externalExponent) (hb : 0 ≤ b)
    (hba : b ≤ C.externalExponent) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    (site : Fin d → ℤ × ℤ) (x : FirstTreePatchLabel n) (root : Fin (2*d)) :
    let centre : FieldOccurrence := (0,(firstTreePatchLabelPosition S x).1)
    let output : FieldOccurrence := (0,firstTreeOutputCoordinate site root)
    ‖firstStepFamilyPatchConvolutionVector S D member c site x root‖ *
        Real.exp (b*occurrenceEdgeCost centre output) ≤
      firstStepFamilyPatchExternalBudget S D member c x *
        firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member) C.externalExponent b (centre.2-output.2) := by
  dsimp only
  rw [firstStepFamilyPatchExternalBudget_eq_scale]
  have hkernel :
      ‖firstStepFamilyPatchLegKernel S D member x
        ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root)‖ *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site root)) ≤
      firstIntegrationExternalWeightedL1 C.externalExponent (firstStepFamilyPatchLegKernel S D member x)*
        firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member) C.externalExponent b
          ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root) := by
    unfold firstStepFamilyPatchLegKernel
    split_ifs
    · exact firstStepFamilyExternalKernel_marked_bound D.weights (D.externalKernel member) C.externalExponent b
        ha hb hba hs (0,(firstTreePatchLabelPosition S x).1) (0,firstTreeOutputCoordinate site root)
    · exact firstStepFamilyBlackKernel_marked_bound (S x.1.1) D.weights (D.externalKernel member) C.externalExponent b
        ha hb hba hs x.1.2 (0,(firstTreePatchLabelPosition S x).1) (0,firstTreeOutputCoordinate site root)
  calc
    _ ≤ (firstTreePatchLegScale C.scale c x * ‖firstStepFamilyPatchLegKernel S D member x
        ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root)‖) *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site root)) :=
      mul_le_mul_of_nonneg_right (firstStepFamilyPatchConvolutionVector_pointwise S D member c hc site x root)
        (Real.exp_pos _).le
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hkernel
        (firstTreePatchLegScale_nonneg C.scale c hc x)

/-- The true finite-window leg norm is paid by the same actual
weighted convolution norm, uniformly in its center and input size. -/
theorem firstStepFamilyPatchConvolutionVector_weighted_budget
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (b c : ℝ) (ha : 0 ≤ C.externalExponent) (hb : 0 ≤ b)
    (hba : b ≤ C.externalExponent) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site) (x : FirstTreePatchLabel n) :
    (∑ j : Fin (2*d), ‖firstStepFamilyPatchConvolutionVector S D member c site x j‖ *
      Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
        (0,firstTreeOutputCoordinate site j))) ≤
      (2*Real.exp b)*firstStepFamilyPatchExternalBudget S D member c x := by
  let f := firstStepFamilyPatchLegKernel S D member x
  let scale := firstTreePatchLegScale C.scale c x
  let centre := (firstTreePatchLabelPosition S x).1
  have hscale : 0 ≤ scale := firstTreePatchLegScale_nonneg C.scale c hc x
  have hsa : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*‖f z‖) := by
    unfold f firstStepFamilyPatchLegKernel
    split_ifs
    · exact hs
    · exact (firstStepFamilyBlackKernel_weightedL1_le _ _ _ _ C.externalExponent ha hs).1
  obtain ⟨hsb,hmono⟩ := firstTreeExternalWeightedL1_mono f C.externalExponent b hba hsa
  have hfinite := firstTreeFiniteConvolution_weighted_sum_le f b hb hsb
    (fun i : Fin d => ((0 : Fin 4),site i))
    hinj ((0 : Fin 4),centre)
  have hfinite' : (∑ i : Fin d, ‖f (centre-site i)‖ *
      Real.exp (b*occurrenceEdgeCost (0,centre) (0,site i))) ≤
      Real.exp b*firstIntegrationExternalWeightedL1 C.externalExponent f :=
    hfinite.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le)
  calc
    _ ≤ ∑ j : Fin (2*d), scale*(‖f (centre-firstTreeOutputCoordinate site j)‖ *
        Real.exp (b*occurrenceEdgeCost (0,centre) (0,firstTreeOutputCoordinate site j))) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := mul_le_mul_of_nonneg_right
        (firstStepFamilyPatchConvolutionVector_pointwise S D member c hc site x j)
        (Real.exp_pos (b*occurrenceEdgeCost (0,centre) (0,firstTreeOutputCoordinate site j))).le
      simpa only [scale,f,centre,mul_assoc] using h
    _ = scale*(2*∑ i : Fin d, ‖f (centre-site i)‖ *
        Real.exp (b*occurrenceEdgeCost (0,centre) (0,site i))) := by
      rw [← Finset.mul_sum]
      congr 1
      exact firstTreeOutputCoordinate_sum site (fun y => ‖f (centre-y)‖ *
        Real.exp (b*occurrenceEdgeCost (0,centre) (0,y)))
    _ ≤ scale*(2*(Real.exp b*firstIntegrationExternalWeightedL1 C.externalExponent f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfinite' (by norm_num)) hscale
    _ = _ := by rw [firstStepFamilyPatchExternalBudget_eq_scale]; dsimp only [scale,f]; ring

/-- A fixed enlargement can be made before any parameter or cutoff
choice; it pays every leg exponent b ≤ 1. -/
theorem firstStepFamilyPatchExternalBudget_enlarge
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (b c : ℝ) (hc : 0 ≤ c) (hb : b ≤ 1)
    (x : FirstTreePatchLabel n) :
    (2*Real.exp b)*firstStepFamilyPatchExternalBudget S D member c x ≤
      firstStepFamilyPatchExternalBudget S D member (2*Real.exp 1*c) x := by
  have hcost : 0 ≤ firstStepFamilyPatchExternalBudget S D member c x := by
    unfold firstStepFamilyPatchExternalBudget
    split_ifs
    · exact firstStepFamilyWhiteCost_nonneg D member c hc
    · exact firstStepFamilyBlackCost_nonneg D member _ c hc _
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by norm_num : (0 : ℝ) ≤ 2)) hcost
  apply h.trans_eq
  unfold firstStepFamilyPatchExternalBudget
  split_ifs
  · unfold firstStepFamilyWhiteCost
    ring
  · unfold firstStepFamilyBlackCost
    ring

/-- The same fixed degree-cost enlargement pays both marked and
unmarked actual external occurrences. The profile at the root remains
the common summable one, independent of all selected supports. -/
theorem firstStepFamilyPatchConvolutionVector_spatial_budgets
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstStepFamilyData ι C) (member : ι)
    (b c : ℝ) (ha : 0 ≤ C.externalExponent) (hb : 0 ≤ b)
    (hba : b ≤ C.externalExponent) (hb₁ : b ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight C.externalExponent z*
      ‖D.externalKernel member z‖))
    (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site) (root : Fin (2*d)) :
    (∀ x : FirstTreePatchLabel n,
      (∑ j : Fin (2*d), ‖firstStepFamilyPatchConvolutionVector S D member c site x j‖ *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site j))) ≤
        firstStepFamilyPatchExternalBudget S D member (2*Real.exp 1*c) x) ∧
    (∀ x : FirstTreePatchLabel n,
      ‖firstStepFamilyPatchConvolutionVector S D member c site x root‖ *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site root)) ≤
        firstStepFamilyPatchExternalBudget S D member (2*Real.exp 1*c) x *
          firstStepFamilyCommonMarkedLeg D.weights (D.externalKernel member) C.externalExponent b
            ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root)) := by
  have henlarge (x : FirstTreePatchLabel n) :=
    firstStepFamilyPatchExternalBudget_enlarge S D member b c hc hb₁ x
  refine ⟨fun x => (firstStepFamilyPatchConvolutionVector_weighted_budget S D member b c
    ha hb hba hc hs site hinj x).trans (henlarge x),?_⟩
  intro x
  have hnonneg : 0 ≤ firstStepFamilyPatchExternalBudget S D member c x := by
    unfold firstStepFamilyPatchExternalBudget
    split_ifs
    · exact firstStepFamilyWhiteCost_nonneg D member c hc
    · exact firstStepFamilyBlackCost_nonneg D member _ c hc _
  have hexp : 1 ≤ 2*Real.exp b := by
    have he := Real.one_le_exp hb
    linarith
  have hcost : firstStepFamilyPatchExternalBudget S D member c x ≤
      firstStepFamilyPatchExternalBudget S D member (2*Real.exp 1*c) x :=
    (le_mul_of_one_le_left hnonneg hexp).trans (henlarge x)
  have hprofile := (firstStepFamilyCommonMarkedLeg_bounds D.weights (D.externalKernel member) C.externalExponent b ha hs).1
  exact (firstStepFamilyPatchConvolutionVector_marked_budget S D member b c ha hb hba hc
    hs site x root).trans (mul_le_mul_of_nonneg_right hcost (hprofile _))

end TiltedIsing.Impl.RG
