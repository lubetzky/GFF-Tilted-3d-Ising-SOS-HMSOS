-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesMarkedConvolution
import Mathlib.Tactic

/-! # Unmarked and marked budgets for the actual cutoff convolutions

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. A fixed enlargement of the prescribed degree cost
pays all unmarked finite-window leg norms at the smaller exponent.
The marked leg keeps its common summable displacement profile.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

theorem firstTreeExternalWeightedL1_mono (f : ℤ × ℤ → ℂ)
    (a b : ℝ) (hba : b ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*‖f x‖)) :
    Summable (fun x => firstIntegrationSpatialWeight b x*‖f x‖) ∧
      firstIntegrationExternalWeightedL1 b f ≤ firstIntegrationExternalWeightedL1 a f := by
  have hdom (x : ℤ × ℤ) : firstIntegrationSpatialWeight b x*‖f x‖ ≤
      firstIntegrationSpatialWeight a x*‖f x‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hba (Real.sqrt_nonneg _)
  have hsum := hs.of_nonneg_of_le (fun x => by
    unfold firstIntegrationSpatialWeight; positivity) hdom
  exact ⟨hsum,hsum.tsum_le_tsum hdom hs⟩

theorem firstTreeOutputCoordinate_sum {d : ℕ} (site : Fin d → ℤ × ℤ)
    (f : ℤ × ℤ → ℝ) :
    (∑ j : Fin (2*d), f (firstTreeOutputCoordinate site j)) = 2*∑ i, f (site i) := by
  calc
    _ = ∑ j : Fin (d+d), f (Fin.append site site j) :=
      Fintype.sum_equiv (finCongr (two_mul d)) _ _ (fun j => rfl)
    _ = _ := by
      have hr (i : Fin d) : i.addNat d = Fin.natAdd d i := Fin.ext (Nat.add_comm _ _)
      rw [Fin.sum_univ_add]
      simp only [hr,Fin.append_left,Fin.append_right,two_mul]

/-- The true finite-window leg norm is paid by the same actual
weighted convolution norm, uniformly in its center and input size. -/
theorem firstTreePatchConvolutionVector_weighted_budget
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight a z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site) (x : FirstTreePatchLabel n) :
    (∑ j : Fin (2*d), ‖firstTreePatchConvolutionVector S D ζ radius c site x j‖ *
      Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
        (0,firstTreeOutputCoordinate site j))) ≤
      (2*Real.exp b)*firstTreePatchExternalBudget S D ζ radius a c x := by
  let f := firstTreePatchLegKernel S D ζ radius x
  let scale := firstTreePatchLegScale radius c x
  let centre := (firstTreePatchLabelPosition S x).1
  have hscale : 0 ≤ scale := firstTreePatchLegScale_nonneg radius c hc x
  have hsa : Summable (fun z => firstIntegrationSpatialWeight a z*‖f z‖) := by
    unfold f firstTreePatchLegKernel
    split_ifs
    · exact hs
    · exact (firstBalanceBlackKernel_weightedL1_le _ _ _ _ _ a ha hs).1
  obtain ⟨hsb,hmono⟩ := firstTreeExternalWeightedL1_mono f a b hba hsa
  have hfinite := firstTreeFiniteConvolution_weighted_sum_le f b hb hsb
    (fun i : Fin d => ((0 : Fin 4),site i))
    hinj ((0 : Fin 4),centre)
  have hfinite' : (∑ i : Fin d, ‖f (centre-site i)‖ *
      Real.exp (b*occurrenceEdgeCost (0,centre) (0,site i))) ≤
      Real.exp b*firstIntegrationExternalWeightedL1 a f :=
    hfinite.trans (mul_le_mul_of_nonneg_left hmono (Real.exp_pos _).le)
  calc
    _ ≤ ∑ j : Fin (2*d), scale*(‖f (centre-firstTreeOutputCoordinate site j)‖ *
        Real.exp (b*occurrenceEdgeCost (0,centre) (0,firstTreeOutputCoordinate site j))) := by
      apply Finset.sum_le_sum
      intro j hj
      have h := mul_le_mul_of_nonneg_right
        (firstTreePatchConvolutionVector_pointwise S D ζ radius c hc site x j)
        (Real.exp_pos (b*occurrenceEdgeCost (0,centre) (0,firstTreeOutputCoordinate site j))).le
      simpa only [scale,f,centre,mul_assoc] using h
    _ = scale*(2*∑ i : Fin d, ‖f (centre-site i)‖ *
        Real.exp (b*occurrenceEdgeCost (0,centre) (0,site i))) := by
      rw [← Finset.mul_sum]
      congr 1
      exact firstTreeOutputCoordinate_sum site (fun y => ‖f (centre-y)‖ *
        Real.exp (b*occurrenceEdgeCost (0,centre) (0,y)))
    _ ≤ scale*(2*(Real.exp b*firstIntegrationExternalWeightedL1 a f)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfinite' (by norm_num)) hscale
    _ = _ := by rw [firstTreePatchExternalBudget_eq_scale]; dsimp only [scale,f]; ring

/-- A fixed enlargement can be made before any parameter or cutoff
choice; it pays every leg exponent b ≤ 1. -/
theorem firstTreePatchExternalBudget_enlarge
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a b c : ℝ) (hc : 0 ≤ c) (hb : b ≤ 1)
    (x : FirstTreePatchLabel n) :
    (2*Real.exp b)*firstTreePatchExternalBudget S D ζ radius a c x ≤
      firstTreePatchExternalBudget S D ζ radius a (2*Real.exp 1*c) x := by
  have hcost : 0 ≤ firstTreePatchExternalBudget S D ζ radius a c x := by
    unfold firstTreePatchExternalBudget
    split_ifs
    · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
    · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hc _
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by norm_num : (0 : ℝ) ≤ 2)) hcost
  apply h.trans_eq
  unfold firstTreePatchExternalBudget
  split_ifs
  · unfold firstNodeWhiteExternalCost
    ring
  · unfold firstNodeBlackExternalCost
    ring

/-- The same fixed degree-cost enlargement pays both marked and
unmarked actual external occurrences. The profile at the root remains
the common summable one, independent of all selected supports. -/
theorem firstTreePatchConvolutionVector_spatial_budgets
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hb₁ : b ≤ 1) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight a z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    (site : Fin d → ℤ × ℤ) (hinj : Function.Injective site) (root : Fin (2*d)) :
    (∀ x : FirstTreePatchLabel n,
      (∑ j : Fin (2*d), ‖firstTreePatchConvolutionVector S D ζ radius c site x j‖ *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site j))) ≤
        firstTreePatchExternalBudget S D ζ radius a (2*Real.exp 1*c) x) ∧
    (∀ x : FirstTreePatchLabel n,
      ‖firstTreePatchConvolutionVector S D ζ radius c site x root‖ *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site root)) ≤
        firstTreePatchExternalBudget S D ζ radius a (2*Real.exp 1*c) x *
          firstTreeCommonMarkedLeg D.weights ζ (2*radius) a b
            ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root)) := by
  have henlarge (x : FirstTreePatchLabel n) :=
    firstTreePatchExternalBudget_enlarge S D ζ radius a b c hc hb₁ x
  refine ⟨fun x => (firstTreePatchConvolutionVector_weighted_budget S D ζ radius a b c
    ha hb hba hc hs site hinj x).trans (henlarge x),?_⟩
  intro x
  have hnonneg : 0 ≤ firstTreePatchExternalBudget S D ζ radius a c x := by
    unfold firstTreePatchExternalBudget
    split_ifs
    · exact firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hc
    · exact firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hc _
  have hexp : 1 ≤ 2*Real.exp b := by
    have he := Real.one_le_exp hb
    linarith
  have hcost : firstTreePatchExternalBudget S D ζ radius a c x ≤
      firstTreePatchExternalBudget S D ζ radius a (2*Real.exp 1*c) x :=
    (le_mul_of_one_le_left hnonneg hexp).trans (henlarge x)
  have hprofile := (firstTreeCommonMarkedLeg_bounds D.weights ζ (2*radius) a b ha hs).1
  exact (firstTreePatchConvolutionVector_marked_budget S D ζ radius a b c ha hb hba hc
    hs site x root).trans (mul_le_mul_of_nonneg_right hcost (hprofile _))

end TiltedIsing.Impl.RG
