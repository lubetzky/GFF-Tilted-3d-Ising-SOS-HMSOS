-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesExternalProfileFamily
import Mathlib.Tactic

/-! # Actual marked convolution legs with a common summable envelope

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The input translation is summed at a fixed output
root. The same normalized profile works for all ordinary, restricted,
and exceptional columns; no pattern-dependent root norm remains.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Spatially weighted normalized displacement profile for a marked
leg; the factor exp(b) pays the one in sqrt(1+distance). -/
noncomputable def firstTreeCommonMarkedLeg (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (x : ℤ × ℤ) : ℝ :=
  Real.exp b * firstTreeExternalCommonProfile w ζ d a x

theorem firstTreeCommonMarkedLeg_bounds (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) :
    (∀ x, 0 ≤ firstTreeCommonMarkedLeg w ζ d a b x) ∧
    Summable (firstTreeCommonMarkedLeg w ζ d a b) ∧
    (∑' x, firstTreeCommonMarkedLeg w ζ d a b x) ≤ 9*Real.exp b := by
  obtain ⟨hp,hsum,hbound⟩ := firstTreeExternalCommonProfile_bounds w ζ d a ha hs
  refine ⟨fun x => mul_nonneg (Real.exp_pos _).le (hp x),hsum.mul_left _,?_⟩
  change (∑' x, Real.exp b*firstTreeExternalCommonProfile w ζ d a x) ≤ _
  rw [tsum_mul_left]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound (Real.exp_pos b).le

/-- Every one of the nine actual kernels pays its own exact external
norm and the common profile, at any actual occurrence and output root. -/
theorem firstTreeExternalKernelFamily_marked_bound (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖))
    (j : FirstTreeExternalKernelType) (centre root : FieldOccurrence) :
    ‖firstTreeExternalKernelFamily w ζ d j (centre.2-root.2)‖ *
        Real.exp (b*occurrenceEdgeCost centre root) ≤
      firstIntegrationExternalWeightedL1 a (firstTreeExternalKernelFamily w ζ d j)*
        firstTreeCommonMarkedLeg w ζ d a b (centre.2-root.2) := by
  let x := centre.2-root.2
  have hdom := firstTreeCommonProfile_dominates
    (fun j x => firstIntegrationSpatialWeight a x*‖firstTreeExternalKernelFamily w ζ d j x‖)
    (fun j x => by unfold firstIntegrationSpatialWeight; positivity)
    (firstTreeExternalKernelFamily_summable w ζ d a ha hs) j x
  have hw : firstIntegrationSpatialWeight b x ≤ firstIntegrationSpatialWeight a x := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hba (Real.sqrt_nonneg _)
  calc
    _ ≤ Real.exp b * (firstIntegrationSpatialWeight b x*
        ‖firstTreeExternalKernelFamily w ζ d j x‖) := by
      have hm := mul_le_mul_of_nonneg_left (firstTreeOccurrenceLeg_weight_le centre root b hb)
        (norm_nonneg (firstTreeExternalKernelFamily w ζ d j x))
      simpa only [x,mul_assoc,mul_comm,mul_left_comm] using hm
    _ ≤ Real.exp b * (firstIntegrationSpatialWeight a x*
        ‖firstTreeExternalKernelFamily w ζ d j x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (Real.exp_pos _).le
    _ ≤ Real.exp b * (firstIntegrationExternalWeightedL1 a (firstTreeExternalKernelFamily w ζ d j)*
        firstTreeExternalCommonProfile w ζ d a x) :=
      mul_le_mul_of_nonneg_left hdom (Real.exp_pos _).le
    _ = _ := by rw [firstTreeCommonMarkedLeg]; ring

/-- The marked black leg retains the exact cost already present in
the padded node envelope, uniformly over every selected patch. -/
theorem firstBalanceBlackKernel_marked_bound {n t : ℕ}
    (S : SelectedPatchSupport n t) (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖))
    (i : Fin n) (centre root : FieldOccurrence) :
    ‖firstBalanceBlackKernel S w ζ d i (centre.2-root.2)‖ *
        Real.exp (b*occurrenceEdgeCost centre root) ≤
      firstIntegrationExternalWeightedL1 a (firstBalanceBlackKernel S w ζ d i)*
        firstTreeCommonMarkedLeg w ζ d a b (centre.2-root.2) := by
  obtain ⟨j,hj⟩ := firstBalanceBlackKernel_mem_family S w ζ d i
  rw [hj]
  exact firstTreeExternalKernelFamily_marked_bound w ζ d a b ha hb hba hs j centre root

/-- The corresponding ordinary white-leg bound uses the same profile. -/
theorem firstIntegrationExternalKernel_marked_bound (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) (centre root : FieldOccurrence) :
    ‖firstIntegrationExternalKernel w ζ d 0 (centre.2-root.2)‖ *
        Real.exp (b*occurrenceEdgeCost centre root) ≤
      firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ d 0)*
        firstTreeCommonMarkedLeg w ζ d a b (centre.2-root.2) :=
  firstTreeExternalKernelFamily_marked_bound w ζ d a b ha hb hba hs none centre root

/-- Marked input translations at any fixed output root are summable
with the same bound, independently of that root and of the input patch. -/
theorem firstTreeCommonMarkedLeg_translations (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) (root : ℤ × ℤ) :
    Summable (fun x : ℤ × ℤ => firstTreeCommonMarkedLeg w ζ d a b (x-root)) ∧
    (∑' x : ℤ × ℤ, firstTreeCommonMarkedLeg w ζ d a b (x-root)) ≤ 9*Real.exp b := by
  obtain ⟨_,hsum,hbound⟩ := firstTreeCommonMarkedLeg_bounds w ζ d a b ha hs
  refine ⟨hsum.comp_injective (show Function.Injective (fun x : ℤ × ℤ => x-root)
    from sub_left_injective),?_⟩
  exact ((Equiv.subRight root).tsum_eq (firstTreeCommonMarkedLeg w ζ d a b)).le.trans hbound

end TiltedIsing.Impl.RG
