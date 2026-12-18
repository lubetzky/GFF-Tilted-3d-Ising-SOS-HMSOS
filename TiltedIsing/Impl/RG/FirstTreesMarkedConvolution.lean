-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCommonMarkedLeg
public import TiltedIsing.Impl.RG.FirstTreesPatchExternalVectors
import Mathlib.Tactic

/-! # The actual finite-window external vectors retain the common mark

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Both exterior color blocks use their actual cutoff
convolutions. The marked pointwise profile is independent of the
selected support and of its exceptional directions.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Physical coordinate of either exterior color at a finite output
window site. Both colors are retained on the source exterior carrier. -/
def firstTreeOutputCoordinate {d : ℕ} (site : Fin d → ℤ × ℤ)
    (j : Fin (2*d)) : ℤ × ℤ := Fin.append site site (Fin.cast (two_mul d) j)

/-- Forgetting which of the two exterior colors is zero is a pointwise
upper bound, with no bound on a fictitious replacement vector. -/
theorem firstTreeTwoColourVector_norm_le {d : ℕ} (site : Fin d → ℤ × ℤ)
    (centre : ℤ × ℤ) (f : ℤ × ℤ → ℂ) (scale : ℝ) (hscale : 0 ≤ scale)
    (colour : Bool) (j : Fin (2*d)) :
    ‖(if colour then firstTreeTwoColourVector
        (fun i => (scale : ℂ)*f (centre-site i)) (fun _ => 0)
      else firstTreeTwoColourVector (fun _ => 0)
        (fun i => (scale : ℂ)*f (centre-site i))) j‖ ≤
      scale*‖f (centre-firstTreeOutputCoordinate site j)‖ := by
  have h (k : Fin (d+d)) :
      ‖(if colour then Fin.append (fun i => (scale : ℂ)*f (centre-site i)) (fun _ => 0)
        else Fin.append (fun _ => 0) (fun i => (scale : ℂ)*f (centre-site i))) k‖ ≤
        scale*‖f (centre-Fin.append site site k)‖ := by
    refine Fin.addCases ?_ ?_ k
    · intro i
      cases colour <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.append_left,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hscale,norm_zero]
      all_goals first | exact le_rfl | positivity
    · intro i
      cases colour <;> simp only [Bool.false_eq_true,ite_false,ite_true,Fin.append_right,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hscale,norm_zero]
      all_goals first | exact le_rfl | positivity
  cases colour <;> simpa only [Bool.false_eq_true,ite_false,ite_true,
    firstTreeTwoColourVector,firstTreeOutputCoordinate] using h (Fin.cast (two_mul d) j)

/-- The kernel and balancing scale of the actual external row/column
occurrence, before evaluating it at an output site. -/
noncomputable def firstTreePatchLegKernel
    {V : Type*} {n t : V → ℕ} (S : ∀ v, SelectedPatchSupport (n v) (t v))
    (D : FirstIntegrationCutoff) (ζ : ℝ × ℝ → ℂ) (radius : ℝ)
    (x : FirstTreePatchLabel n) : (ℤ × ℤ) → ℂ :=
  if x.2 then firstIntegrationExternalKernel D.weights ζ (2*radius) 0
  else firstBalanceBlackKernel (S x.1.1) D.weights ζ (2*radius) x.1.2

noncomputable def firstTreePatchLegScale
    {V : Type*} {n : V → ℕ} (radius c : ℝ) (x : FirstTreePatchLabel n) : ℝ :=
  if x.2 then c*Real.sqrt radius else c/Real.sqrt radius

theorem firstTreePatchLegScale_nonneg {V : Type*} {n : V → ℕ}
    (radius c : ℝ) (hc : 0 ≤ c) (x : FirstTreePatchLabel n) :
    0 ≤ firstTreePatchLegScale radius c x := by
  unfold firstTreePatchLegScale
  split_ifs <;> positivity

theorem firstTreePatchExternalBudget_eq_scale
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a c : ℝ) (x : FirstTreePatchLabel n) :
    firstTreePatchExternalBudget S D ζ radius a c x =
      firstTreePatchLegScale radius c x *
        firstIntegrationExternalWeightedL1 a (firstTreePatchLegKernel S D ζ radius x) := by
  unfold firstTreePatchExternalBudget firstTreePatchLegScale firstTreePatchLegKernel
  split_ifs
  · unfold firstNodeWhiteExternalCost
    ring
  · unfold firstNodeBlackExternalCost
    ring

/-- Actual finite-window coefficients obey the pointwise scalar-kernel
bound with their own physical row/column centers. -/
theorem firstTreePatchConvolutionVector_pointwise
    {V : Type*} [Fintype V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) (hc : 0 ≤ c)
    (site : Fin d → ℤ × ℤ) (x : FirstTreePatchLabel n) (j : Fin (2*d)) :
    ‖firstTreePatchConvolutionVector S D ζ radius c site x j‖ ≤
      firstTreePatchLegScale radius c x * ‖firstTreePatchLegKernel S D ζ radius x
        ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site j)‖ := by
  have h := firstTreeTwoColourVector_norm_le site (firstTreePatchLabelPosition S x).1
    (firstTreePatchLegKernel S D ζ radius x) (firstTreePatchLegScale radius c x)
    (firstTreePatchLegScale_nonneg radius c hc x) x.2 j
  cases hx : x.2 <;> simpa only [firstTreePatchConvolutionVector,firstTreePatchLegScale,
    firstTreePatchLegKernel,firstTreePatchLabelPosition,hx,Bool.false_eq_true,ite_false,ite_true] using h

/-- Every actual white row and transformed black column uses the same
common marked profile, while retaining exactly its original external
budget in the completed node product. -/
theorem firstTreePatchConvolutionVector_marked_budget
    {V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hba : b ≤ a) (hc : 0 ≤ c)
    (hs : Summable (fun z => firstIntegrationSpatialWeight a z*
      ‖firstIntegrationExternalKernel D.weights ζ (2*radius) 0 z‖))
    (site : Fin d → ℤ × ℤ) (x : FirstTreePatchLabel n) (root : Fin (2*d)) :
    let centre : FieldOccurrence := (0,(firstTreePatchLabelPosition S x).1)
    let output : FieldOccurrence := (0,firstTreeOutputCoordinate site root)
    ‖firstTreePatchConvolutionVector S D ζ radius c site x root‖ *
        Real.exp (b*occurrenceEdgeCost centre output) ≤
      firstTreePatchExternalBudget S D ζ radius a c x *
        firstTreeCommonMarkedLeg D.weights ζ (2*radius) a b (centre.2-output.2) := by
  dsimp only
  rw [firstTreePatchExternalBudget_eq_scale]
  have hkernel :
      ‖firstTreePatchLegKernel S D ζ radius x
        ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root)‖ *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site root)) ≤
      firstIntegrationExternalWeightedL1 a (firstTreePatchLegKernel S D ζ radius x)*
        firstTreeCommonMarkedLeg D.weights ζ (2*radius) a b
          ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root) := by
    unfold firstTreePatchLegKernel
    split_ifs
    · exact firstIntegrationExternalKernel_marked_bound D.weights ζ (2*radius) a b
        ha hb hba hs (0,(firstTreePatchLabelPosition S x).1) (0,firstTreeOutputCoordinate site root)
    · exact firstBalanceBlackKernel_marked_bound (S x.1.1) D.weights ζ (2*radius) a b
        ha hb hba hs x.1.2 (0,(firstTreePatchLabelPosition S x).1) (0,firstTreeOutputCoordinate site root)
  calc
    _ ≤ (firstTreePatchLegScale radius c x * ‖firstTreePatchLegKernel S D ζ radius x
        ((firstTreePatchLabelPosition S x).1-firstTreeOutputCoordinate site root)‖) *
        Real.exp (b*occurrenceEdgeCost (0,(firstTreePatchLabelPosition S x).1)
          (0,firstTreeOutputCoordinate site root)) :=
      mul_le_mul_of_nonneg_right (firstTreePatchConvolutionVector_pointwise S D ζ radius c hc site x root)
        (Real.exp_pos _).le
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hkernel
        (firstTreePatchLegScale_nonneg radius c hc x)

end TiltedIsing.Impl.RG
