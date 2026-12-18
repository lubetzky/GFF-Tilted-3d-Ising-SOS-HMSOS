-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedExternalProduct
public import TiltedIsing.Impl.RG.FirstStepFamilyVectors
public import TiltedIsing.Impl.RG.TorusFirstStepImageBBFCoordinates
import Mathlib.Tactic

/-! # Common exterior representative scale for the lifted planar comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical BigOperators

/-- A common representative weight multiplies each lifted exterior entry
by that weight, including after the selected black-column transform. -/
theorem lastModeUltravioletLiftedExternalEntry_scale
    {T : RGTorusShape} {V : Type*} [Fintype V] [LinearOrder V] {n : V → ℕ}
    (K : (v : V) → Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r cB cW : ℝ)
    (b w : (v : V) → Fin (n v) → HexCoord)
    (l : FirstTreePatchLabel n) (o : Bool) (x : HexCoord)
    (p q : rgPeriodLattice T.basis) :
    lastModeUltravioletLiftedExternalEntry K D y (r * cB) (r * cW) b w l o x p q =
      (r : ℂ) * lastModeUltravioletLiftedExternalEntry K D y cB cW b w l o x p q := by
  unfold lastModeUltravioletLiftedExternalEntry
  cases hl : l.2 <;> cases o <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    Complex.ofReal_mul, Finset.mul_sum, mul_zero]
  · apply Finset.sum_congr rfl
    intro k _
    ring
  · ring

/-- The same representative weight multiplies each planar BBF summand by
one factor for every exterior field. -/
theorem lastMode_planarBBFCoordinateSummand_scale
    {ι V : Type*} [Fintype V] [LinearOrder V] {C : FirstStepFamilyConstants}
    {n t : V → ℕ} {q d k : ℕ}
    (patch : ∀ v, SelectedPatchSupport (n v) (t v))
    (D : FirstStepFamilyData ι C) (member : ι) (r : ℝ)
    (site : Fin d → ℤ × ℤ) (slot : Fin k → FirstTreePatchLabel n)
    (occ : GaussianOccurrenceFamily V (q + q + k)) (mat : Matrix (Fin q) (Fin q) ℂ)
    (U : Finset (Fin (2 * d))) (S : Finset (ForestPair V))
    (h : ContractionHistory q S.toList.length) (label : Fin k → Fin (2 * d)) :
    torusFirstStepBBFCoordinateSummand occ mat
        (fun i => firstStepFamilyPatchConvolutionVector patch D member r site (slot i))
        U S h label =
      (r : ℂ) ^ k * torusFirstStepBBFCoordinateSummand occ mat
        (fun i => firstStepFamilyPatchConvolutionVector patch D member 1 site (slot i))
        U S h label := by
  have hscale (i : Fin k) :
      firstStepFamilyPatchConvolutionVector patch D member r site (slot i) (label i) =
        (r : ℂ) * firstStepFamilyPatchConvolutionVector patch D member 1 site (slot i) (label i) := by
    have happend (f g : Fin d → ℂ) (j : Fin (d + d)) :
        Fin.append (fun k => (r : ℂ) * f k) (fun k => (r : ℂ) * g k) j =
          (r : ℂ) * Fin.append f g j := by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left]
      · simp only [Fin.append_right]
    let j := Fin.cast (two_mul d) (label i)
    let x := slot i
    let white (j : Fin d) := (Real.sqrt C.scale : ℂ) *
      D.externalKernel member ((firstTreePatchWhitePosition (patch x.1.1) x.1.2).1 - site j)
    let black (j : Fin d) := (((Real.sqrt C.scale)⁻¹ : ℝ) : ℂ) *
      (firstStepFamilyBlackKernel (patch x.1.1) D.weights (D.externalKernel member) x.1.2
        ((firstTreePatchBlackPosition (patch x.1.1) x.1.2).1 - site j))
    unfold firstStepFamilyPatchConvolutionVector firstTreeTwoColourVector
    split_ifs
    · simpa only [mul_zero, white, x, one_mul, Complex.ofReal_mul, mul_assoc]
        using happend white (fun _ => 0) j
    · simp only [one_mul, div_eq_mul_inv, Complex.ofReal_mul, mul_assoc]
      simpa only [mul_zero, black, x] using happend (fun _ => 0) black j
  unfold torusFirstStepBBFCoordinateSummand
  simp only [hscale, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end TiltedIsing.Impl.Transfer
