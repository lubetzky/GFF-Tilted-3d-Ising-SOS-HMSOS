-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickCenteredInput
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSummedSample

import Mathlib.Tactic

/-! # Comparison of actual labelled fibres with the centered row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

variable {r q n : ℕ}

/-- A sine pivot cannot move the retained anchor. Only the contracted
occurrence of a slope leaf can move. -/
theorem wickSinePivot_get_of_retained
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (i : Fin (r + 1)) (j : Fin n)
    (hj : (d.words i).get (pivot i) = Fin.natAdd (q + q) j) :
    (d.words i).get (wickSinePivot L pivot i) = Fin.natAdd (q + q) j := by
  cases hi : L i with
  | none => simpa only [wickSinePivot, hi, Option.elim_none] using hj
  | some leaf =>
    have hn : pivot i ≠ leaf.moving := by
      intro he
      rw [he] at hj
      have hv := congrArg Fin.val (leaf.moving_eq.symm.trans hj)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    have hf : pivot i = leaf.fixed := by
      have h (a b c : Fin 2) (hab : a ≠ c) (hbc : b ≠ c) : a = b := by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
      apply Fin.cast_injective leaf.length_eq
      exact h _ _ _ (fun he => hn (Fin.cast_injective _ he))
        (fun he => leaf.fixed_ne_moving (Fin.cast_injective _ he))
    simpa only [wickSinePivot, hi, Option.elim_some, ← hf] using hj

/-- Undoing the signed-site change of coordinates preserves the whole
retained position word. A spatial sample of a retained leg can
therefore be placed outside the finite signed displacement sum. -/
theorem wickSineSpatialSupportEquiv_symm_retained
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (b : (i : Fin (r + 1)) → wickSineChoice (L i))
    (x : {x : Fin (r + 1) → Pt // x root = 0}) (j : Fin n) :
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
      d root (wickSinePivot L pivot)).symm ((fun i => (y i).val), x)).val
    (((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
      (Fin.natAdd (q + q) j)) = z (Fin.natAdd (q + q) j) := by
  intro z
  rw [wickSineSpatialSupportEquiv_symm_sites]
  simp only [wickSineDisplaced, wickSineAxis_retained, sineWickSite, Option.elim_none]
  rfl

/-- On a complete label word the norm of the actual signed fibre
coincides with the norm of the centered channel. The Fermi translation
phase has unit modulus. This identity holds before the sampler and
before the infinite position sum. -/
theorem wickHistory_spatialSineFibre_norm_eq_centeredRow
    {p : Fin 2 → ℝ × ℝ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (s : ℝ)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) :
    let u : WickCenteredCoordinates d root (wickSinePivot L pivot) :=
      ((fun i => (y i).val), x)
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt)
      d root (wickSinePivot L pivot)).symm u).val
    let C₁ (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let C₂ (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
    let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
    (∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
    ‖∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
      let z' := ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
      jetKernelOneStepInputProduct d M z' *
        renormalizedVertexBBFChannel d (fun i j => g (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val‖ =
      ‖wickCenteredRow d h root (wickSinePivot L pivot) g
        (fun i => wickSineAxis L (C₁ i)) (fun j => wickSineAxis L (C₂ j))
        (fun i => (z (C₁ i)).1) (fun j => (z (C₂ j)).1)
        (fun i => wickSineCenteredInput s mask K (L i) (pivot i)) u‖ := by
  intro u z C₁ C₂ M htags
  rw [wickHistory_sum_spatialSineFibre d s h mask K L g root pivot y x hK htags]
  simp only [wickCenteredRow, norm_mul, norm_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  exact wickSineCenteredInput_norm_eq_of_spatial s mask K L root pivot y x i (htags i)

end TiltedIsing.Impl.RG.Packet3
