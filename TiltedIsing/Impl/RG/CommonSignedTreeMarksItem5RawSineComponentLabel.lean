-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedSineComponents
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinarySlopeSlice

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport

/-! # Complete labels of the actual prepared sine components -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- Store the prepared amplitude on the same leaf used by the centered
evaluator, with the same contracted slot. -/
noncomputable def Item5InputComponent.Value.sineLeaf
    (U : Item5InputComponent.Value) (i : Fin (r + 1)) (α : Fin (q + q + n) → JetLeg) :
    Option (WickSineLeaf d i) :=
  U.slope.bind fun ((w, a), c) =>
    (item5OrientedSlope d i α w a).map fun L => { L with coefficient := c }

/-- A selected prepared component satisfies the exact raw coefficient
and complete leg word required by the signed displacement sum. -/
theorem Item5InputComponent.Value.sineLeaf_spec
    (U : Item5InputComponent.Value) (i : Fin (r + 1)) (α : Fin (q + q + n) → JetLeg)
    (p : Fin 2 → ℝ × ℝ) {L : WickSineLeaf d i} (h : U.sineLeaf i α = some L) :
    U.displacedRaw p = (((sineSlope p L.flavor L.axis).smul L.coefficient).rescaleJets 1).value ∧
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast L.length_eq.symm (L.order k)))) =
        jetQuadraticWord L.flavor JetMultiIndex.zero := by
  rcases hs : U.slope with _ | ⟨⟨w, a⟩, c⟩
  · simp only [sineLeaf, hs, Option.bind_none, reduceCtorEq] at h
  · cases hL : item5OrientedSlope d i α w a with
    | none => simp only [sineLeaf, hs, Option.bind_some, hL, Option.map_none, reduceCtorEq] at h
    | some J =>
      have he : { J with coefficient := c } = L := Option.some.inj
        (show some { J with coefficient := c } = some L by
          simpa only [sineLeaf, hs, Option.bind_some, hL, Option.map_some] using h)
      subst L
      obtain ⟨hw, ha, _, ht⟩ := item5OrientedSlope_spec hL
      exact ⟨by simpa only [hw, ha] using U.displacedRaw_eq_slope_of_some p w a c hs,
        by simpa only [hw] using ht⟩

private theorem orientedSlope_exists_of_matching [Nontrivial (Fin (r + 1))]
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (i : Fin (r + 1)) (α : Fin (q + q + n) → JetLeg) (w a : Fin 2)
    (hlen : (d.words i).length = 2) (π : Equiv.Perm (Fin 2))
    (hπ : (fun k : Fin 2 => α ((d.words i).get (Fin.cast hlen.symm (π k)))) =
      jetQuadraticWord w JetMultiIndex.zero) :
    (item5OrientedSlope d i α w a).isSome := by
  classical
  obtain ⟨L, horder, hw, ha, hc⟩ := wickSineLeaf_exists_of_history d h i hlen π w a 1
  have hword : (fun k : Fin 2 => α ((d.words i).get (Fin.cast L.length_eq.symm (L.order k)))) =
      jetQuadraticWord w JetMultiIndex.zero := by
    simpa only [horder] using hπ
  have hex : ∃ J : WickSineLeaf d i, J.flavor = w ∧ J.axis = a ∧ J.coefficient = 1 ∧
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast J.length_eq.symm (J.order k)))) =
        jetQuadraticWord w JetMultiIndex.zero := ⟨L, hw, ha, hc, hword⟩
  simp only [item5OrientedSlope, dite_eq_left hex, Option.isSome_some]

/-- At a branching history, a selected slope with no oriented leaf
vanishes at every placement of the complete label. The connected tree
provides the contracted slot whenever the degree and labels match. -/
theorem Item5InputComponent.Value.displacedRaw_eq_zero_of_no_sineLeaf
    [Nontrivial (Fin (r + 1))]
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (U : Item5InputComponent.Value) (i : Fin (r + 1)) (α : Fin (q + q + n) → JetLeg)
    (p : Fin 2 → ℝ × ℝ) (w a : Fin 2) (c : ℂ) (hs : U.slope = some ((w, a), c))
    (hL : U.sineLeaf (d := d) i α = none) (x : Fin (d.words i).length → Pt) :
    U.displacedRaw p (d.words i).length (fun k => α ((d.words i).get k)) x = 0 := by
  classical
  rw [displacedRaw, hs]
  change c * (sineSlope p w a).value _ _ _ = 0
  suffices hz : (sineSlope p w a).value (d.words i).length (fun k => α ((d.words i).get k)) x = 0 by
    rw [hz, mul_zero]
  by_cases hn : (d.words i).length = 2
  · rw [wickSineValue_cast _ hn]
    apply sineSlope_value_eq_zero_of_no_perm
    intro π hπ
    have hor := orientedSlope_exists_of_matching h i α w a hn π hπ
    cases he : item5OrientedSlope d i α w a with
    | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hor
    | some L => simp only [sineLeaf, hs, Option.bind_some, he, Option.map_some, reduceCtorEq] at hL
  · exact sineSlope_value_eq_zero_of_ne_two p w a hn _ _

end TiltedIsing.Impl.RG.Packet3
