-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineSpatialFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickGroupedSum

import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickComponentRows

/-! # Reassembly of a complete mixed raw Wick label -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem rawSlope_support_of_product_ne_zero {p : Fin 2 → ℝ × ℝ}
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i : Fin (r + 1)) (leaf : WickSineLeaf d i)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw) (s : ℝ)
    (hK : K i = (((sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient).rescaleJets s).value)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (hprod : jetKernelOneStepInputProduct d (sourceRGRawMaskedInput d mask K) z ≠ 0)
    (htag : (fun k : Fin 2 => (z ((d.words i).get
      (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) = jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    wickSineRelativeSupport (some leaf)
      (fun k => ((z ((d.words i).get k)).1,
        (z ((d.words i).get k)).2 - (z ((d.words i).get leaf.fixed)).2)) := by
  let l : Fin 2 → JetLeg := fun k => (z ((d.words i).get (Fin.cast leaf.length_eq.symm k))).1
  let x : Fin 2 → Pt := fun k => (z ((d.words i).get (Fin.cast leaf.length_eq.symm k))).2
  have hvalue : (sineSlope p leaf.flavor leaf.axis).value 2 l x ≠ 0 := by
    intro hzero
    apply hprod
    rw [jetKernelOneStepInputProduct]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    unfold sourceRGRawMaskedInput
    split_ifs
    · rw [hK]
      change (s : ℂ) ^ _ *
        (leaf.coefficient * (sineSlope p leaf.flavor leaf.axis).value _ _ _) = 0
      rw [wickSineValue_cast _ leaf.length_eq]
      change (s : ℂ) ^ _ * (leaf.coefficient * (sineSlope p leaf.flavor leaf.axis).value 2 l x) = 0
      rw [hzero, mul_zero, mul_zero]
    · rfl
  exact sineSlope_mem_site_support p leaf.flavor leaf.axis l x leaf.order htag leaf.moveBlack hvalue

/-- Reassemble one signed Wick history at a fixed complete leg word and
fixed retained positions. Inactive raw children are evaluated at the
restored absolute positions. The retained-position test is constant
across the whole displacement fiber, as each moved slot is contracted. -/
theorem wickHistory_rawCoefficient_eq_grouped_of_summable {p : Fin 2 → ℝ × ℝ}
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (s : ℝ)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw) (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (t : Pt) (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (((sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient).rescaleJets s).value)
    (hα : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let k := wickSinePivot L pivot
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
    let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z ((d.words root).get (k root))).2 = 0}
    let Y := (i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt //
      (y (k i)).2 = 0} // wickSineRelativeCenter (L i) y.val}
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let translate (z : Fin (q + q + n) → JetLeg × Pt) := fun k => ((z k).1, (z k).2 + t)
    let test (z : Fin (q + q + n) → JetLeg × Pt) :=
      (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j
    let C₁ (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let C₂ (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
    let M := sourceRGRawMaskedInput d mask K
    let A (v : Z) := let z := translate v.val
      if test z then
        jetKernelOneStepInputProduct d M z *
          renormalizedVertexBBFChannel d (fun i j => g (z (C₁ i)) (z (C₂ j))) h.1.val h.2.val
      else 0
    Summable A →
    (∑' v, A v) = ∑' v : Y × X,
      let z := translate (e.symm ((fun i => (v.1 i).val), v.2)).val
      let l i j := (z ((d.words i).get j)).1
      let a i := (L i).elim (M i (l i) fun j => (z ((d.words i).get j)).2)
        (fun leaf => if mask i (l i) then leaf.amplitude else 0)
      if test z then (∏ i, a i) *
        renormalizedVertexBBFChannel d (item5CenteredCovariance g L z) h.1.val h.2.val
      else 0 := by
  intro k e Z Y X translate test C₁ C₂ M A hA
  have hzero (v : Z) (hv : ¬ ∀ i, wickSineRelativeSupport (L i) ((e v).1 i).val) :
      A v = 0 := by
    let z := translate v.val
    by_cases ht : test z
    · by_contra hne
      have hprod : jetKernelOneStepInputProduct d M z ≠ 0 := by
        intro hp
        apply hne
        rw [show A v = if test z then _ else 0 from rfl, ite_eq_left ht, hp, zero_mul]
      apply hv
      intro i
      cases hi : L i with
      | none => trivial
      | some leaf =>
        have htag : (fun k : Fin 2 => (z ((d.words i).get
            (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero :=
          (congrArg (fun labels : Fin (q + q + n) → JetLeg =>
            fun j : Fin 2 => labels ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order j))))
            ht.1).trans (hα i leaf hi)
        have hs := rawSlope_support_of_product_ne_zero d i leaf mask K s (hK i leaf hi) z hprod htag
        have hp : k i = leaf.fixed := by simp only [k, wickSinePivot, hi, Option.elim_some]
        change wickSineRelativeSupport (some leaf)
          (fun a => ((v.val ((d.words i).get a)).1, (v.val ((d.words i).get a)).2 -
            (v.val ((d.words i).get (k i))).2))
        rw [hp]
        rwa [show (fun a => ((z ((d.words i).get a)).1,
            (z ((d.words i).get a)).2 - (z ((d.words i).get leaf.fixed)).2)) =
            (fun a => ((v.val ((d.words i).get a)).1, (v.val ((d.words i).get a)).2 -
              (v.val ((d.words i).get leaf.fixed)).2)) by
            funext a
            exact Prod.ext rfl (add_sub_add_right_eq_sub ..)] at hs
    · exact ite_eq_right ht
  rw [wickSineSpatialSupport_tsum_eq_grouped d L root pivot A hA hzero]
  apply tsum_congr
  rintro ⟨y, x⟩
  let z := translate (e.symm ((fun i => (y i).val), x)).val
  let pos (b : (i : Fin (r + 1)) → wickSineChoice (L i)) :=
    ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val
  have htest (b : (i : Fin (r + 1)) → wickSineChoice (L i)) : test (translate (pos b).val) ↔ test z := by
    have hsites := wickSineSpatialSupportEquiv_symm_sites L root pivot y b x
    have hl : (fun k => (translate (pos b).val k).1) = fun k => (z k).1 := by
      funext k
      exact congrArg (fun a => (a k).1) hsites
    have hret (j : Fin n) :
        (translate (pos b).val (Fin.natAdd (q + q) j)).2 = (z (Fin.natAdd (q + q) j)).2 := by
      apply congrArg (fun v : JetLeg × Pt => v.2 + t)
      exact wickSineSpatialSupportEquiv_symm_retained d L root pivot y b x j
    unfold test
    simp only [hl, hret]
  by_cases ht : test z
  · have htag (i : Fin (r + 1)) (leaf : WickSineLeaf d i) (hi : L i = some leaf) :
        (fun k : Fin 2 => (z ((d.words i).get
          (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
          jetQuadraticWord leaf.flavor JetMultiIndex.zero :=
      (congrArg (fun labels : Fin (q + q + n) → JetLeg =>
        fun j : Fin 2 => labels ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order j))))
        ht.1).trans (hα i leaf hi)
    rw [ite_eq_left ht]
    change (∑ b, A (pos b)) = _
    calc
      _ = ∑ b, let z' := translate (pos b).val
          jetKernelOneStepInputProduct d M z' *
            renormalizedVertexBBFChannel d (fun i j => g (z' (C₁ i)) (z' (C₂ j))) h.1.val h.2.val :=
        Finset.sum_congr rfl fun b _ => ite_eq_left ((htest b).mpr ht)
      _ = _ := wickHistory_sum_spatialRawSineFibre d s h mask K L g root pivot y x t hK htag
  · rw [ite_eq_right ht]
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun hb => ht ((htest b).mp hb))

end TiltedIsing.Impl.RG.Packet3
