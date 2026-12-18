-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineOccurrenceAverage
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport

import Mathlib.Tactic

/-! # The signed marked coefficient of an actual sine displacement fibre -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

section Row

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

private theorem wickSineValue_displaced {p : Fin 2 → ℝ × ℝ} (s : ℝ)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (i : Fin (r + 1)) (leaf : WickSineLeaf d i) (hi : L i = some leaf)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (hcenter : (z ((d.words i).get leaf.moving)).2 = (z ((d.words i).get leaf.fixed)).2)
    (htags : (fun k : Fin 2 => (z ((d.words i).get
        (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
      jetQuadraticWord leaf.flavor JetMultiIndex.zero)
    (u v : Fin q → Bool) :
    let b := Fin.append (Fin.append u v) (fun _ : Fin n => true)
    let x := wickSineDisplaced (wickSineAxis L) z u v
    (((sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient).rescaleJets s).value
        (d.words i).length (fun k => (x ((d.words i).get k)).1)
        (fun k => (x ((d.words i).get k)).2) =
      leaf.amplitude *
        (sineWickWeight (some leaf.axis) (b ((d.words i).get leaf.moving)) : ℂ) := by
  intro b x
  rw [wickSineValue_cast _ leaf.length_eq]
  let l : Fin 2 → JetLeg := fun k =>
    (z ((d.words i).get (Fin.cast leaf.length_eq.symm k))).1
  let y : Fin 2 → Pt := fun k => (x ((d.words i).get (Fin.cast leaf.length_eq.symm k))).2
  have hy : y (leaf.order (if leaf.moveBlack then 0 else 1)) =
      sineWickSite (some leaf.axis) (y (leaf.order (if leaf.moveBlack then 1 else 0)))
        (b ((d.words i).get leaf.moving)) := by
    change (x ((d.words i).get leaf.moving)).2 =
      sineWickSite (some leaf.axis) (x ((d.words i).get leaf.fixed)).2 _
    simp only [x, wickSineDisplaced, wickSineAxis_get, hi, Option.bind_some, ite_true,
      ite_eq_right leaf.fixed_ne_moving, sineWickSite, Option.elim_none, hcenter, b]
  change (((sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient).rescaleJets s).value
    2 l y = _
  have he := sineSlope_rescaleJets_value_at_wickSite p leaf.flavor leaf.axis l y leaf.order
    htags leaf.moveBlack (b ((d.words i).get leaf.moving)) hy s leaf.coefficient
  simpa only [sineChildCenteredCoefficient, ite_true, WickSineLeaf.amplitude] using he

private theorem wickHistoryMarkedOccurrence_sum_maskedSineFibre {p : Fin 2 → ℝ × ℝ} (s : ℝ)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (z : Fin (q + q + n) → JetLeg × Pt)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient)
    (hcenter : ∀ i leaf, L i = some leaf →
      (z ((d.words i).get leaf.moving)).2 = (z ((d.words i).get leaf.fixed)).2)
    (htags : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
    let axis := wickSineAxis L
    let b₁ := fun i : Fin q => Fin.castAdd n (Fin.castAdd q i)
    let b₂ := fun j : Fin q => Fin.castAdd n (Fin.natAdd q j)
    let x := wickSineDisplaced axis z
    let l i k := (z ((d.words i).get k)).1
    let A i := (L i).elim (M i (l i) (fun k => (z ((d.words i).get k)).2))
      (fun leaf => if mask i (l i) then leaf.amplitude else 0)
    let E (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => sineWickCovariance G (axis (b₁ i)) (axis (b₂ j)) (z (b₁ i)) (z (b₂ j))
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      let b := Fin.append (Fin.append u v) (fun _ : Fin n => true)
      (∏ j, if axis j = none ∧ b j = false then (0 : ℂ) else 1) *
        (jetKernelOneStepInputProduct d M (x u v) *
          wickHistoryMarkedOccurrence d h
            (fun i j => g (x u v (b₁ i)) (x u v (b₂ j)))
            (fun i j => dg (x u v (b₁ i)) (x u v (b₂ j))) o)) =
      (∏ i, A i) * wickHistoryMarkedOccurrence d h (E g) (E dg) o := by
  intro M axis b₁ b₂ x l A E
  have hinactive (a : Option (Fin 2)) (b : Bool) :
      (if a = none ∧ b = false then (0 : ℂ) else 1) *
        (if a = none then 1 else (sineWickWeight a b : ℂ)) = (sineWickWeight a b : ℂ) := by
    cases a <;> cases b <;> simp [sineWickWeight]
  have hslot (u v : Fin q → Bool) (i : Fin (r + 1)) :
      let b := Fin.append (Fin.append u v) (fun _ : Fin n => true)
      M i (fun k => (x u v ((d.words i).get k)).1)
          (fun k => (x u v ((d.words i).get k)).2) =
        A i * ∏ k : Fin (d.words i).length,
          if axis ((d.words i).get k) = none then 1 else
            (sineWickWeight (axis ((d.words i).get k)) (b ((d.words i).get k)) : ℂ) := by
    intro b
    cases hi : L i with
    | none =>
      have ha (k : Fin (d.words i).length) : axis ((d.words i).get k) = none := by
        simp only [axis, wickSineAxis_get, hi, Option.bind_none]
      simp only [x, wickSineDisplaced, ha, sineWickSite, Option.elim_none, A, hi, l,
        ite_true, Finset.prod_const_one, mul_one]
    | some leaf =>
      have ha (k : Fin (d.words i).length) :
          axis ((d.words i).get k) = if k = leaf.moving then some leaf.axis else none := by
        simp only [axis, wickSineAxis_get, hi, Option.bind_some]
      simp only [ha]
      rw [Finset.prod_eq_single leaf.moving]
      · have hv := wickSineValue_displaced s L i leaf hi z (hcenter i leaf hi)
          (htags i leaf hi) u v (p := p)
        change M i (l i) (fun k => (x u v ((d.words i).get k)).2) = _
        rw [show A i = (if mask i (l i) then leaf.amplitude else 0) by
          unfold A
          rw [hi]
          rfl]
        simp only [ite_true, Option.some_ne_none, ite_false]
        by_cases hm : mask i (l i)
        · change jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
            i (l i) (fun k => (x u v ((d.words i).get k)).2) = _
          rw [jetKernelOneStepMaskedInput, ite_eq_left hm, ite_eq_left hm, hK i leaf hi]
          exact hv
        · change jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
            i (l i) (fun k => (x u v ((d.words i).get k)).2) = _
          rw [jetKernelOneStepMaskedInput, ite_eq_right hm, ite_eq_right hm, zero_mul]
      · intro k _ hk
        simp [hk]
      · simp
  have hpoint (u v : Fin q → Bool) :
      let b := Fin.append (Fin.append u v) (fun _ : Fin n => true)
      (∏ j, if axis j = none ∧ b j = false then (0 : ℂ) else 1) *
        jetKernelOneStepInputProduct d M (x u v) =
          (∏ i, A i) * ((∏ i, (sineWickWeight (axis (b₁ i)) (u i) : ℂ)) *
            ∏ j, (sineWickWeight (axis (b₂ j)) (v j) : ℂ)) := by
    intro b
    rw [jetKernelOneStepInputProduct]
    simp_rw [hslot u v]
    rw [Finset.prod_mul_distrib, mul_left_comm]
    let f (j : Fin (q + q + n)) := if axis j = none then (1 : ℂ)
      else (sineWickWeight (axis j) (b j) : ℂ)
    change _ * (_ * ∏ i, ∏ k, f ((d.words i).get k)) = _
    have hf : (∏ i, ∏ k, f ((d.words i).get k)) = ∏ j, f j := by
      rw [← Fintype.prod_sigma' (fun i k => f ((d.words i).get k))]
      exact d.wordSlotsEquiv.prod_comp f
    rw [hf, ← Finset.prod_mul_distrib]
    dsimp only [f]
    simp_rw [hinactive]
    rw [Fin.prod_trunc (a := q + q) (b := n)]
    · rw [Fin.prod_univ_add (a := q) (b := q)]
      simp only [b, b₁, b₂, Fin.append_left, Fin.append_right]
    · intro j
      simp only [b, axis, Fin.append_right, wickSineAxis_retained, sineWickWeight,
        Option.elim_none, ite_true, Complex.ofReal_one]
  have hchan := wickHistoryMarkedOccurrence_sum_sine d h o
    (fun i => axis (b₁ i)) (fun j => axis (b₂ j))
    (fun i => z (b₁ i)) (fun j => z (b₂ j)) g dg
  simp_rw [← mul_assoc, hpoint, mul_assoc]
  simpa only [Finset.mul_sum, mul_assoc, x, b₁, b₂, wickSineDisplaced, Fin.append_left,
    Fin.append_right, E, sineWickCovariance] using congrArg ((∏ i, A i) * ·) hchan

end Row

/-- Center the signed spatial fibre at one actual distinguished line
or entry. There is one choice for each slope child, and the chosen
covariance occurrence is the same at every displaced configuration. -/
theorem wickHistoryMarkedOccurrence_sum_spatialSineFibre {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (s : ℝ)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (g dg : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (y : (i : Fin (r + 1)) →
      {y : {y : Fin (d.words i).length → JetLeg × Pt // (y (wickSinePivot L pivot i)).2 = 0} //
        wickSineRelativeCenter (L i) y.val})
    (x : {x : Fin (r + 1) → Pt // x root = 0})
    (hK : ∀ i leaf, L i = some leaf →
      K i = (sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient) :
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root (wickSinePivot L pivot)
    let z := (e.symm (fun i => (y i).val, x)).val
    let M := jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)
    let C₁ (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let C₂ (j : Fin q) := Fin.castAdd n (Fin.natAdd q j)
    let l i k := (z ((d.words i).get k)).1
    let A i := (L i).elim (M i (l i) (fun k => (z ((d.words i).get k)).2))
      (fun leaf => if mask i (l i) then leaf.amplitude else 0)
    let E (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      sineWickCovariance G (wickSineAxis L (C₁ i)) (wickSineAxis L (C₂ j)) (z (C₁ i)) (z (C₂ j))
    (∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) →
    (∑ b : (i : Fin (r + 1)) → wickSineChoice (L i),
      let z' := ((wickSineSpatialSupportEquiv L root pivot).symm (y, b, x)).val.val
      jetKernelOneStepInputProduct d M z' *
        wickHistoryMarkedOccurrence d h (fun i j => g (z' (C₁ i)) (z' (C₂ j)))
          (fun i j => dg (z' (C₁ i)) (z' (C₂ j))) o) =
      (∏ i, A i) * wickHistoryMarkedOccurrence d h (E g) (E dg) o := by
  intro e z M C₁ C₂ l A E htags
  have hpositions (i : Fin (r + 1)) (k : Fin (d.words i).length) :
      (z ((d.words i).get k)).2 = ((y i).val.val k).2 + x.val i :=
    congrArg Prod.snd (jetKernelOneStepSpatialEquiv_symm_word d root (wickSinePivot L pivot)
      (fun i => (y i).val) x i k)
  have hcenter (i : Fin (r + 1)) (leaf : WickSineLeaf d i) (hi : L i = some leaf) :
      (z ((d.words i).get leaf.moving)).2 = (z ((d.words i).get leaf.fixed)).2 := by
    have hm : ((y i).val.val leaf.moving).2 = 0 := by
      simpa only [wickSineRelativeCenter, hi, Option.elim_some] using (y i).property
    have hf : ((y i).val.val leaf.fixed).2 = 0 := by
      simpa only [wickSinePivot, hi, Option.elim_some] using (y i).val.property
    rw [hpositions, hpositions, hm, hf]
  let F (u v : Fin q → Bool) :=
    let z' := wickSineDisplaced (wickSineAxis L) z u v
    jetKernelOneStepInputProduct d M z' *
      wickHistoryMarkedOccurrence d h (fun i j => g (z' (C₁ i)) (z' (C₂ j)))
          (fun i j => dg (z' (C₁ i)) (z' (C₂ j))) o
  let u (b : (i : Fin (r + 1)) → wickSineChoice (L i)) (i : Fin q) :=
    wickSineOccurrenceChoice L b (C₁ i)
  let v (b : (i : Fin (r + 1)) → wickSineChoice (L i)) (j : Fin q) :=
    wickSineOccurrenceChoice L b (C₂ j)
  calc
    _ = ∑ b : (i : Fin (r + 1)) → wickSineChoice (L i), F (u b) (v b) := by
      apply Finset.sum_congr rfl
      intro b _
      exact congrArg (fun z' =>
        jetKernelOneStepInputProduct d M z' *
          wickHistoryMarkedOccurrence d h (fun i j => g (z' (C₁ i)) (z' (C₂ j)))
          (fun i j => dg (z' (C₁ i)) (z' (C₂ j))) o)
        (wickSineSpatialSupportEquiv_symm_sites L root pivot y b x)
    _ = _ := (wickSineChoice_sum L F).trans
      (wickHistoryMarkedOccurrence_sum_maskedSineFibre s h mask K L g dg o z hK hcenter htags)

end TiltedIsing.Impl.RG.Packet3
