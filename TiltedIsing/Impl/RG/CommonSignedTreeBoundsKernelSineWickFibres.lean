-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineChildMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial

import Mathlib.Tactic

/-! # Simultaneous displacement fibres of complete Wick rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- An oriented sine input at one child occurrence. Its moving slot is
contracted, so the other slot stays fixed even if it is retained. -/
structure WickSineLeaf {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin r) (q + q + n)) (i : Fin r) where
  length_eq : (d.words i).length = 2
  order : Equiv.Perm (Fin 2)
  moveBlack : Bool
  flavor : Fin 2
  axis : Fin 2
  coefficient : ℂ
  contracted : Fin (q + q)
  moving_eq : (d.words i).get (Fin.cast length_eq.symm (order (if moveBlack then 0 else 1))) =
    Fin.castAdd n contracted

namespace WickSineLeaf

@[expose] def moving {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin r) (q + q + n)}
    {i : Fin r} (L : WickSineLeaf d i) : Fin (d.words i).length :=
  Fin.cast L.length_eq.symm (L.order (if L.moveBlack then 0 else 1))

@[expose] def fixed {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin r) (q + q + n)}
    {i : Fin r} (L : WickSineLeaf d i) : Fin (d.words i).length :=
  Fin.cast L.length_eq.symm (L.order (if L.moveBlack then 1 else 0))

theorem fixed_ne_moving {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin r) (q + q + n)}
    {i : Fin r} (L : WickSineLeaf d i) : L.fixed ≠ L.moving := by
  intro h
  have he := L.order.injective (Fin.cast_injective _ h)
  change (if L.moveBlack then (1 : Fin 2) else 0) =
    (if L.moveBlack then (0 : Fin 2) else 1) at he
  cases hb : L.moveBlack <;> simp [hb] at he

/-- The phase and local coefficient kept outside the signed site sum. -/
@[expose] noncomputable def amplitude {r q n : ℕ}
    {d : GaussianOccurrenceFamily (Fin r) (q + q + n)}
    {i : Fin r} (L : WickSineLeaf d i) : ℂ :=
  L.coefficient * (Equiv.Perm.sign L.order : ℂ) * (if L.moveBlack then -Complex.I else Complex.I)

end WickSineLeaf

section Row

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- The axis belongs to the occurrence label, independent of its position. -/
@[expose] noncomputable def wickSineAxis (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (j : Fin (q + q + n)) : Option (Fin 2) :=
  let slot := d.wordSlotsEquiv.symm j
  (L slot.1).bind fun leaf => if slot.2 = leaf.moving then some leaf.axis else none

theorem wickSineAxis_get (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (i : Fin (r + 1)) (k : Fin (d.words i).length) :
    wickSineAxis L ((d.words i).get k) =
      (L i).bind (fun leaf => if k = leaf.moving then some leaf.axis else none) := by
  have he := d.wordSlotsEquiv.symm_apply_apply ⟨i, k⟩
  change d.wordSlotsEquiv.symm ((d.words i).get k) = ⟨i, k⟩ at he
  exact congrArg (fun slot : Σ i : Fin (r + 1), Fin (d.words i).length =>
    (L slot.1).bind fun leaf => if slot.2 = leaf.moving then some leaf.axis else none) he

theorem wickSineAxis_retained (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (k : Fin n) : wickSineAxis L (Fin.natAdd (q + q) k) = none := by
  obtain ⟨⟨i, j⟩, hj⟩ := d.wordSlotsEquiv.surjective (Fin.natAdd (q + q) k)
  change (d.words i).get j = Fin.natAdd (q + q) k at hj
  rw [← hj, wickSineAxis_get]
  cases hi : L i with
  | none => rfl
  | some leaf =>
    have hne : j ≠ leaf.moving := by
      intro he
      subst j
      have hv := congrArg Fin.val (leaf.moving_eq.symm.trans hj)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    simp [hne]

/-- At each changed position, restore its signed site relative to the
center. Labels and retained positions are unchanged. -/
@[expose] def wickSineDisplaced (axis : Fin (q + q + n) → Option (Fin 2))
    (z : Fin (q + q + n) → JetLeg × Pt)
    (u v : Fin q → Bool) (j : Fin (q + q + n)) : JetLeg × Pt :=
  let b := Fin.append (Fin.append u v) (fun _ : Fin n => true)
  ((z j).1, sineWickSite (axis j) (z j).2 (b j))

/-- Transport kernel evaluation along an equality with the slope degree. -/
theorem wickSineValue_cast {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    {m : ℕ} (h : m = 2) (l : Fin m → JetLeg) (x : Fin m → Pt) :
    K.value m l x = K.value 2 (l ∘ Fin.cast h.symm) (x ∘ Fin.cast h.symm) := by
  subst m
  rfl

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

/-- Sum every sine displacement at a fixed mask, complete label,
center configuration and BBF history. Inactive bits have unit mass
concentrated at `true`. The right side keeps the same tree, selected
slots, residual determinant, and exterior signs. -/
theorem wickHistory_sum_maskedSineFibre {p : Fin 2 → ℝ × ℝ} (s : ℝ)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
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
    let E : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => sineWickCovariance g (axis (b₁ i)) (axis (b₂ j)) (z (b₁ i)) (z (b₂ j))
    (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
      let b := Fin.append (Fin.append u v) (fun _ : Fin n => true)
      (∏ j, if axis j = none ∧ b j = false then (0 : ℂ) else 1) *
        (jetKernelOneStepInputProduct d M (x u v) *
          renormalizedVertexBBFChannel d (fun i j => g (x u v (b₁ i)) (x u v (b₂ j)))
            h.1.val h.2.val)) =
      (∏ i, A i) * renormalizedVertexBBFChannel d E h.1.val h.2.val := by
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
  have hchan := wickHistory_sum_channel d h
    (fun i b => (sineWickWeight (axis (b₁ i)) b : ℂ))
    (fun j b => (sineWickWeight (axis (b₂ j)) b : ℂ))
    (fun i j u v => g ((z (b₁ i)).1, sineWickSite (axis (b₁ i)) (z (b₁ i)).2 u)
      ((z (b₂ j)).1, sineWickSite (axis (b₂ j)) (z (b₂ j)).2 v))
  simp_rw [← mul_assoc, hpoint, mul_assoc]
  simpa only [Finset.mul_sum, mul_assoc, x, b₁, b₂, wickSineDisplaced, Fin.append_left,
    Fin.append_right, E, sineWickCovariance] using congrArg ((∏ i, A i) * ·) hchan

end Row

end TiltedIsing.Impl.RG.Packet3
