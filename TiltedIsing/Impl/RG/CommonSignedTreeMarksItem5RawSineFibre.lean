-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibres
import Mathlib.Tactic

/-! # Complete sine fibres with sourced raw children -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- The complete signed displacement sum accepts arbitrary raw kernels
for children whose slots do not move. The active ordinary slope leaves
use their own signed Wick weights, and every inactive child is evaluated
at its original allocated word and field positions. -/
theorem wickHistory_sum_maskedRawSineFibre {p : Fin 2 → ℝ × ℝ} (s : ℝ)
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i))
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (z : Fin (q + q + n) → JetLeg × Pt)
    (hK : ∀ i leaf, L i = some leaf →
      K i = (((sineSlope p leaf.flavor leaf.axis).smul leaf.coefficient).rescaleJets s).value)
    (hcenter : ∀ i leaf, L i = some leaf →
      (z ((d.words i).get leaf.moving)).2 = (z ((d.words i).get leaf.fixed)).2)
    (htags : ∀ i leaf, L i = some leaf →
      (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero) :
    let M := sourceRGRawMaskedInput d mask K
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
        · change sourceRGRawMaskedInput d mask K
            i (l i) (fun k => (x u v ((d.words i).get k)).2) = _
          rw [sourceRGRawMaskedInput, ite_eq_left hm, ite_eq_left hm, hK i leaf hi]
          exact hv
        · change sourceRGRawMaskedInput d mask K
            i (l i) (fun k => (x u v ((d.words i).get k)).2) = _
          rw [sourceRGRawMaskedInput, ite_eq_right hm, ite_eq_right hm, zero_mul]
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

end TiltedIsing.Impl.RG.Packet3
