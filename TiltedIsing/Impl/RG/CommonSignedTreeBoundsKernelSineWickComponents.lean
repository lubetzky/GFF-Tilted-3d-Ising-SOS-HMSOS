-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickFibreReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineAddressExpansion

import Mathlib.Tactic

/-! # Sine fibres for the actual expanded input addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

/-- Identify the slope components of the incoming addresses. The kinetic
subtraction and the old-local slope remain distinct source occurrences,
even when they have the same labels and displacement axis. -/
@[expose] noncomputable def KernelChart.sineInputSlopeComponent (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) :
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) → sineAddressComponents i → Option ((Fin 2 × Fin 2) × ℂ) :=
  let c := (H (Fin.last (j + 1))).1
  let z := KernelChart.z H
  fun i => match i with
  | .inl _ => fun _ => none
  | .inr (.inl _) => fun wa => some (wa, -(z * D.unitJet wa.1 wa.2))
  | .inr (.inr (.inl _)) => fun a => match a with
      | .inl _ => none
      | .inr wa => some (wa, c.2.1 wa.1 wa.2 + z * D.unitJet wa.1 wa.2)
  | .inr (.inr (.inr _)) => fun _ => none

/-- The descriptor records the coefficient and kernel of the original
address component. -/
theorem KernelChart.sineInputComponent_eq_sineSlope_of_some (D : KernelChart)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
    (i : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) (u : sineAddressComponents i)
    (wa : Fin 2 × Fin 2) (c : ℂ)
    (h : D.sineInputSlopeComponent H R i u = some (wa, c)) :
    D.sineInputComponent H R i u = (sineSlope D.p wa.1 wa.2).smul c := by
  rcases i with i | i | i | i
  · cases h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    rfl
  · rcases u with w | v
    · cases h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
  · cases h

/-- Nonzero complete rows determine a valid orientation for every one
of their slope components. Moving slots come from the connected Wick
history. The complete label word gives the exterior ordering. -/
theorem wickHistory_exists_sineLeaf_of_inputProduct_ne_zero
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} [Nontrivial (Fin (r + 1))]
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (s : ℝ) (z : Fin (q + q + n) → JetLeg × Pt)
    (i : Fin (r + 1)) (wa : Fin 2 × Fin 2) (c : ℂ)
    (hK : K i = (sineSlope p wa.1 wa.2).smul c)
    (hprod : jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun k => (K k).rescaleJets s)) z ≠ 0) :
    ∃ leaf : WickSineLeaf d i, leaf.flavor = wa.1 ∧ leaf.axis = wa.2 ∧ leaf.coefficient = c ∧
      (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
        jetQuadraticWord leaf.flavor JetMultiIndex.zero := by
  let α (k : Fin (d.words i).length) := (z ((d.words i).get k)).1
  let x (k : Fin (d.words i).length) := (z ((d.words i).get k)).2
  have hval : (sineSlope p wa.1 wa.2).value (d.words i).length α x ≠ 0 := by
    intro hv
    apply hprod
    rw [jetKernelOneStepInputProduct]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change jetKernelOneStepMaskedInput d mask (fun k => (K k).rescaleJets s) i α x = 0
    rw [jetKernelOneStepMaskedInput]
    split_ifs with hm
    · rw [hK]
      change (s : ℂ) ^ _ * (c * (sineSlope p wa.1 wa.2).value _ α x) = 0
      rw [hv, mul_zero, mul_zero]
    · rfl
  have hlen : (d.words i).length = 2 := by
    by_contra he
    exact hval (sineSlope_value_eq_zero_of_ne_two p wa.1 wa.2 he α x)
  let l := α ∘ Fin.cast hlen.symm
  have hl : ∃ π : Equiv.Perm (Fin 2), l ∘ π = jetQuadraticWord wa.1 JetMultiIndex.zero := by
    by_contra hne
    push Not at hne
    apply hval
    exact (wickSineValue_cast (sineSlope p wa.1 wa.2) hlen α x).trans
      (sineSlope_value_eq_zero_of_no_perm p wa.1 wa.2 l _ hne)
  obtain ⟨π, hπ⟩ := hl
  obtain ⟨leaf, horder, hflavor, haxis, hc⟩ :=
    wickSineLeaf_exists_of_history d h i hlen π wa.1 wa.2 c
  refine ⟨leaf, hflavor, haxis, hc, ?_⟩
  rw [hflavor, horder]
  exact hπ

/-- For every nonzero component row of the actual old-unit input,
orient all slope children simultaneously and keep the two prescribed
slope addresses separate. Ordinary children have no displacement bit. -/
theorem KernelChart.exists_sineLeaves_of_componentProduct_ne_zero (D : KernelChart)
    {j r q n : ℕ} [Nontrivial (Fin (r + 1))]
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
    (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
    (s : ℝ) (z : Fin (q + q + n) → JetLeg × Pt) :
    let K i := D.sineInputComponent H R (a i) (u i)
    jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask fun i => (K i).rescaleJets s) z ≠ 0 →
    ∃ L : (i : Fin (r + 1)) → Option (WickSineLeaf d i),
      ∀ i,
        (L i).map (fun leaf => ((leaf.flavor, leaf.axis), leaf.coefficient)) =
          D.sineInputSlopeComponent H R (a i) (u i) ∧
        ∀ leaf, L i = some leaf →
          K i = (sineSlope D.p leaf.flavor leaf.axis).smul leaf.coefficient ∧
          (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero ∧
          wickSineRelativeSupport (some leaf)
            (fun k => ((z ((d.words i).get k)).1,
              (z ((d.words i).get k)).2 - (z ((d.words i).get leaf.fixed)).2)) := by
  intro K hprod
  have exists_leaf (i : Fin (r + 1)) : ∃ L : Option (WickSineLeaf d i),
      L.map (fun leaf => ((leaf.flavor, leaf.axis), leaf.coefficient)) =
          D.sineInputSlopeComponent H R (a i) (u i) ∧
        ∀ leaf, L = some leaf →
          K i = (sineSlope D.p leaf.flavor leaf.axis).smul leaf.coefficient ∧
          (fun k : Fin 2 => (z ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))).1) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero ∧
          wickSineRelativeSupport (some leaf)
            (fun k => ((z ((d.words i).get k)).1,
              (z ((d.words i).get k)).2 - (z ((d.words i).get leaf.fixed)).2)) := by
    cases hp : D.sineInputSlopeComponent H R (a i) (u i) with
    | none =>
      refine ⟨none, rfl, ?_⟩
      intro _ hv
      cases hv
    | some wc =>
      obtain ⟨wa, c⟩ := wc
      have hKi : K i = (sineSlope D.p wa.1 wa.2).smul c :=
        D.sineInputComponent_eq_sineSlope_of_some H R (a i) (u i) wa c hp
      obtain ⟨leaf, hw, ha, hc, ht⟩ :=
        wickHistory_exists_sineLeaf_of_inputProduct_ne_zero d h mask K s z i wa c hKi hprod
      refine ⟨some leaf, ?_, ?_⟩
      · simp [hw, ha, hc]
      · intro leaf' h'
        cases h'
        have hleaf : K i = (sineSlope D.p leaf.flavor leaf.axis).smul leaf.coefficient := by
          simpa only [hw, ha, hc] using hKi
        exact ⟨hleaf, ht, wickSineRelativeSupport_of_inputProduct_ne_zero d i leaf mask K s hleaf z hprod ht⟩
  choose L hL using exists_leaf
  exact ⟨L, hL⟩

/-- Complete labels can be fixed before summing positions. Either the
whole component sector vanishes or the same oriented leaves work for
every nonzero position in that sector. -/
theorem KernelChart.sineLeaves_or_zero_of_componentLabels (D : KernelChart)
    {j r q n : ℕ} [Nontrivial (Fin (r + 1))]
    (H : Hist (j + 1)) (R : KernelRoots D.p)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
    (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
    (s : ℝ) (α : Fin (q + q + n) → JetLeg) :
    let K i := D.sineInputComponent H R (a i) (u i)
    let F (x : Fin (q + q + n) → Pt) :=
      jetKernelOneStepInputProduct d (jetKernelOneStepMaskedInput d mask
        fun i => (K i).rescaleJets s) (fun k => (α k, x k))
    (∀ x, F x = 0) ∨ ∃ L : (i : Fin (r + 1)) → Option (WickSineLeaf d i),
      ∀ i, (L i).map (fun leaf => ((leaf.flavor, leaf.axis), leaf.coefficient)) =
          D.sineInputSlopeComponent H R (a i) (u i) ∧
        ∀ leaf, L i = some leaf →
          K i = (sineSlope D.p leaf.flavor leaf.axis).smul leaf.coefficient ∧
          (fun k : Fin 2 => α ((d.words i).get (Fin.cast leaf.length_eq.symm (leaf.order k)))) =
            jetQuadraticWord leaf.flavor JetMultiIndex.zero ∧
          ∀ x, F x ≠ 0 → wickSineRelativeSupport (some leaf)
            (fun k => (α ((d.words i).get k),
              x ((d.words i).get k) - x ((d.words i).get leaf.fixed))) := by
  intro K F
  by_cases hz : ∀ x, F x = 0
  · exact Or.inl hz
  · push Not at hz
    obtain ⟨x, hx⟩ := hz
    obtain ⟨L, hL⟩ := D.exists_sineLeaves_of_componentProduct_ne_zero H R d h mask a u
      s (fun k => (α k, x k)) hx
    refine Or.inr ⟨L, fun i => ⟨(hL i).1, ?_⟩⟩
    intro leaf hi
    obtain ⟨hK, htag, _⟩ := (hL i).2 leaf hi
    refine ⟨hK, htag, fun x' hx' => ?_⟩
    exact wickSineRelativeSupport_of_inputProduct_ne_zero d i leaf mask K s hK
      (fun k => (α k, x' k)) hx' htag

/-- Every slope child contributes exactly one shell power. It is
assigned to its moving contracted occurrence, whether that slot lies
on a selected line or in the residual determinant. -/
theorem wickSineAxis_power_product {r q n : ℕ}
    {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf d i)) (s : ℝ) :
    let f (k : Fin (q + q + n)) := (wickSineAxis L k).elim 1 (fun _ => s)
    ((∏ i : Fin q, f (Fin.castAdd n (Fin.castAdd q i))) *
      ∏ j : Fin q, f (Fin.castAdd n (Fin.natAdd q j))) =
        ∏ i, (L i).elim 1 (fun _ => s) := by
  intro f
  rw [← Fin.prod_univ_add (a := q) (b := q) (fun k => f (Fin.castAdd n k))]
  rw [← Fin.prod_trunc (f := f) (fun k => by
    simp only [f, wickSineAxis_retained, Option.elim_none])]
  rw [← d.wordSlotsEquiv.prod_comp f, Fintype.prod_sigma (fun i => f (d.wordSlotsEquiv i))]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hslot (k : Fin (d.words i).length) :
      f (d.wordSlotsEquiv ⟨i, k⟩) =
        ((L i).bind fun leaf => if k = leaf.moving then some leaf.axis else none).elim
          1 (fun _ => s) := congrArg (fun a : Option (Fin 2) => a.elim 1 (fun _ => s))
            (wickSineAxis_get L i k)
  simp_rw [hslot]
  cases hL : L i with
  | none => simp
  | some leaf =>
    rw [Finset.prod_eq_single leaf.moving]
    · simp
    · intro k _ hk
      simp [hk]
    · simp

end TiltedIsing.Impl.RG.Packet3
