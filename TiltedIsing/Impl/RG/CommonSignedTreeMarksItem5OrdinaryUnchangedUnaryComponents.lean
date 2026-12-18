-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryChild

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RecursiveSibling
import Mathlib.Tactic

/-! # Component sum at an unchanged canonical unary label -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_sum_unary_components (S : Finset Item5InputComponent)
    (A : Item5InputComponent → ENNReal) :
    (∑ c ∈ Finset.univ.pi (fun _ : Fin 1 => S), A (c 0 (Finset.mem_univ _))) =
      ∑ c ∈ S, A c := by
  rw [Finset.sum_univ_pi]
  apply Finset.sum_bij (fun c _ => c 0)
  · intro c hc
    exact (Fintype.mem_piFinset.mp hc) 0
  · intro c _ d _ he
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact he
  · intro c hc
    exact ⟨fun _ => c, Fintype.mem_piFinset.mpr (fun _ => hc), rfl⟩
  · intro c _
    rfl

/-- The selected component sum on a complete ordinary unary label
has one regular predecessor and one local term. All contributing
components have the same signed Wick factor. -/
theorem item5_unmarkedUnary_sum_components_eq
    {D : KernelChart} {q n j : ℕ}
    (a : GaussianOccurrenceFamily (Fin 1) (q + q + n)) (h : ChannelIx a)
    (hdegree : 2 < (a.words 0).length)
    (H : Hist j) (hj : j ≠ 0) (hζ : 1 + KernelChart.z H ≠ 0)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (l : Fin n → JetLeg) (x : Fin n → Pt) (z : Fin (q + q) → JetLeg × Pt)
    (earlier : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff) (τ : ℝ)
    (keep : List (Option ℕ) → Prop) :
    let S := Item5CenteredState.selection D j []
    let addr (c : Item5InputComponent) : Item5CenteredUnmarkedAddress a [] :=
      ⟨fun u => u.elim0, h, z, fun _ _ => c⟩
    let slot := (addr .regular).childSlot l x 0
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let ζ := 1 + KernelChart.z H
    (∑ c ∈ Finset.univ.pi (fun _ : Fin 1 => S),
        let v : Item5CenteredUnmarkedAddress a [] := ⟨fun u => u.elim0, h, z, c⟩
        (v.addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F w) =
      ‖(addr .regular).wickFactor (D := D) H Γ mask g l x‖ₑ *
        (if mask 0 slot.legs then ‖ζ⁻¹ ^ (slot.degree / 2)‖ₑ *
          ((earlier slot).cutoffMass F w +
            if keep [some j] then ‖(D.item5OrdinaryUnaryOldLocal H).value
              slot.degree slot.legs slot.positions‖ₑ else 0)
         else 0) := by
  intro S addr slot w ζ
  let K := D.item5OrdinaryUnaryOldLocal H
  let kind := if D.loc = .taylor then Item5InputComponent.regular else .quartic
  let full := jetKernelOneStepOccurrences z l x
  have hReg : Item5InputComponent.regular ∈ S := by
    cases hD : D.loc <;> simp [S, hD, hj, Item5CenteredState.selection, Item5InputComponent.all]
  have hLoc : kind ∈ S := by
    cases hD : D.loc <;> simp [kind, S, hD, hj, Item5CenteredState.selection, Item5InputComponent.all]
  let m (c : Item5InputComponent) :=
    ((addr c).addressChildren (D := D) H Γ mask g l x earlier).cutoffMass F w
  have hcast (c : (i : Fin 1) → i ∈ (Finset.univ : Finset (Fin 1)) → Item5InputComponent) :
      c = fun _ _ => c 0 (Finset.mem_univ 0) := by
    funext i hi
    have he : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hC : (∑ c ∈ Finset.univ.pi (fun _ : Fin 1 => S),
      (Item5CenteredUnmarkedAddress.addressChildren (D := D) (a := a)
        (e := []) ⟨fun u => u.elim0, h, z, c⟩ H Γ mask g l x earlier).cutoffMass F w) =
      ∑ c ∈ S, m c := by
    refine Eq.trans (Finset.sum_congr rfl (fun c _ => ?_)) (item5_sum_unary_components S m)
    exact congrArg (fun c => (Item5CenteredUnmarkedAddress.addressChildren (D := D) (a := a)
      (e := []) ⟨fun u => u.elim0, h, z, c⟩ H Γ mask g l x earlier).cutoffMass F w) (hcast c)
  rw [hC]
  let M := mask 0 slot.legs
  let L := ‖K.value slot.degree slot.legs slot.positions‖ₑ
  let R := (earlier slot).cutoffMass F w
  let ν := ‖ζ⁻¹ ^ (slot.degree / 2)‖ₑ
  let W := ‖(addr .regular).wickFactor (D := D) H Γ mask g l x‖ₑ
  have hweight : w [some j] [] [] = if keep [some j] then 1 else 0 := by
    by_cases h : keep [some j] <;> simp [w, Item5AddressFamily.allSegmentsWeight, h]
  have hchild (c : Item5InputComponent) (hc : c ∈ S) :
      item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ [] c) 0 full =
        (none, if c = kind ∧ M then ζ⁻¹ ^ (slot.degree / 2) *
          K.value slot.degree slot.legs slot.positions else 0) :=
    item5_centeredChild_unary_of_selection a 0 hdegree mask H hj hζ Γ c hc full
  have hf (c : Item5InputComponent) (hc : c ∈ S) :
      (addr c).wickFactor (D := D) H Γ mask g l x =
        (addr .regular).wickFactor (D := D) H Γ mask g l x := by
    have ho (d : Item5InputComponent) (hd : d ∈ S) :
        (fun i => (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ
          (subword [] (addr d).1 i) ((addr d).2.2.2 i (Finset.mem_univ i))) i full).1) =
        fun _ => none := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      change (item5CenteredChild a mask ((Item5CenteredState.localState D).component H Γ [] d)
        0 full).1 = none
      exact congrArg Prod.fst (hchild d hd)
    unfold Item5CenteredUnmarkedAddress.wickFactor
    dsimp only
    rw [ho c hc, ho .regular hReg]
  have hm (c : Item5InputComponent) (hc : c ∈ S) :
      m c = W * ((if c = kind ∧ M then ν * L else 0) * w [some j] [] [] +
        if c = .regular ∧ M then ν * R else 0) := by
    have he := (addr c).cutoffMass_unary_child (D := D) H hj Γ mask g l x earlier F τ keep
    dsimp only at he
    rw [hf c hc] at he
    have hc' := congrArg Prod.snd (hchild c hc)
    change m c = _
    rw [show m c = W * (‖(item5CenteredChild a mask
          ((Item5CenteredState.localState D).component H Γ [] c) 0 full).2‖ₑ * w [some j] [] [] +
            if c = .regular ∧ M then ν * R else 0) from he, hc']
    by_cases hh : c = kind ∧ M <;> simp only [hh, true_and, ite_true, ite_false, enorm_mul, enorm_zero, ν, L]
  calc
    (∑ c ∈ S, m c) = ∑ c ∈ S, W * ((if c = kind ∧ M then ν * L else 0) * w [some j] [] [] +
        if c = .regular ∧ M then ν * R else 0) := Finset.sum_congr rfl hm
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      change _ = W * (if M then ν * (R + if keep [some j] then L else 0) else 0)
      by_cases hp : M
      · simp only [hp, and_true, ite_true, Finset.sum_ite_eq', hReg, hLoc, hweight]
        by_cases ht : keep [some j] <;> simp only [ht, ite_true, ite_false, mul_one, mul_zero, zero_add,
          add_zero, mul_add] <;> try ac_rfl
      · simp only [hp, and_false, ite_false, Finset.sum_const_zero, zero_mul, add_zero]

end TiltedIsing.Impl.RG.Packet3
