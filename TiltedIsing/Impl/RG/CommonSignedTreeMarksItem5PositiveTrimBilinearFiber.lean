-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimIdentityMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimColumn
import Mathlib.Tactic

/-! # Forward enumeration of selected singleton bilinear columns -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5RelativeSourceSlot

/-- The relative singleton bilinear with a specified ordered field word. -/
def bilinear (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt) :
    Item5RelativeSourceSlot 0 := ⟨0, (x, e), l⟩

/-- Both probes in the localized sector are the literal bilinear probes. -/
theorem relativeTrimProbe_bilinear (D : KernelChart) (j : ℕ)
    (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (π : Equiv.Perm (Fin 2)) (i : Unit ⊕ ((Fin 2 → Pt) × Fin 2 × Fin 2 × Pt)) :
    (bilinear e l x).relativeTrimProbe D j (.inr (π, i)) =
      Item5SourceTrimAddress.bilinearProbe D (j + 1) (e.val 0) l x π i := by
  rfl

/-- The derivative carry reads the permuted original word. -/
theorem trimInput_bilinear_derivative (D : KernelChart) (j : ℕ)
    (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (π : Equiv.Perm (Fin 2)) :
    (bilinear e l x).trimInput D j (.inr (π, .inl ())) =
      bilinear e (l ∘ π) (x ∘ π) := by
  rfl

/-- A sample reads its labelled zero-jet input at the stored sample
request positions. The relative source anchor is zero. -/
theorem trimInput_bilinear_sample (D : KernelChart) (j : ℕ)
    (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x y₀ : Fin 2 → Pt)
    (π : Equiv.Perm (Fin 2)) (i a : Fin 2) (y : Pt) :
    (bilinear e l x).trimInput D j (.inr (π, .inr (y₀, i, a, y))) =
      bilinear e (fun k => ((l (π k)).1, JetMultiIndex.zero)) y₀ := by
  change bilinear e (fun k => ((l (π k)).1, JetMultiIndex.zero))
    (fun k => y₀ k + anchor (e.val 0)) = _
  simp only [e.property, add_zero]

/-- The nonzero sample coefficient determines its output fields and
jets uniquely, given the input and the original exterior permutation. -/
theorem bilinear_sample_output_of_ne_zero (D : KernelChart) (j : ℕ)
    (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x y₀ : Fin 2 → Pt)
    (π : Equiv.Perm (Fin 2)) (i a : Fin 2) (y : Pt)
    (h : ((bilinear e l x).relativeTrimProbe D j (.inr (π, .inr (y₀, i, a, y)))).weight ≠ 0) :
    let inputLegs k := ((l (π k)).1, JetMultiIndex.zero)
    let out := Item5SourceTrimAddress.bilinearSampleOutput 0 (Prod.fst ∘ inputLegs) y₀ i a y
    l = out.1 ∘ π.symm ∧ x = out.2 ∘ π.symm := by
  intro inputLegs out
  rw [relativeTrimProbe_bilinear] at h
  have hgate : (sourceBilinearUnit i a, sourceBilinearSample y₀ i y) =
      ((fun k => (l (π k)).2), (fun k => x (π k) - anchor (e.val 0))) := by
    by_contra hn
    exact h (by simp only [Item5SourceTrimAddress.bilinearProbe, ite_eq_right hn, mul_zero])
  have hl := congrArg Prod.fst hgate
  have hx := congrArg Prod.snd hgate
  constructor
  · funext k
    apply Prod.ext
    · change (l k).1 = (l (π (π.symm k))).1
      rw [Equiv.apply_symm_apply]
    · simpa only [out, Item5SourceTrimAddress.bilinearSampleOutput, Function.comp_apply,
        Equiv.apply_symm_apply] using (congrFun hl (π.symm k)).symm
  · funext k
    have he := congrFun hx (π.symm k)
    simp only [e.property, Equiv.apply_symm_apply, sub_zero] at he
    simpa only [out, Item5SourceTrimAddress.bilinearSampleOutput, Function.comp_apply, add_zero] using he.symm

end Item5RelativeSourceSlot

end TiltedIsing.Impl.RG.Packet3
