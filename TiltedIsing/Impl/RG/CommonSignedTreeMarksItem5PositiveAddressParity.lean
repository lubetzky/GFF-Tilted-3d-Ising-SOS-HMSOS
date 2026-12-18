-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimIdentity

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass

/-! # Even degree support of the original positive remainder occurrences -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem sourceOdd_ne_two {n : ℕ} (h : ¬ Even n) : n ≠ 2 := by
  intro hn
  subst n
  exact h ⟨1, rfl⟩

private theorem Item5RemainderSlot.trimFamily_odd_source_mass (D : KernelChart) (j : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) (F : Item5Cutoff)
    (e : CoefficientRgEdge) (es : List CoefficientRgEdge) (n : ℕ) (l : Fin n → JetLeg)
    (x : Fin n → Pt) (hn : ¬ Even n)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let p : Item5RemainderSlot := ⟨e :: es, n, l, x⟩
    (p.trimFamily D j A).cutoffMass F w = (A p).cutoffMass F w := by
  intro p
  have hg : ¬ (es = [] ∧ n = 2) := fun h => sourceOdd_ne_two hn h.2
  simp only [p, trimFamily, Item5AddressFamily.cutoffMass_bind, probeWindow, Item5SourceTrimAddress.window,
    ite_eq_right hg, Finset.sum_singleton, canonicalProbe, Item5SourceTrimAddress.probe,
    Item5AddressFamily.cutoffMass_scale, enorm_one, one_mul]

private theorem Item5CenteredState.prepared_odd_positive_local_eq_zero
    {D : KernelChart} {j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (e : CoefficientRgEdge) (es : List CoefficientRgEdge)
    {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) (hn : ¬ Even n) :
    (localState D).prepared H Γ (e :: es) n l x = 0 := by
  cases es with
  | nil =>
    rw [prepared_singleton_localState]
    split
    · rfl
    · simp [sourceLocal, liftBilinear, sourceRGRawSector, sourceOdd_ne_two hn]
  | cons f fs =>
    simp [prepared, localState, KernelChart.sourceInput, sourceRGRawNormalize, sourceRGRawAdd]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

private theorem sourceOdd_initial_read_eq_zero (X : Item5PrimitivePrefix D) (hX : SourceLaw X.initial)
    (e : CoefficientRgEdge) (es : List CoefficientRgEdge) (n : ℕ) (l : Fin n → JetLeg)
    (x : Fin n → Pt) (hn : ¬ Even n) :
    (⟨e :: es, n, l, x⟩ : Item5RemainderSlot).read ⟨X.ordinary, X.initial⟩ = 0 := by
  change X.initial (e, es) n l x = 0
  exact (hX (e, es) n l x).2 (fun h => hn h.2.1)

/-- Untouched positive predecessor occurrences have zero mass in odd
fermion degree on every original cutoff. -/
theorem addressRemainder_positive_cutoffMass_eq_zero_of_odd (X : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial) (j : ℕ) (e : CoefficientRgEdge) (es : List CoefficientRgEdge)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) (hn : ¬ Even n)
    (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let p : Item5RemainderSlot := ⟨e :: es, n, l, x⟩
    (X.addressRemainder j p).cutoffMass F w = 0 := by
  intro p
  have hw : p.word ≠ [] := List.cons_ne_nil _ _
  induction j with
  | zero =>
    have hread := X.sourceOdd_initial_read_eq_zero hX e es n l x hn
    rw [addressRemainder, ite_eq_right hw]
    simp only [p, Item5AddressFamily.cutoffMass, Item5AddressFamily.withEndpointLinks,
      Item5AddressFamily.single, hread, enorm_zero, zero_mul, Finset.sum_const_zero]
  | succ j ih =>
    rw [addressRemainder_succ_eq_trimFamily, Item5RemainderSlot.trimFamily_odd_source_mass D j _ F e es n l x hn]
    rw [addressField, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro c _
    cases c
    · rw [Item5CarryPart.addressFamily, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      intro i _
      rcases i with _ | _
      · dsimp only [p] at ih
        simp only [Item5AddressFamily.cutoffMass_scale, ih, mul_zero]
      · have hL := Item5CenteredState.prepared_odd_positive_local_eq_zero
          (D := D) (fun i : Fin (j + 1) => X.history i.val) (X.source j) e es l x hn
        change (Item5AddressFamily.single ((Item5CenteredState.localState D).prepared
          (fun i : Fin (j + 1) => X.history i.val) (X.source j) (e :: es) n l x)).cutoffMass F w = 0
        simp only [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, hL, enorm_zero,
          zero_mul, Finset.sum_const_zero]
    · rw [addressFieldRows, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      intro π _
      rw [Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind]
      refine mul_eq_zero.mpr (Or.inr ?_)
      apply Finset.sum_eq_zero
      intro i _
      have he : i.1.datum.external = n := i.1.external_eq
      exact (hn (he ▸ i.1.datum.external_even)).elim

/-- Every odd-degree positive occurrence in the marked prefix has zero
mass, including the original ratio and local carry labels. -/
theorem addressRemainderChange_positive_cutoffMass_eq_zero_of_odd (X Y : Item5PrimitivePrefix D)
    (hX : SourceLaw X.initial) (hY : SourceLaw Y.initial) (j : ℕ)
    (e : CoefficientRgEdge) (es : List CoefficientRgEdge) (n : ℕ) (l : Fin n → JetLeg)
    (x : Fin n → Pt) (hn : ¬ Even n) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    let p : Item5RemainderSlot := ⟨e :: es, n, l, x⟩
    (X.addressRemainderChange Y j p).cutoffMass F w = 0 := by
  intro p
  induction j with
  | zero =>
    have hx := X.sourceOdd_initial_read_eq_zero hX e es n l x hn
    have hy := Y.sourceOdd_initial_read_eq_zero hY e es n l x hn
    rw [addressRemainderChange]
    simp only [p, Item5AddressFamily.cutoffMass, Item5AddressFamily.withEndpointLinks,
      Item5AddressFamily.single, hx, hy, sub_zero, enorm_zero, zero_mul, Finset.sum_const_zero]
  | succ j ih =>
    rw [addressRemainderChange_succ_eq_trimFamily,
      Item5RemainderSlot.trimFamily_odd_source_mass D j _ F e es n l x hn]
    rw [addressFieldChange, Item5AddressFamily.cutoffMass_bind]
    apply Finset.sum_eq_zero
    intro c _
    cases c
    · rw [Item5CarryMark.addressFamily, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      intro i _
      rcases i with _ | (_ | _)
      · dsimp only [p] at ih
        simp only [Item5AddressFamily.cutoffMass_scale, ih, mul_zero]
      · have hXmass := X.addressRemainder_positive_cutoffMass_eq_zero_of_odd hX j e es n l x hn F w
        simp only [Item5AddressFamily.cutoffMass_scale, hXmass, mul_zero]
      · have hx := Item5CenteredState.prepared_odd_positive_local_eq_zero
          (D := D) (fun i : Fin (j + 1) => X.history i.val) (X.source j) e es l x hn
        have hy := Item5CenteredState.prepared_odd_positive_local_eq_zero
          (D := D) (fun i : Fin (j + 1) => Y.history i.val) (Y.source j) e es l x hn
        simp only [Item5AddressFamily.cutoffMass, Item5AddressFamily.single, hx, hy,
          sub_zero, enorm_zero, zero_mul, Finset.sum_const_zero]
    · rw [addressFieldMarks, Item5AddressFamily.cutoffMass_bind]
      apply Finset.sum_eq_zero
      intro π _
      rw [Item5AddressFamily.cutoffMass_scale, Item5AddressFamily.cutoffMass_bind]
      refine mul_eq_zero.mpr (Or.inr ?_)
      apply Finset.sum_eq_zero
      intro i _
      have he : i.1.datum.external = n := i.1.external_eq
      exact (hn (he ▸ i.1.datum.external_even)).elim

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
