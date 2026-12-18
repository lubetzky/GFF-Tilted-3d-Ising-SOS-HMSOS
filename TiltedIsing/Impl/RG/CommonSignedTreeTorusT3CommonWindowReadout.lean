-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3CommonWindowBBF
import Mathlib.Tactic

/-! # The finite signed vertex readout on a common internal window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem finiteContraction_window_add_complement
    {X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (JetLeg × X) → (JetLeg × X) → ℂ)
    [DecidableEq (Fin (q + q) → JetLeg × X)]
    {P S : Finset (Fin (q + q) → JetLeg × X)} (hP : P ⊆ S)
    (K : (i : Fin s) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → X) → ℂ) (α : Fin n → JetLeg) (x : Fin n → X) :
    jetKernelOneStepFiniteContraction a g S K α x =
      jetKernelOneStepFiniteContraction a g P K α x +
        jetKernelOneStepFiniteContraction a g (S \ P) K α x := by
  simp only [jetKernelOneStepFiniteContraction_apply]
  let f (z : Fin (q + q) → JetLeg × X) :=
    jetKernelOneStepInputProduct a K (jetKernelOneStepOccurrences z α x) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
  exact ((add_comm (∑ z ∈ P, f z) (∑ z ∈ S \ P, f z)).trans
    (Finset.sum_sdiff hP (f := f))).symm

/-- Isolating a projected internal window preserves the original
quotient weights of all assignments in its complement. -/
theorem physicalT3FiniteQuotientContraction_eq_window_add_complement
    (T : RGTorusShape) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    {P S : Finset (Fin (q + q) → JetLeg × Q[T])} (hP : P ⊆ S)
    (g : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (K : (i : Fin (s + 1)) → SourceWord → (Fin (a.words i).length → JetLeg × Q[T]) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Q[T]) :
    physicalT3FiniteQuotientContraction Γ[T] a word S g K α x =
      physicalT3FiniteQuotientContraction Γ[T] a word P g K α x +
        physicalT3FiniteQuotientContraction Γ[T] a word (S \ P) g K α x := by
  simp only [physicalT3FiniteQuotientContraction, jetKernelOneStepAlternating,
    finiteContraction_window_add_complement a g hP, mul_add, Finset.sum_add_distrib]

/-- Isolating the same plane window preserves each original plane
assignment outside it, with that assignment's own BBF value. -/
theorem physicalT3PlaneFiniteVertex_eq_window_add_complement
    {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n)) (word : SourceWord)
    {P S : Finset (Fin (q + q) → JetLeg × Pt)} (hP : P ⊆ S)
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : Fin (s + 1) → SourceWord → Raw) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    physicalT3PlaneFiniteVertex a word S mask g U α x =
      physicalT3PlaneFiniteVertex a word P mask g U α x +
        physicalT3PlaneFiniteVertex a word (S \ P) mask g U α x := by
  simp only [physicalT3PlaneFiniteVertex, jetKernelOneStepAlternating,
    finiteContraction_window_add_complement a g hP, mul_add, Finset.sum_add_distrib]

/-- Compare independently evaluated quotient and plane finite contractions.
The upper quotient window is the projection of the pinned plane window.
Both use their own complete child coefficients and their own channel
matrices. Child coefficients can include arbitrary lower shell history
at their original allocated source and ordered spatial slots. -/
theorem physicalT3FiniteCommonWindowSub_eq_sum_changes
    (T : RGTorusShape) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) {word lifted : SourceWord}
    (hw : word.length = lifted.length)
    (P : Finset (Fin (q + q) → JetLeg × Pt)) (root : Pt)
    (hshort : ∀ z ∈ P, ∀ j, momentumNorm (rgIntegerDisplacement
      (torusFirstStepModeCoordinates.symm ((z j).2 - root))) < vacuumTreeSystole T / 4)
    (mask : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (gN : (JetLeg × Q[T]) → (JetLeg × Q[T]) → ℂ)
    (gP : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (UN : SourceWord → PhysicalT3AbsoluteQuotientWord Γ[T] → ℂ)
    (UP : SourceWord → Raw) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let N := physicalT3ProjectInternalWindow T P
    let KN (i : Fin (s + 1)) (w : SourceWord) (v : Fin (a.words i).length → JetLeg × Q[T]) :=
      if mask i (Prod.fst ∘ v) then UN w ⟨_, v⟩ else 0
    let KP (i : Fin (s + 1)) (w : SourceWord) (v : Fin (a.words i).length → JetLeg × Pt) :=
      if mask i (Prod.fst ∘ v) then UP w _ (Prod.fst ∘ v) (Prod.snd ∘ v) else 0
    physicalT3FiniteQuotientContraction Γ[T] a word N gN KN α (fun j => (x j : Q[T])) -
      physicalT3PlaneFiniteVertex a lifted P mask gP (fun _ => UP) α x =
    ∑ v : PhysicalT3ProductionVertex a lifted P,
      let y := physicalT3PlaneChildWord α x v
      let K (i : Fin (s + 1)) := KN i (subword word (v.1 ∘ finCongr hw) i)
        (physicalT3QuotientLeg Γ[T] ∘ y i)
      let L (i : Fin (s + 1)) := KP i (subword lifted v.1 i) (y i)
      let CN := jetKernelOneStepCovariance
        (fun l r => gN (physicalT3QuotientLeg Γ[T] l) (physicalT3QuotientLeg Γ[T] r))
        v.2.2.1.val
      let CP := jetKernelOneStepCovariance gP v.2.2.1.val
      let H := physicalT3UpperBBFHistory v
      let sign := a.wickSign * (contractionHistorySign v.2.2.2.2.val : ℂ)
      let prefactor := physicalT3CutoffVertexFactor lifted v.1 v.2.1 *
        jetKernelOneStepDatumNormalization a
      ∑ j : H.Change, prefactor * H.changeRow sign K L CN CP j := by
  intro N KN KP
  let xQ (j : Fin n) := (x j : Q[T])
  let e := physicalT3PlaneUpperWindowEquiv Γ[T] a hw (physicalT3ShortInternalWindowEquiv T P root hshort)
  let amp (p : PhysicalT3ProductionVertex a word (physicalT3QuotientWindow Γ[T] N)) :=
    let d := physicalT3QuotientProductionEquiv Γ[T] a word N p
    let u := physicalT3CutoffVertexEquiv a word (physicalT3QuotientWindow Γ[T] N)
      α (fun j => (xQ j).out) p
    (physicalT3CutoffVertexFactor word p.1 p.2.1 * jetKernelOneStepDatumNormalization a *
      renormalizedVertexBBFChannel a (jetKernelOneStepCovariance gN d.2.2.1.val)
        p.2.2.2.1.val p.2.2.2.2.val) *
      ∏ i, KN i (subword word p.1 i) (physicalT3QuotientLeg Γ[T] ∘ u.children i)
  have hN : physicalT3FiniteQuotientContraction Γ[T] a word N gN KN α xQ =
      ∑ v : PhysicalT3ProductionVertex a lifted P, amp (e v) :=
    (physicalT3FiniteQuotientContraction_eq_productionSum Γ[T] a heven word N gN KN α xQ).trans
      (e.sum_comp amp).symm
  have hP : physicalT3PlaneFiniteVertex a lifted P mask gP (fun _ => UP) α x =
      ∑ v : PhysicalT3ProductionVertex a lifted P,
        physicalT3PlaneVertexFactor gP v * ∏ i, KP i (subword lifted v.1 i)
          (physicalT3PlaneChildWord α x v i) := by
    rw [physicalT3PlaneFiniteVertex_const, physicalT3FiniteNativeContraction_eq_productionSum a heven]
    apply Finset.sum_congr rfl
    intro v _
    simp only [physicalT3ProductionVertexWeight, physicalT3PlaneVertexFactor,
      jetKernelOneStepInputProduct, sourceRGRawMaskedInput, physicalT3PlaneChildWord,
      physicalT3PlaneOccurrences, KP]
    ac_rfl
  change physicalT3FiniteQuotientContraction Γ[T] a word N gN KN α xQ - _ = _
  rw [hN, hP, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ =>
    physicalT3CommonWindowBBF_sub_eq_sum_changes T a hw P root hshort α x gN gP KN KP v

end TiltedIsing.Impl.RG.Packet3

