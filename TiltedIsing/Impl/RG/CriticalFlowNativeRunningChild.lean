-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningChannel
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedChannel
import Mathlib.Tactic

/-! # Fixed-tuple child budgets for the native running field -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The derivative-weighted native field at fixed physical marks, restricted
to one mask on the ordered fermion labels. -/
@[expose] noncomputable def runningSourceFixedRow (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (κ : ℝ) {n m : ℕ} (mask : (Fin n → JetLeg) → Prop)
    (e : Fin m → CoefficientRgEdge) (z : Fin n → JetLeg × (ℤ × ℤ)) : ℝ := by
  classical
  exact
    let s := infraredScale T.native.shell j
    let α := fun k => (z k).1
    let x := fun k => (z k).2
    if mask α then s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x e *
      ‖coefficientRgSourceTupleReadout (fun E A => T.runningSourceInput j E A n α x) e‖
    else 0

theorem runningSourceFixedRow_nonneg (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {n m : ℕ} (mask : (Fin n → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge)
    (z : Fin n → JetLeg × (ℤ × ℤ)) : 0 ≤ T.runningSourceFixedRow j κ mask e z := by
  have hs : 0 < infraredScale T.native.shell j := div_pos T.native.shell.dStar.property (by positivity)
  dsimp only [runningSourceFixedRow, sourceRGFixedMarkOutgoingWeight]
  split_ifs <;> positivity

/-- Fixed physical source labels determine the common shift in a marked
child. With no marks the pinned row is the ordinary native input and is
controlled by its masked degree norm (Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem runningSourceChild_pinnedMass_of_fixedRow
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    {n m : ℕ} (degree : ℕ) (hn : n = degree + 2) (pivot : Fin n)
    (mask : (Fin n → JetLeg) → Prop) (e : Fin m → CoefficientRgEdge)
    (hA : ∀ E α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0)
    (hRow : 0 < m → Summable (T.runningSourceFixedRow j κ mask e)) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    U.FiniteAt κ ρ s →
    let I := {z : Fin n → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0} × (Fin m → ℤ × ℤ)
    let eligible : Set I := {v | ∃ t : ℤ × ℤ, ∀ k, v.2 k = selectedPatchFourierCoord (e k).1 + t}
    let row := eligible.indicator (fun v : I =>
      T.runningSourceFixedRow j κ mask (fun k => (selectedPatchFourierCoord (v.2 k), (e k).2)) v.1.val)
    Summable row ∧ (∑' v, row v) ≤ (n.factorial : ℝ) *
      (if m = 0 then (U.maskedDegreeNorm κ s degree (fun α => mask (α ∘ Fin.cast hn))).toReal
      else (∑' v, T.runningSourceFixedRow j κ mask e v) / (n.factorial : ℝ)) := by
  classical
  intro s U hU I eligible row
  by_cases hm : m = 0
  · subst m
    subst n
    let P := {z : Fin (degree + 2) → JetLeg × (ℤ × ℤ) // (z pivot).2 = 0}
    let eqv : I ≃ P := Equiv.prodUnique _ _
    let f (z : P) :=
      ‖if mask (fun k => (z.val k).1) then (U.rescaleJets s).value (degree + 2)
          (fun k => (z.val k).1) (fun k => (z.val k).2) else 0‖ *
        Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range fun k => rgIntegerDisplacement (z.val k).2)))
    have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
    have he : row = f ∘ eqv := by
      funext z
      have hmem : z ∈ eligible := ⟨0, fun k => k.elim0⟩
      simp only [row, Set.indicator_of_mem hmem, runningSourceFixedRow,
        sourceRGFixedMarkOutgoingWeight, Set.range_eq_empty, Set.union_empty, Function.comp_apply]
      rw [show (fun k : Fin 0 => (selectedPatchFourierCoord (z.2 k), (e k).2)) =
        (Fin.elim0 : Fin 0 → CoefficientRgEdge) from Subsingleton.elim _ _]
      change _ = f z.1
      have hsup : coefficientRgSourceTupleSupport (Fin.elim0 : Fin 0 → CoefficientRgEdge) = ∅ := by
        ext a
        simp [coefficientRgSourceTupleSupport]
      have hz := T.runningSourceInput_zero j ∅
      rw [← hsup] at hz
      simp only [coefficientRgSourceTupleReadout, coefficientRgSourceTaylorReadout,
        Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply, hz]
      dsimp only [f, JetKernel.rescaleJets]
      by_cases hmask : mask (fun k => (z.1.val k).1)
      · simp only [hmask, ite_true, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hs]
        ring
      · simp only [hmask, ite_false, norm_zero, zero_mul]
    rw [he]
    have h := hU.maskedDegree_pinnedSourceMass_le hκ hρ hs degree pivot mask
    exact ⟨eqv.summable_iff.mpr h.1, (eqv.tsum_eq f).trans_le (by
      simpa only [ite_true, Function.comp_def, Fin.cast_eq_self, f] using h.2)⟩
  · let pin : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
    have h := T.runningSourceTuple_pinned_mass_of_fixedMarks σ hσ hMarked j κ pivot pin mask e hA
    change (Summable row ↔ Summable (T.runningSourceFixedRow j κ mask e)) ∧
      (∑' v, row v) = ∑' v, T.runningSourceFixedRow j κ mask e v at h
    rw [h.1, h.2, ite_eq_right hm, mul_div_cancel₀ _ (by positivity : (n.factorial : ℝ) ≠ 0)]
    exact ⟨hRow (Nat.pos_of_ne_zero hm), le_rfl⟩

/-- Casting the field degree preserves the weighted source row and its
sum under the corresponding reindexing of field words. -/
theorem runningSourceFixedRow_cast (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {n n' m : ℕ} (h : n = n') (mask : (Fin n → JetLeg) → Prop)
    (e : Fin m → CoefficientRgEdge) :
    let row := T.runningSourceFixedRow j κ mask e
    let castRow := T.runningSourceFixedRow j κ (fun α => mask (α ∘ Fin.cast h)) e
    (Summable row ↔ Summable castRow) ∧ (∑' z, row z) = ∑' z, castRow z := by
  subst n'
  simp only [Function.comp_def, Fin.cast_eq_self, and_self]

/-- Complete color words partition the positive fixed-tuple mass. The
factorial is common to every fiber and no additional color factor enters
the majorant. -/
theorem runningSourceFixedRow_colorSum_of_summable
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ : ℝ)
    {n m : ℕ} (e : Fin m → CoefficientRgEdge) :
    let all := T.runningSourceFixedRow j κ (n := n) (fun _ => True) e
    let row (b : Fin n → Bool) := T.runningSourceFixedRow j κ (jetKernelOneStepWordColorMask b) e
    Summable all →
    (∀ b, Summable (row b)) ∧
      (∑ b, (∑' z, row b z) / (n.factorial : ℝ)) = (∑' z, all z) / (n.factorial : ℝ) := by
  classical
  intro all row hAll
  let color (z : Fin n → JetLeg × (ℤ × ℤ)) (k : Fin n) := decide ((z k).1.1.val % 2 = 0)
  have hRow (b) (z) : row b z = if color z = b then all z else 0 := by
    have h := jetKernelOneStepWordColorMask_iff b (fun k => (z k).1)
    simp only [row, all, runningSourceFixedRow, ite_true, h, color]
  have hnn (z) : 0 ≤ all z := T.runningSourceFixedRow_nonneg j κ (fun _ => True) e z
  have hS (b) : Summable (row b) := hAll.of_nonneg_of_le
    (fun z => by rw [hRow]; split_ifs; exacts [hnn z, le_rfl])
    (fun z => by rw [hRow]; split_ifs; exacts [le_rfl, hnn z])
  refine ⟨hS, ?_⟩
  rw [← Finset.sum_div, ← Summable.tsum_finsetSum (fun b _ => hS b)]
  congr 1
  apply tsum_congr
  intro z
  simp [hRow]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

