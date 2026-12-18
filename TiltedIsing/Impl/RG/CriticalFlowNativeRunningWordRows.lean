-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningSupport
import Mathlib.Tactic

/-! # Summable positive Taylor rows on complete native Wick words -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The fixed-tuple incoming norm bounds the absolute spatial Wick rows
before summing any retained permutations or spatial positions
(§5.5.1 [`sec:bulk-sources`]). -/
private theorem runningSourceWickRows_summable_of_degreeRows
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order))) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    U.FiniteAt κ ρ s →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      ∀ n : {n : ℕ // 2 ≤ n}, Summable (T.runningSourceFixedRow j κ (n := n.val) (fun _ => True) e)) →
    ∀ {E : Finset CoefficientRgEdge} {r m : ℕ}
      (D : JetKernelOneStepColorDatum (r + 1)) (_hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
      (π : Equiv.Perm (Fin D.external)),
      Summable fun u : (Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin D.external → JetLeg × (ℤ × ℤ)) =>
        let α := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm
            (sourceRGPairing T.native T.shells j) D (fun _ => T.runningSourceInput j E t)
            α x (π, u.1, h)) e‖ := by
  classical
  intro s U hU hAnalytic hWord E r m D hm e h π
  let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
    Fintype.card {k : Fin m // o k = i}
  let labels (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :
      Fin (count o i) ≃ {k : Fin m // o k = i} := (Fintype.equivFin _).symm
  let root : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
  have hRows (o : Fin m → Fin (r + 1)) :
      Summable (T.runningSourceAllocationRow j κ D o (Subtype.val ∘ e) (count o) (labels o) h) := by
    have hChild (i : Fin (r + 1)) (hi : 0 < count o i) :
        Summable (T.runningSourceFixedRow j κ (n := D.degree i + 2)
          (jetKernelOneStepWordColorMask (D.color i)) (fun k => (e (labels o i k).val).val)) := by
      let tuple (k : Fin (count o i)) := (e (labels o i k).val).val
      have hFull := hWord hi.ne' tuple ⟨D.degree i + 2, by omega⟩
      exact (T.runningSourceFixedRow_colorSum_of_summable j κ tuple hFull).1 (D.color i)
    exact (T.runningSourceAllocation_histories_le_of_fixedRows j σ hσ hMarked hρ hCpoint G hpoint
      D o root (Subtype.val ∘ e) (count o) (labels o) hU hAnalytic hChild).1 h
  have hMass := (T.runningSourceWickMass_le_of_allocationRows j κ e D π h hAnalytic labels hRows).1
  have hs : (s ^ 2) ^ r ≠ 0 := pow_ne_zero _ (pow_ne_zero _ G.scale_pos.ne')
  have hMass' := hMass.mul_left ((s ^ 2) ^ r)⁻¹
  exact hMass'.congr (fun u => by
    change ((s ^ 2) ^ r)⁻¹ * (((s ^ 2) ^ r) * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul])

/-- The fixed-tuple incoming norm bounds the absolute spatial Wick rows
before summing any retained permutations or spatial positions
(§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickRows_summable_of_wordBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order))) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    U.FiniteAt κ ρ s →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable fun z : SourceRGFixedMarkWord => sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖coefficientRgSourceTupleReadout
          (fun E A => T.runningSourceInput j E A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖) →
    ∀ {E : Finset CoefficientRgEdge} {r m : ℕ}
      (D : JetKernelOneStepColorDatum (r + 1)) (_hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
      (π : Equiv.Perm (Fin D.external)),
      Summable fun u : (Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin D.external → JetLeg × (ℤ × ℤ)) =>
        let α := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t => sourceRGOutgoingWickTerm
            (sourceRGPairing T.native T.shells j) D (fun _ => T.runningSourceInput j E t)
            α x (π, u.1, h)) e‖ := by
  intro s U hU hAnalytic hWord
  refine T.runningSourceWickRows_summable_of_degreeRows j σ hσ hMarked hρ hCpoint G hpoint
    hU hAnalytic ?_
  intro m hm e
  exact ((T.runningSourceFixedWordMass_eq_degreeRows j κ hρ e).1.mp (hWord hm e)).1

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
