-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningWickBound
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import Mathlib.Tactic

/-! # The connecting weight at a two-source native merger -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- In the compensated native Wick rows, a pair assigned to distinct
children gains the connecting exponential at the receiving scale.
A pair in one child uses the incoming spatial rate. The allocation is
by labelled slots, so the same estimate includes coincident edges
(§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickMass_le_of_twoSourceMerger
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    {r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin 2 → E)
    (D : JetKernelOneStepColorDatum (r + 1)) (π : Equiv.Perm (Fin D.external))
    (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
    (hA : ∀ G n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j G A n α z) 0) :
    let s := infraredScale T.native.shell j
    let ec := Subtype.val ∘ e
    let split (o : Fin 2 → Fin (r + 1)) := 2 ≤ (Finset.univ.image o).card
    let κAlloc (o : Fin 2 → Fin (r + 1)) := if split o then 2 * κ else κ
    let t := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)
    let amp (o : Fin 2 → Fin (r + 1)) := if split o then Real.exp (-t) else 1
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) :=
      Fintype.card {k : Fin 2 // o k = i}
    ∀ labels : ∀ o i, Fin (count o i) ≃ {k : Fin 2 // o k = i},
    let row (o : Fin 2 → Fin (r + 1)) :=
      T.runningSourceAllocationRow j (κAlloc o) D o ec (count o) (labels o) h
    (∀ o, Summable (row o)) →
    let mass (u : (Fin (D.pairs + D.pairs) → JetLeg × (ℤ × ℤ)) ×
        (Fin D.external → JetLeg × (ℤ × ℤ))) :=
      let a := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * (s ^ jetWordOrder a * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun A =>
          sourceRGOutgoingWickTerm (sourceRGPairing T.native T.shells j) D
            (fun _ => T.runningSourceInput j E A) a x (π, u.1, h)) e‖)
    Summable mass ∧ (∑' u, mass u) ≤
      ∑ o, ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) *
        (amp o * ∑' z, row o z) := by
  classical
  intro s ec split κAlloc t amp count labels row hRows mass
  have hs : 0 ≤ s := div_nonneg T.native.shell.dStar.property.le (by positivity)
  have hWeight (o : Fin 2 → Fin (r + 1)) (x : Fin D.external → ℤ × ℤ) :
      sourceRGFixedMarkOutgoingWeight κ s x ec ≤
        amp o * sourceRGFixedMarkOutgoingWeight (κAlloc o) s x ec := by
    by_cases ho : split o
    · simp only [κAlloc, amp, ho, ite_true]
      have hw := sourceRGFixedMarkOutgoingWeight_mul_mergerReserve_le hκ hs x ec
      change sourceRGFixedMarkOutgoingWeight κ s x ec * Real.exp t ≤ _ at hw
      calc
        _ = Real.exp (-t) * (sourceRGFixedMarkOutgoingWeight κ s x ec * Real.exp t) := by
          rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hw (Real.exp_nonneg _)
    · simp only [κAlloc, amp, ho, ite_false, one_mul, le_refl]
  have hAmp (o) : 0 ≤ amp o := by unfold amp; split_ifs <;> positivity
  let low (o : Fin 2 → Fin (r + 1)) :=
    T.runningSourceAllocationRow j κ D o ec (count o) (labels o) h
  have hDom (o) (z) : 0 ≤ low o z ∧ low o z ≤ amp o * row o z := by
    constructor
    · unfold low runningSourceAllocationRow sourceRGFixedMarkOutgoingWeight
      positivity
    · dsimp only [low, row, runningSourceAllocationRow]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hWeight o _) (pow_nonneg (sq_nonneg _) _))
        (by positivity)).trans_eq (by ring)
  have hLow (o) : Summable (low o) :=
    ((hRows o).mul_left (amp o)).of_nonneg_of_le
      (fun z => (hDom o z).1) (fun z => (hDom o z).2)
  have hBound := T.runningSourceWickMass_le_of_allocationRows j κ e D π h hA labels hLow
  refine ⟨hBound.1, hBound.2.trans ?_⟩
  apply Finset.sum_le_sum
  intro o _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← tsum_mul_left]
  exact (hLow o).tsum_le_tsum (fun z => (hDom o z).2) ((hRows o).mul_left (amp o))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
