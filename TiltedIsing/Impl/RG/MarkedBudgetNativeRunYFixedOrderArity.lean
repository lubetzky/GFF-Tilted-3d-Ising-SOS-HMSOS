-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningCounted
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkAllocation
import Mathlib.Tactic

/-! # Branching arities for one fixed source order -/

public section

namespace TiltedIsing.Impl.RG

/-- At a fixed source order the marked child masses only need to be finite
at the finitely many subword orders. A temporary source radius makes the
counted all-orders bound available without a smallness premise on those
marked masses. The original order is recovered by dividing by its radius power. -/
theorem sourceRGFixedMarkAllocationRow_summable_arity_of_fixedOrder
    {θ u lam : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u) (hlam : 0 ≤ lam)
    (hsmall : lam / 2 * u < 1) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    {m : ℕ} (hm : 0 < m) :
    Summable fun r : ℕ =>
      ((lam / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        sourceRGFixedMarkAllocationRow θ u b (r + 2) m := by
  classical
  let B := ∑ n ∈ Finset.range (m + 1), b n
  have hB : 0 ≤ B := Finset.sum_nonneg fun n _ => hb n
  let gap := 1 - lam / 2 * u
  have hg : 0 < gap := sub_pos.mpr hsmall
  let C := lam / 2 * θ * B
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  let q := min 1 (gap / (2 * (1 + C)))
  have hq : 0 < q := lt_min zero_lt_one (div_pos hg (by positivity))
  have hq₁ : q ≤ 1 := min_le_left _ _
  have hqc : q * C < gap := by
    have hbound : q * (2 * (1 + C)) ≤ gap :=
      (le_div_iff₀ (by positivity)).mp (min_le_right (1 : ℝ) (gap / (2 * (1 + C))))
    nlinarith [mul_nonneg hq.le hC]
  let c (n : ℕ) := if n ≤ m then b n else 0
  let bq (n : ℕ) := c n * q ^ n
  have hbq (n : ℕ) : 0 ≤ bq n := by
    unfold bq c
    split_ifs
    · exact mul_nonneg (hb n) (pow_nonneg hq.le n)
    · simp only [zero_mul, le_refl]
  have hbqSum : Summable fun n : ℕ => bq (n + 1) := by
    apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
    intro n hn
    have hnm : ¬ n + 1 ≤ m := by
      have := mt Finset.mem_range.mpr hn
      omega
    simp [bq, c, hnm]
  have htotal : (∑' n : ℕ, bq (n + 1)) ≤ q * B := by
    rw [tsum_eq_sum (s := Finset.range m)]
    · unfold B
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum_of_injOn (fun n => n + 1) ?_ ?_ ?_ ?_
      · intro a _ b _ hab
        exact Nat.add_right_cancel hab
      · intro n hn
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
        exact Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hi))
      · intro n hn
        have hnm := Nat.succ_le_of_lt (Finset.mem_range.mp hn)
        simp only [bq, c, if_pos hnm, mul_comm q]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using
            (pow_le_pow_of_le_one hq.le hq₁ (show 1 ≤ n + 1 by omega))) (hb _)
      · exact fun n _ _ => mul_nonneg hq.le (hb n)
    · intro n hn
      have hnm : ¬ n + 1 ≤ m := by
        have := mt Finset.mem_range.mpr hn
        omega
      simp [bq, c, hnm]
  have hpack : lam / 2 * (u + θ * ∑' n : ℕ, bq (n + 1)) < 1 := by
    calc
      _ ≤ lam / 2 * (u + θ * (q * B)) :=
        mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left htotal hθ.le) u)
          (by positivity)
      _ = lam / 2 * u + q * C := by unfold C; ring
      _ < 1 := by dsimp only [gap] at hqc; linarith
  have hAll := (sourceAllocation_fixedMark_branchingMajorant_le hθ hu
    (tsum_nonneg fun n => hbq (n + 1)) hlam hpack).1
  have hFixed (r : ℕ) :=
    sourceAllocation_fixedMark_tsum_of_summable (k := r + 2) hθ hu bq hbq hbqSum
  have hBound (r : ℕ) :
      sourceRGFixedMarkAllocationRow θ u bq (r + 2) m ≤
        ((u + θ * ∑' n : ℕ, bq (n + 1)) ^ (r + 2) - u ^ (r + 2)) / θ := by
    rw [← (hFixed r).2]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    have h := (hFixed r).1.le_tsum k (fun n _ => by
      change 0 ≤ sourceRGFixedMarkAllocationRow θ u bq (r + 2) (n + 1)
      unfold sourceRGFixedMarkAllocationRow
      refine Finset.sum_nonneg fun o _ => mul_nonneg (by positivity) ?_
      exact Finset.prod_nonneg fun i _ => by split_ifs <;> first | exact hbq _ | exact hu)
    exact h
  have hScaled : Summable fun r : ℕ =>
      ((lam / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
        sourceRGFixedMarkAllocationRow θ u bq (r + 2) m :=
    hAll.of_nonneg_of_le (fun r => by
      apply mul_nonneg (by positivity)
      unfold sourceRGFixedMarkAllocationRow
      refine Finset.sum_nonneg fun o _ => mul_nonneg (by positivity) ?_
      exact Finset.prod_nonneg fun i _ => by split_ifs <;> first | exact hbq _ | exact hu)
      (fun r => mul_le_mul_of_nonneg_left (hBound r) (by positivity))
  have hTrunc (k : ℕ) : sourceRGFixedMarkAllocationRow θ u c k m =
      sourceRGFixedMarkAllocationRow θ u b k m := by
    unfold sourceRGFixedMarkAllocationRow
    refine Finset.sum_congr rfl fun o _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hcard : Fintype.card {a : Fin m // o a = i} ≤ m := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_le_of_injective Subtype.val
          (Subtype.val_injective : Function.Injective (Subtype.val : {a : Fin m // o a = i} → Fin m)))
    simp only [c, if_pos hcard]
  apply (summable_mul_right_iff (pow_ne_zero m hq.ne')).mp
  refine hScaled.congr fun r => ?_
  rw [show sourceRGFixedMarkAllocationRow θ u bq (r + 2) m =
    sourceRGFixedMarkAllocationRow θ u c (r + 2) m * q ^ m from
      sourceRGFixedMarkAllocationRow_mul_radius θ u q c (r + 2) m, hTrunc, mul_assoc]

namespace Packet8NativeTrajectoryAt

open Lozenge
open scoped ENNReal NNReal

/-- The actual native Taylor Wick masses sum over every retained root of
the fixed positive source tuple. The smallness condition is on the ordinary
incoming norm. -/
theorem runningSourceWickMass_fixedOrder_summable_of_wordBudget
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 < Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (b : ℕ → ℝ) (hb₀ : ∀ n, 0 ≤ b n) {E : Finset CoefficientRgEdge} {m : ℕ}
    (hm : 0 < m) (e : Fin m → E) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    U.FiniteAt κ ρ s → ζ ≠ 0 → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (Cint / Cgram) / 2 * (U.normAt κ ρ s).toReal < 1 →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ {l : ℕ}, l ≠ 0 → ∀ v : Fin l → CoefficientRgEdge,
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s v z *
        ‖coefficientRgSourceTupleReadout
          (fun E A => T.runningSourceInput j E A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) v‖
      Summable row ∧ ∑' z, row z ≤ b l) →
    (Summable fun u : JetKernelOneStepCanonicalSelfIndex => T.runningSourceWickDatumMass j κ ρ u.datum e) ∧
    Summable fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) =>
      T.runningSourceWickDatumMass j κ ρ u.2 e := by
  intro s U ζ a τ hU hζ hSelf hBranch hSmall hAnalytic hWord
  let theta := (Cpoint / Cint) * s
  let mass (r : ℕ) (c : JetKernelOneStepColorDatum (r + 2)) : ℝ :=
    T.runningSourceWickDatumMass j κ ρ c e
  let bound (r : ℕ) :=
    (((Cint / Cgram) / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
      sourceRGFixedMarkAllocationRow theta ((U.normAt κ ρ s).toReal) b (r + 2) m
  have hCount :
      (Summable fun u : JetKernelOneStepCanonicalSelfIndex =>
        T.runningSourceWickDatumMass j κ ρ u.datum e) ∧
      (∀ r, Summable (mass r) ∧ (∑' c, mass r c) ≤ bound r) := by
    have h := T.runningSourceWickMass_le_of_wordBudget j σ hσ hMarked hρ hCpoint.le G hpoint b
      (E := E) hU hζ hSelf hBranch hAnalytic (fun hl v => hWord hl v) hm.ne' e
    exact ⟨h.1, h.2.2⟩
  have hArity : Summable bound := sourceRGFixedMarkAllocationRow_summable_arity_of_fixedOrder
    (show 0 < theta from mul_pos (div_pos hCpoint G.line_pos) G.scale_pos)
    ENNReal.toReal_nonneg (div_nonneg G.line_pos.le G.gram_pos.le) hSmall b hb₀ hm
  have hMass₀ {r : ℕ} (u : JetKernelOneStepColorDatum (r + 2)) :
      0 ≤ T.runningSourceWickDatumMass j κ ρ u e :=
    T.runningSourceWickDatumMass_nonneg j κ hρ.le u e
  refine ⟨hCount.1, (summable_sigma_of_nonneg
    (fun u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2) => hMass₀ u.2)).mpr ⟨
    fun r => (hCount.2 r).1, hArity.of_nonneg_of_le (fun _ => tsum_nonneg hMass₀)
      (fun r => (hCount.2 r).2)⟩⟩

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
