-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningCounted
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkJointMass

/-! # Normal summability of native positive-order Wick masses -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- A fixed-tuple scalar budget gives normally summable positive-source
Wick coefficients on the support-indexed disc. The source support enters
through its cardinality times the chosen radius, and the arity sum keeps
the pinned-child scale factor (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWickMass_support_summable_of_wordBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (b : ℕ → ℝ) (hb₀ : ∀ m, 0 ≤ b m) {R : ℝ} (hR : 0 < R)
    {E : Finset CoefficientRgEdge} (radius : ℝ≥0) (hPack : (E.card : ℝ) * (radius : ℝ) ≤ R) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let u := (U.normAt κ ρ s).toReal
    let θ := (Cpoint / Cint) * s
    let A (r m : ℕ) := (((Cint / Cgram) / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
      sourceRGFixedMarkAllocationRow θ u b (r + 2) m
    U.FiniteAt κ ρ s → ζ ≠ 0 → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (∀ E n α z, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α z) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖coefficientRgSourceTupleReadout
          (fun E A => T.runningSourceInput j E A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖
      Summable row ∧ (∑' z, row z) * R ^ m ≤ b m) →
    (Summable fun m => b (m + 1)) →
    (Summable fun v : ℕ × ℕ => A v.1 (v.2 + 1)) →
    (Summable fun v : JetKernelOneStepCanonicalSelfIndex × ℕ =>
      (∑ e : Fin (v.2 + 1) → E, T.runningSourceWickDatumMass j κ ρ v.1.datum e) * (radius : ℝ) ^ (v.2 + 1)) ∧
    (Summable fun v : Σ k : ℕ, JetKernelOneStepColorDatum (k + 2) × ℕ =>
      (∑ e : Fin (v.2.2 + 1) → E, T.runningSourceWickDatumMass j κ ρ v.2.1 e) * (radius : ℝ) ^ (v.2.2 + 1)) := by
  classical
  intro s U ζ a τ u θ A hU hζ hSelf hBranch hA hWord hbS hAS
  let cs := 2 * jetKernelOneStepSelfConstant * τ ^ 2
  have hcs : 0 ≤ cs :=
    mul_nonneg (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _)
  let unweighted (m : ℕ) := b m / R ^ m
  have hWord' {m : ℕ} (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :=
    And.intro (hWord hm e).1 ((le_div_iff₀ (pow_pos hR m)).mpr (hWord hm e).2)
  have hMass {m : ℕ} (hm : m ≠ 0) (e : Fin m → E) :=
    T.runningSourceWickMass_le_of_wordBudget j σ hσ hMarked hρ hCpoint G hpoint
      unweighted (E := E) hU hζ hSelf hBranch hA (fun hn e => hWord' hn e) hm e
  have hRadius (k m : ℕ) :
      sourceRGFixedMarkAllocationRow θ u unweighted (k + 2) m * R ^ m =
        sourceRGFixedMarkAllocationRow θ u b (k + 2) m := by
    rw [← sourceRGFixedMarkAllocationRow_mul_radius]
    have hb' (n : ℕ) : unweighted n * R ^ n = b n :=
      div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')
    simp only [hb']
  have hA₀ (k m : ℕ) : 0 ≤ A k m := by
    have := G.scale_pos
    have := G.gram_pos
    have := G.line_pos
    unfold A sourceRGFixedMarkAllocationRow
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro o _
    apply mul_nonneg (by unfold θ; positivity)
    exact Finset.prod_nonneg fun i _ => by split_ifs; exacts [hb₀ _, ENNReal.toReal_nonneg]
  let S := JetKernelOneStepCanonicalSelfIndex
  let I (k : ℕ) := JetKernelOneStepColorDatum (k + 2)
  let self (m : ℕ) (e : Fin m → E) (v : S) := T.runningSourceWickDatumMass j κ ρ v.datum e
  let branch (m : ℕ) (e : Fin m → E) (k : ℕ) (v : I k) := T.runningSourceWickDatumMass j κ ρ v e
  have hSelfBound (m : ℕ) (e : Fin (m + 1) → E) :
      Summable (self (m + 1) e) ∧ (∑' v, self (m + 1) e v) * R ^ (m + 1) ≤ cs * b (m + 1) := by
    have h := hMass (Nat.succ_ne_zero m) e
    refine ⟨h.1, (mul_le_mul_of_nonneg_right h.2.1 (pow_nonneg hR.le _)).trans_eq ?_⟩
    change cs * (b (m + 1) / R ^ (m + 1)) * R ^ (m + 1) = _
    rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  have hBranchBound (m : ℕ) (e : Fin (m + 1) → E) (k : ℕ) :
      Summable (branch (m + 1) e k) ∧ (∑' v, branch (m + 1) e k v) * R ^ (m + 1) ≤ A k (m + 1) := by
    have h := (hMass (Nat.succ_ne_zero m) e).2.2 k
    refine ⟨h.1, (mul_le_mul_of_nonneg_right h.2 (pow_nonneg hR.le _)).trans_eq ?_⟩
    unfold A
    rw [mul_assoc, hRadius]
  have hpack : (Fintype.card E : ℝ) * (radius : ℝ) ≤ R := by simpa using hPack
  exact ⟨sourceRGFixedMarkSupport_majorant_summable hR radius.coe_nonneg hpack
    self (fun m => cs * b m) (fun _ e v => T.runningSourceWickDatumMass_nonneg j κ hρ.le v.datum e)
    (fun m => mul_nonneg hcs (hb₀ m)) (hbS.mul_left cs) hSelfBound,
    sourceRGFixedMarkSupport_sigmaMajorant_summable hR radius.coe_nonneg hpack
      branch A (fun _ e _ v => T.runningSourceWickDatumMass_nonneg j κ hρ.le v e) hA₀ hAS hBranchBound⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

