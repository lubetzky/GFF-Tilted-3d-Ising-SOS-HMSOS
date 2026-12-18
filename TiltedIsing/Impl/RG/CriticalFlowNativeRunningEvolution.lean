-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningWordStep
import all TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllocations
import Mathlib.Tactic

/-! # One counted Taylor step on the compensated native history -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The weighted Taylor coefficient of the native incoming field, with
all source labels at their fixed physical edges (§5.5.1 [`sec:bulk-sources`]). -/
@[expose] noncomputable def runningSourceWordRow
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    {m : ℕ} (e : Fin m → CoefficientRgEdge) (z : SourceRGFixedMarkWord) : ℝ :=
  sourceRGFixedMarkWordWeight κ ρ (infraredScale T.native.shell j) e z *
    ‖coefficientRgSourceTupleReadout
      (fun E A => T.runningSourceInput j E A z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖

private theorem runningSourceWordRow_eq_of_analytic
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    {m : ℕ} (hm : m ≠ 0) {E : Finset CoefficientRgEdge} (e : Fin m → E)
    (z : SourceRGFixedMarkWord)
    (hA : AnalyticAt ℂ (fun t : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j t z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) 0) :
    T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z =
      sourceRGFixedMarkWordWeight κ ρ (infraredScale T.native.shell j) (Subtype.val ∘ e) z *
        ‖coefficientRgSourceTaylorReadout
          (fun t => sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
            T.sourceField j t z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) e‖ := by
  apply congrArg (fun c : ℂ => sourceRGFixedMarkWordWeight κ ρ
    (infraredScale T.native.shell j) (Subtype.val ∘ e) z * ‖c‖)
  have hIn : AnalyticAt ℂ (fun t => T.runningSourceInput j E t z.1.val
      (fun i => (z.2 i).1) (fun i => (z.2 i).2)) 0 := analyticAt_const.fun_add hA
  refine (tupleReadout_eq_of_analytic_restriction _ hIn (fun hFE A => ?_) e).trans ?_
  · rw [T.runningSourceInput_extend j hFE A]
  · exact T.runningSourceInput_taylorReadout_eq_fieldDifference (Nat.pos_of_ne_zero hm)
      e j z.1.val _ _ hA

private theorem radiusWeightedBranches_le {I : ℕ → Type*} {R : ℝ} (hR : 0 < R)
    {m : ℕ} (hm : m ≠ 0) {A : ℕ → ℕ → ℝ}
    (hAS : Summable fun v : ℕ × ℕ => A v.1 (v.2 + 1))
    (f : (Σ k, I k) → ℝ) (hf : ∀ v, 0 ≤ f v)
    (hFiber : ∀ k, Summable fun i => f ⟨k, i⟩)
    (hMass : ∀ k, (∑' i, f ⟨k, i⟩) * R ^ m ≤ A k m) :
    (∑' v, f v) * R ^ m ≤ ∑' k, A k m := by
  have hASm : Summable fun k => A k m := by
    simpa only [Prod.swap, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)] using
      hAS.prod_symm.prod_factor (m - 1)
  have hGrouped : Summable fun k => (∑' i, f ⟨k, i⟩) * R ^ m :=
    hASm.of_nonneg_of_le
      (fun k => mul_nonneg (tsum_nonneg fun i => hf ⟨k, i⟩) (pow_nonneg hR.le _)) hMass
  have hGrouped' := hGrouped.mul_right ((R ^ m)⁻¹)
  simp only [mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one] at hGrouped'
  have hAll : Summable f := (summable_sigma_of_nonneg hf).mpr ⟨hFiber, hGrouped'⟩
  rw [hAll.tsum_sigma, ← tsum_mul_right]
  exact hGrouped.tsum_le_tsum hMass hASm

private theorem runningSourceWickMass_radiusBounds_of_wordBudget
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (b : ℕ → ℝ) {R : ℝ} (hR : 0 < R) :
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
    (∀ E n α z, AnalyticAt ℂ (fun t => T.runningSourceInput j E t n α z) 0) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
      (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ b m) →
    (Summable fun v : ℕ × ℕ => A v.1 (v.2 + 1)) →
    ∀ {E : Finset CoefficientRgEdge} {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      ((∑' v : JetKernelOneStepCanonicalSelfIndex, T.runningSourceWickDatumMass j κ ρ v.datum e) *
        R ^ m ≤ (2 * jetKernelOneStepSelfConstant * τ ^ 2) * b m) ∧
      ((∑' v : Σ k : ℕ, JetKernelOneStepColorDatum (k + 2),
        T.runningSourceWickDatumMass j κ ρ v.2 e) * R ^ m ≤ ∑' k, A k m) := by
  intro s U ζ a τ u θ A hU hζ₀ hSelf hBranch hAna hWord hAS E m hm eE
  let cSelf := 2 * jetKernelOneStepSelfConstant * τ ^ 2
  let b' (n : ℕ) := b n / R ^ n
  have hW {n : ℕ} (hn : n ≠ 0) (ev : Fin n → CoefficientRgEdge) :=
    And.intro (hWord hn ev).1 ((le_div_iff₀ (pow_pos hR n)).mpr (hWord hn ev).2)
  let cBranch (k : ℕ) := ((Cint / Cgram / 2) ^ (k + 1) / ((k + 2 : ℕ) * (k + 1 : ℕ)))
  let f (v : Σ k : ℕ, JetKernelOneStepColorDatum (k + 2)) :=
    T.runningSourceWickDatumMass j κ ρ v.2 eE
  obtain ⟨_, hSelfCount, hBranchCount⟩ :=
    T.runningSourceWickMass_le_of_wordBudget j σ hσ hMarked hρ hCpoint G hpoint
      b' (E := E) hU hζ₀ hSelf hBranch hAna (fun hn ev => hW hn ev) hm eE
  change _ ≤ cSelf * b' m at hSelfCount
  change ∀ k, (Summable fun D => f ⟨k, D⟩) ∧
    (∑' D, f ⟨k, D⟩) ≤ cBranch k * sourceRGFixedMarkAllocationRow θ u b' (k + 2) m
    at hBranchCount
  have hSelfMass :
      (∑' v : JetKernelOneStepCanonicalSelfIndex, T.runningSourceWickDatumMass j κ ρ v.datum eE) *
        R ^ m ≤ cSelf * b m := by
    refine (mul_le_mul_of_nonneg_right hSelfCount (pow_nonneg hR.le _)).trans_eq ?_
    dsimp only [b']
    rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  have hBN (k : ℕ) :
      (∑' D : JetKernelOneStepColorDatum (k + 2), T.runningSourceWickDatumMass j κ ρ D eE) *
        R ^ m ≤ A k m := by
    refine (mul_le_mul_of_nonneg_right (hBranchCount k).2 (pow_nonneg hR.le _)).trans_eq ?_
    change (cBranch k * sourceRGFixedMarkAllocationRow θ u b' (k + 2) m) * R ^ m =
      cBranch k * sourceRGFixedMarkAllocationRow θ u b (k + 2) m
    rw [mul_assoc, ← sourceRGFixedMarkAllocationRow_mul_radius]
    simp only [b', div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
  exact ⟨hSelfMass, radiusWeightedBranches_le hR hm hAS f
    (fun v => T.runningSourceWickDatumMass_nonneg j κ hρ.le v.2 eE)
    (fun k => (hBranchCount k).1) hBN⟩

/-- The compensated field advances on the same support-indexed discs.
The coefficient budget before restricting a source tuple to a finite
support grows by the inverse normalization, self contractions, and the
counted branching envelope. The hypothesis on ordinary Wick rows enters
only at Taylor order zero (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceFieldDifference_step_of_countedTaylor
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (b : ℕ → ℝ) (hb₀ : ∀ m, 0 ≤ b m) {R : ℝ} (hR : 0 < R)
    (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R) :
    let s := infraredScale T.native.shell j
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j
    let ζ := T.prescription.normalization j
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt Cgram / ρ
    let u := (U.normAt κ ρ s).toReal
    let θ := (Cpoint / Cint) * s
    let A (r m : ℕ) := (((Cint / Cgram) / 2) ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
      sourceRGFixedMarkAllocationRow θ u b (r + 2) m
    let δ (k : ℕ) (E : Finset CoefficientRgEdge) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        (F := E) k
    let series (k : ℕ) := ∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t => δ k E t n α x) p 0 (radius E)
    U.FiniteAt κ ρ s → (1 / 2 : ℝ) ≤ ‖ζ‖ → a + τ ≤ 4 / 5 → a + 4 * τ ≤ 1 →
    (∀ E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) ρ s ζ (radius E)) →
    (Summable fun m => b (m + 1)) → (Summable fun v : ℕ × ℕ => A v.1 (v.2 + 1)) →
    series j →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
      (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ b m) →
    series (j + 1) ∧
    ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow (j + 1) κ ρ e) ∧
      (∑' z, T.runningSourceWordRow (j + 1) κ ρ e z) * R ^ m ≤
        (‖ζ‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2) * b m + ∑' k, A k m := by
  classical
  intro s U ζ a τ u θ A δ series hU hζ hSelf hBranch hOrdinary hbS hAS hIn hWord
  have hκ := G.kappa_nonneg
  have hζ₀ : ζ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    linarith
  have hAna (E : Finset CoefficientRgEdge) (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
      AnalyticAt ℂ (fun t => T.runningSourceInput j E t n a z) 0 := by
    obtain ⟨p, hp⟩ := hIn E n a z
    exact analyticAt_const.fun_add hp.analyticAt
  have hRows {E : Finset CoefficientRgEdge} {r m : ℕ} (D : JetKernelOneStepColorDatum (r + 1))
      (hm : m ≠ 0) (e : Fin m → E)
      (h : JetKernelOneStepWickHistories D.family.blackVertex D.family.whiteVertex)
      (π : Equiv.Perm (Fin D.external)) :=
    T.runningSourceWickRows_summable_of_wordBudget j σ hσ hMarked hρ hCpoint
      G hpoint hU hAna (fun hm e => (hWord hm e).1) D hm e h π
  have hMass (E : Finset CoefficientRgEdge) :=
    T.runningSourceWickMass_support_summable_of_wordBudget j σ hσ hMarked hρ hCpoint G hpoint
      b hb₀ hR (radius E) (hPack E) hU hζ₀ hSelf hBranch hAna (fun hm e => hWord hm e) hbS hAS
  have hSeries : series (j + 1) := by
    intro E n α x
    exact (T.runningSourceFieldDifference_series_and_readout_succ_of_wickMajorants j hκ hρ
      hζ₀ (hr E) (hOrdinary E) hRows (hMass E).1 (hMass E).2 (hIn E) n α x).1
  refine ⟨hSeries, ?_⟩
  intro m hm e
  let E := coefficientRgSourceTupleSupport e
  let eE (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let row (k : ℕ) (z : SourceRGFixedMarkWord) :=
    sourceRGFixedMarkWordWeight κ ρ (infraredScale T.native.shell k) (Subtype.val ∘ eE) z *
      ‖coefficientRgSourceTaylorReadout
        (fun t => δ k E t z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)) eE‖
  have hEq (k : ℕ) (h : series k) : T.runningSourceWordRow k κ ρ e = row k := by
    funext z
    obtain ⟨p, hp⟩ := h E z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)
    exact T.runningSourceWordRow_eq_of_analytic k κ ρ hm eE z hp.analyticAt
  have hPrev := hWord hm e
  rw [hEq j hIn] at hPrev
  have hOut := T.runningSourceFieldDifference_fixedMark_step_le_of_wickMajorants j hκ hρ hζ
    (hr E) (hOrdinary E) hRows (hMass E).1 (hMass E).2 (hIn E) hm eE hPrev.1
  rw [hEq (j + 1) hSeries]
  refine ⟨hOut.1, (mul_le_mul_of_nonneg_right hOut.2 (pow_nonneg hR.le _)).trans ?_⟩
  obtain ⟨hSelfMass, hBranchMass⟩ := T.runningSourceWickMass_radiusBounds_of_wordBudget
    j σ hσ hMarked hρ hCpoint G hpoint b hR hU hζ₀ hSelf hBranch hAna hWord hAS hm eE
  change (‖ζ‖⁻¹ * (∑' z, row j z) + _ + (∑' v : Σ k : ℕ, JetKernelOneStepColorDatum (k + 2),
    T.runningSourceWickDatumMass j κ ρ v.2 eE)) * R ^ m ≤ _
  rw [add_mul, add_mul, mul_assoc]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hPrev.2 (inv_nonneg.mpr (norm_nonneg _)))
    hSelfMass) hBranchMass).trans_eq ?_
  rw [add_mul]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
