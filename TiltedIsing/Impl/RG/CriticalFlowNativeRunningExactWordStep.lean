-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import all TiltedIsing.Impl.RG.CriticalFlowNativeRunningEvolution
import Mathlib.Tactic

/-! # The signed Wick masses in a complete native word step -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The full incoming word at the next shell is controlled by the
same signed Wick masses used to construct it. Keeping those masses
before estimating them allows a separate bound for a pair of fixed marks
(§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWordRow_step_le_of_countedTaylor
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
      (∑' z, T.runningSourceWordRow (j + 1) κ ρ e z) ≤
        ‖ζ‖⁻¹ * (∑' z, T.runningSourceWordRow j κ ρ e z) +
          (∑' u : JetKernelOneStepCanonicalSelfIndex,
            T.runningSourceWickDatumMass j κ ρ u.datum
              (fun i => (⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ :
                coefficientRgSourceTupleSupport e))) +
          ∑' u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2),
            T.runningSourceWickDatumMass j κ ρ u.2
              (fun i => (⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ :
                coefficientRgSourceTupleSupport e)) := by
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
  rw [hEq (j + 1) hSeries, hEq j hIn]
  exact hOut

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
