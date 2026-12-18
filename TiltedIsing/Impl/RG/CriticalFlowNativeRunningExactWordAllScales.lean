-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningExactWordStep
import Mathlib.Tactic

/-! # The exact word estimates on the compensated native recursion -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The compensated native recursion inherits the support-indexed discs
of its seed at every shell. At each positive source order its weighted
Taylor mass grows at most geometrically in the shell index. Constants
and the source radius are independent of the tuple and its support.
The same estimates justify the uncombined carry, self and branching
bounds on the complete field at the next shell (§5.5.1 [`sec:bulk-sources`]). -/
theorem runningSourceWordRows_allScales_of_seed_and_shellBudgets
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 < Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {R : ℝ} (hR : 0 < R) (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R)
    {U₀ B₀ lin growth η : ℝ} (hB₀ : 0 ≤ B₀) (hlin : 0 ≤ lin)
    (hg : 0 ≤ growth) (hg₂ : growth ≤ 2) (hη : η ≤ 1 / 2)
    (hReserve : lin + 2 * η ≤ growth) (b₀ : ℕ → ℝ) (hb₀ : ∀ m, 0 ≤ b₀ m)
    (hbS : Summable fun m => b₀ (m + 1)) (hbMass : ∑' m, b₀ (m + 1) ≤ B₀) :
    let s := infraredScale T.native.shell
    let ζ := T.prescription.normalization
    let τ := Real.sqrt Cgram / ρ
    let θ₀ := (Cpoint / Cint) * s 0
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let u (j : ℕ) := ((U j).normAt κ ρ (s j)).toReal
    let δ (j : ℕ) (E : Finset CoefficientRgEdge) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        (F := E) j
    let series (j : ℕ) := ∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t => δ j E t n α x) p 0 (radius E)
    (Cint / Cgram) / 2 * (U₀ + θ₀ * B₀) ≤ η →
    (∀ j, (U j).FiniteAt κ ρ (s j) ∧ u j ≤ U₀) →
    (∀ j, let a := 1 / Real.sqrt (2 * ‖ζ j‖)
      (1 / 2 : ℝ) ≤ ‖ζ j‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        ‖ζ j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ lin) →
    (∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) ρ (s j) (ζ j) (radius E)) →
    (∀ (E : Finset CoefficientRgEdge) n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => T.sourceField t n α x) p 0 (radius E)) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ (e : Fin m → CoefficientRgEdge),
      Summable (T.runningSourceWordRow 0 κ ρ e) ∧
        (∑' z, T.runningSourceWordRow 0 κ ρ e z) * R ^ m ≤ b₀ m) →
    ∀ j, series j ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        let E := coefficientRgSourceTupleSupport e
        let eE (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ growth ^ j * B₀ ∧
        (∑' z, T.runningSourceWordRow (j + 1) κ ρ e z) ≤
          ‖ζ j‖⁻¹ * (∑' z, T.runningSourceWordRow j κ ρ e z) +
            (∑' u : JetKernelOneStepCanonicalSelfIndex, T.runningSourceWickDatumMass j κ ρ u.datum eE) +
            ∑' u : Σ r : ℕ, JetKernelOneStepColorDatum (r + 2),
              T.runningSourceWickDatumMass j κ ρ u.2 eE := by
  intro s ζ τ θ₀ U u δ series hSmall hU hζ hOrdinary hSeed hWord
  have hL := div_nonneg (G 0).line_pos.le (G 0).gram_pos.le
  have hθ₀ : 0 < θ₀ := mul_pos (div_pos hCpoint (G 0).line_pos) (G 0).scale_pos
  obtain ⟨b, hBase, hb, hStep, hScalar⟩ := sourceRGFixedMarkSeriesBudget_of_initial
    hL hθ₀ hB₀ hlin hg hg₂ hη hReserve hSmall u (fun j => ⟨ENNReal.toReal_nonneg, (hU j).2⟩)
    b₀ hb₀ hbS hbMass
  let budget (j : ℕ) := ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
    Summable (T.runningSourceWordRow j κ ρ e) ∧
      (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ b j m
  have hθ (j : ℕ) : (Cpoint / Cint) * s j = θ₀ / (2 : ℝ) ^ j := by
    simp only [s, infraredScale, θ₀, pow_zero, div_one, mul_div_assoc]
  have hFlow (j : ℕ) : series j ∧ budget j := by
    induction j with
    | zero =>
      refine ⟨hSeed, ?_⟩
      intro m hm e
      exact ⟨(hWord hm e).1, (hWord hm e).2.trans_eq (congrFun hBase m).symm⟩
    | succ j ih =>
      obtain ⟨hζ₁, hSelf, hBranch, hLin⟩ := hζ j
      have h := T.runningSourceFieldDifference_step_of_countedTaylor j σ hσ hMarked hρ hCpoint.le
        (G j) (hpoint j) (b j) (hb j) hR radius hr hPack (hU j).1 hζ₁ hSelf hBranch
        (hOrdinary j) (hScalar j).1 (by simpa only [hθ, u, U, s] using (hScalar j).2.2) ih.1 ih.2
      refine ⟨h.1, ?_⟩
      intro m hm e
      refine ⟨(h.2 hm e).1, (h.2 hm e).2.trans ?_⟩
      rw [hStep j m]
      exact add_le_add (mul_le_mul_of_nonneg_right hLin (hb j m))
        (by simp only [hθ, u, U, s, le_refl])
  intro j
  refine ⟨(hFlow j).1, ?_⟩
  intro m hm e E eE
  have h := (hFlow j).2 hm e
  have hCoeff : b j m ≤ ∑' k, b j (k + 1) := by
    simpa only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hm)] using
      (hScalar j).1.le_tsum (m - 1) (fun k _ => hb j (k + 1))
  refine ⟨h.1, h.2.trans (hCoeff.trans (hScalar j).2.1), ?_⟩
  obtain ⟨hζ₁, hSelf, hBranch, _⟩ := hζ j
  exact (T.runningSourceWordRow_step_le_of_countedTaylor j σ hσ hMarked hρ hCpoint.le
    (G j) (hpoint j) (b j) (hb j) hR radius hr hPack (hU j).1 hζ₁ hSelf hBranch
    (hOrdinary j) (hScalar j).1 (by simpa only [hθ, u, U, s] using (hScalar j).2.2)
    (hFlow j).1 (hFlow j).2).2 hm e |>.2

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
