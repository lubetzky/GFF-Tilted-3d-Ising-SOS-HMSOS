-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeCaps
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningAllScales
public import TiltedIsing.Impl.RG.JetKernelFlowStatements
public import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
import TiltedIsing.Impl.RG.JetKernelOneStepCombinatorics
import Mathlib.Tactic

/-! # The per-scale growth of the native word budget is `7/6 ≤ 2^(1/4)`

The native all-scales word budget
(`runningSourceFieldDifference_allScales_of_seed_and_shellBudgets`) holds for every growth
`growth ≤ 2` with `lin + 2η ≤ growth`, where `lin` bounds `‖ζ_j‖⁻¹ + 2 K τ²`. The damping of the
degree tail needs `growth ≤ 2^(1/4)`. On the native trajectory `ζ_j = 1 + z_{j+1}` with
`|z_j| ≤ C d_β²` (`scalar_cap_of_matched`), so `‖ζ_j‖ ≥ 99/100` once `|z_j| ≤ 1/100`; with
`τ = √C.cΓ / C.ρ ≤ 9/400` (`C.gram_reserve`) this gives `lin = 23/20`, and `η = 1/160` leaves
`growth = 7/6 ≤ 2^(1/4)`: exactly the canonical choice (a module not included in this release,
`fixedMarkNormalizationReserve`, `fixedMarkGrowth_le`). The source's rate is even
`1 + O(d_β)` per scale (eq. (5.30) [`eq:source-growth-bound`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]).
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Lozenge Transfer
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- `7/6 ≤ 2^(1/4)` (local copy of the private canonical `fixedMarkGrowth_le`). -/
theorem nativeFixedMarkGrowth_le : (7 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := by
  have hp : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  by_contra! h
  have ht := pow_lt_pow_left₀ h (by positivity : 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (show (4 : ℕ) ≠ 0 by norm_num)
  rw [hp] at ht
  norm_num at ht

/-- The normalization reserve at `‖ζ‖ ≥ 99/100` with `lin = 23/20` (local copy of the private
canonical `fixedMarkNormalizationReserve`). -/
theorem nativeNormalizationReserve
    (C : JetFlowConstants) {ζ : ℂ} (hζ : (99 / 100 : ℝ) ≤ ‖ζ‖) :
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let τ := Real.sqrt C.cΓ / C.ρ
    (1 / 2 : ℝ) ≤ ‖ζ‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
      ‖ζ‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ 23 / 20 := by
  intro a τ
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hτ : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hτ' : τ ≤ 9 / 400 := by
    have h := C.gram_reserve
    change 4 * τ ≤ 0.09 at h
    linarith
  have hz : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 99 / 100).trans_le hζ
  have hroot : 4 / 3 ≤ Real.sqrt (2 * ‖ζ‖) := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    linarith
  have ha : a ≤ 3 / 4 := by
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
    linarith
  have hi : ‖ζ‖⁻¹ ≤ 100 / 99 := by
    have h := inv_le_inv₀ hz (show (0 : ℝ) < 99 / 100 by norm_num)
    convert h.mpr hζ using 1; norm_num
  have hCs : jetKernelOneStepSelfConstant ≤ 125 :=
    ciSup_le jetKernelOneStep_self_sequence_bound
  have hSelf : 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ 2 * 125 * (9 / 400 : ℝ) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hCs (by norm_num))
      (pow_le_pow_left₀ hτ hτ' _) (sq_nonneg _) (by norm_num)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The native normalization ratio is `ζ_j = 1 + z_{j+1}`. -/
theorem prescription_normalization_eq (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) :
    T.prescription.normalization j = 1 + (T.normalization.z (j + 1) : ℂ) :=
  rfl

/-- `‖ζ_j‖ ≥ 99/100` once every `|z_k| ≤ 1/100`. -/
theorem prescription_normalization_ge (T : Packet8NativeTrajectoryAt hb hx w d)
    (hz : ∀ k, |T.normalization.z k| ≤ 1 / 100) (j : ℕ) :
    (99 / 100 : ℝ) ≤ ‖T.prescription.normalization j‖ := by
  rw [prescription_normalization_eq]
  have h := norm_sub_norm_le (1 : ℂ) (-(T.normalization.z (j + 1) : ℂ))
  rw [norm_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at h
  have := hz (j + 1)
  linarith

/-- **The growth `7/6` is admissible for the native word budget.** With the calculus constants
`C` (tree-control Gram constant `C.cΓ`, word-budget weight `C.ρ`) and `|z_k| ≤ 1/100`, the
normalization premise of the all-scales word budget holds at `lin = 23/20`, and
`lin + 2η ≤ growth ≤ min 2 (2^(1/4))` at `η = 1/160`, `growth = 7/6`. -/
theorem nativeWordGrowth_sevenSixths (T : Packet8NativeTrajectoryAt hb hx w d)
    (C : JetFlowConstants) (hz : ∀ k, |T.normalization.z k| ≤ 1 / 100) :
    (∀ j, let ζ := T.prescription.normalization
      let τ := Real.sqrt C.cΓ / C.ρ
      let a := 1 / Real.sqrt (2 * ‖ζ j‖)
      (1 / 2 : ℝ) ≤ ‖ζ j‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        ‖ζ j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ 23 / 20) ∧
      (0 : ℝ) ≤ 23 / 20 ∧ (0 : ℝ) ≤ 7 / 6 ∧ (7 / 6 : ℝ) ≤ 2 ∧ (1 / 160 : ℝ) ≤ 1 / 2 ∧
      (23 / 20 : ℝ) + 2 * (1 / 160) ≤ 7 / 6 ∧ (7 / 6 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
  ⟨fun j => nativeNormalizationReserve C (T.prescription_normalization_ge hz j),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, nativeFixedMarkGrowth_le⟩

/-- **The all-scales word budget at growth `7/6`**, with its normalization premise discharged:
the instance of `runningSourceFieldDifference_allScales_of_seed_and_shellBudgets` at
`κ = C.κ`, `ρ = C.ρ`, tree-control constants `(C.c₁, C.cΓ)`, `lin = 23/20`, `η = 1/160`. The
remaining premises are those of the general lemma, plus `|z_k| ≤ 1/100`. -/
theorem runningSourceFieldDifference_allScales_sevenSixths
    (T : Packet8NativeTrajectoryAt hb hx w d) (C : JetFlowConstants)
    (hz : ∀ k, |T.normalization.z k| ≤ 1 / 100) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {Cpoint : ℝ} (hCpoint : 0 < Cpoint)
    (G : ∀ j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) C.κ
      (infraredScale T.native.shell j) C.c₁ C.cΓ)
    (hpoint : ∀ j l b,
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight C.κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    {R : ℝ} (hR : 0 < R) (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R)
    {U₀ B₀ : ℝ} (hB₀ : 0 ≤ B₀) (b₀ : ℕ → ℝ) (hb₀ : ∀ m, 0 ≤ b₀ m)
    (hbS : Summable fun m => b₀ (m + 1)) (hbMass : ∑' m, b₀ (m + 1) ≤ B₀) :
    let s := infraredScale T.native.shell
    let θ₀ := (Cpoint / C.c₁) * s 0
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let u (j : ℕ) := ((U j).normAt C.κ C.ρ (s j)).toReal
    let δ (j : ℕ) (E : Finset CoefficientRgEdge) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        (F := E) j
    let series (j : ℕ) := ∀ E n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t => δ j E t n α x) p 0 (radius E)
    (C.c₁ / C.cΓ) / 2 * (U₀ + θ₀ * B₀) ≤ 1 / 160 →
    (∀ j, (U j).FiniteAt C.κ C.ρ (s j) ∧ u j ≤ U₀) →
    (∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) C.ρ (s j) (T.prescription.normalization j) (radius E)) →
    (∀ (E : Finset CoefficientRgEdge) n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => T.sourceField t n α x) p 0 (radius E)) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ (e : Fin m → CoefficientRgEdge),
      Summable (T.runningSourceWordRow 0 C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow 0 C.κ C.ρ e z) * R ^ m ≤ b₀ m) →
    ∀ j, series j ∧
      ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
        Summable (T.runningSourceWordRow j C.κ C.ρ e) ∧
        (∑' z, T.runningSourceWordRow j C.κ C.ρ e z) * R ^ m ≤ (7 / 6 : ℝ) ^ j * B₀ := by
  obtain ⟨hζ, hlin, hg, hg₂, hη, hRes, -⟩ := T.nativeWordGrowth_sevenSixths C hz
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have h := T.runningSourceFieldDifference_allScales_of_seed_and_shellBudgets (U₀ := U₀) σ hσ hMarked hρ hCpoint
    G hpoint hR radius hr hPack hB₀ hlin hg hg₂ hη hRes b₀ hb₀ hbS hbMass
  intro s θ₀ U u δ series hSmall hU hOrd hSeed hWord
  exact h hSmall hU hζ hOrd hSeed hWord

/-- **The damping at growth `7/6`.** `Cmark = s_j (7/6)^j B₀ ≤ dStar B₀ 2^(-3j/4)`, and the
marked smallness, from `2 (Cpoint/Cgram) dStar B₀ ≤ 1/4`. -/
theorem nativeVacuumMark_damped_sevenSixths (D : InfraredShellData) (j : ℕ)
    {B₀ Cpoint Cgram : ℝ} (hB₀ : 0 ≤ B₀) (hp : 0 ≤ Cpoint / Cgram)
    (hSmall : 2 * (Cpoint / Cgram) * (D.dStar.val * B₀) ≤ 1 / 4) :
    infraredScale D j * ((7 / 6 : ℝ) ^ j * B₀) ≤ (D.dStar.val * B₀) * dyadicWeight (3 / 4) j ∧
      2 * (Cpoint / Cgram) * (infraredScale D j * ((7 / 6 : ℝ) ^ j * B₀)) ≤ 1 / 4 :=
  nativeVacuumMark_damped_and_small D j (by norm_num) nativeFixedMarkGrowth_le hB₀ hp hSmall

/-- **The tree-control Gram constant is `C.cΓ`.** Native shell bounds at any Gram constant
`cg ≤ C.cΓ` (e.g. `runningShellCaps_of_supportBound`'s) give, by `SourceRGShellBounds.gram_mono`,
the tree controls of the all-scales word budget at `(κ, c₁, C.cΓ)`. -/
theorem treeControl_at_gram_of_shellBounds (T : Packet8NativeTrajectoryAt hb hx w d)
    {κ c₁ cg cΓ : ℝ} (hShell : ∀ j, SourceRGShellBounds T.native j κ c₁ cg (T.shells j))
    (hle : cg ≤ cΓ) (j : ℕ) :
    Nonempty (JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) c₁ cΓ) :=
  ((hShell j).gram_mono hle).1.2

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

