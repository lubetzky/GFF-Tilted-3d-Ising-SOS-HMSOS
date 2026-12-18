-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningExactWordAllScales
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningPairFieldEnvelope
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumPairAllScales
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
import Mathlib.Tactic

/-! # The complete native response on a compensated running trajectory -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The same compensated seed and sampled scalar budgets give the
analytic native vacuum shells, their all-order decay, and a merger-scale
bound for two source slots. The stronger spatial rate is used for
singletons before they merge and at the initial pair (§5.5.1 [`sec:bulk-sources`]). -/
theorem shellSource_allScales_of_seed_and_runningCaps
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hCpoint : 0 < Cpoint)
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ)
    {R : ℝ} (hR : 0 < R) (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R)
    {u B₀ lin growth η : ℝ} (hu : 0 ≤ u) (hB₀ : 0 ≤ B₀) (hlin : 0 ≤ lin)
    (hg : 0 ≤ growth) (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ)) (hη : η ≤ 1 / 2)
    (hReserve : lin + 2 * η ≤ growth) (b₀ : ℕ → ℝ) (hb₀ : ∀ m, 0 ≤ b₀ m)
    (hbS : Summable fun m => b₀ (m + 1)) (hbMass : ∑' m, b₀ (m + 1) ≤ B₀) :
    let s := infraredScale T.native.shell
    let ζ := T.prescription.normalization
    let U := sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated
    let κ' (b : Bool) := if b then 2 * κ else κ
    let q := (2 : ℝ) ^ (-(3 / 4 : ℝ))
    let c := κ / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let θ := Cpoint / Cint
    let t := (Cint / Cgram) / 2 * u
    let M := s 0 * B₀
    let C := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * M) * R⁻¹
    let B := max (C ^ 2) (max (M * R⁻¹ ^ 2) (θ * ((Cint / Cgram) / 2 / (1 - t)) / 2 * (M * R⁻¹) ^ 2))
    let r (E : Finset CoefficientRgEdge) := min (radius E : ℝ) (1 / (2 * C * ((E.card : ℝ) + 1)))
    (∀ (b : Bool) j, JetKernelTreeShellControl (sourceRGPairing T.native T.shells j)
      (κ' b) (s j) Cint Cgram) →
    (∀ (b : Bool) j (l z : JetLeg × (ℤ × ℤ)),
      ‖(sourceRGPairing T.native T.shells j).value l z‖ *
        jetKernelOneStepLineWeight (κ' b) (s j) (l.2 - z.2) ≤
        Cpoint * (s j) ^ (1 + (l.1.2.order + z.1.2.order))) →
    (∀ (b : Bool) j, (U j).FiniteAt (κ' b) ρ (s j) ∧ ((U j).normAt (κ' b) ρ (s j)).toReal ≤ u) →
    (Cint / Cgram) * u ≤ 1 / 4 → (Cint / Cgram) / 2 * (u + θ * s 0 * B₀) ≤ η →
    (∀ j, let a := 1 / Real.sqrt (2 * ‖ζ j‖)
      (1 / 2 : ℝ) ≤ ‖ζ j‖ ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        ‖ζ j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 ≤ lin) →
    (∀ j E, SourceRGOrdinaryWickWordBudget (sourceRGPairing T.native T.shells j)
      (T.runningSourceInput j E) ρ (s j) (ζ j) (radius E)) →
    (∀ (E : Finset CoefficientRgEdge) n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A : CoefficientRgFiniteSource E => T.sourceField A n a x) p 0 (radius E)) →
    (∀ (b : Bool) {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow 0 (κ' b) ρ e) ∧
      (∑' z, T.runningSourceWordRow 0 (κ' b) ρ e z) * R ^ m ≤ b₀ m) →
    0 < C ∧ 0 < c ∧ (∀ E, 0 < r E) ∧
    (∀ j E, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.shellSource (E := E) j) p 0 (ENNReal.ofReal (r E))) ∧
    (∀ (j m : ℕ) (e : Fin m → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e‖ ≤
        C ^ m * (2 : ℝ) ^ (-(3 : ℝ) * j / 4) *
        Real.exp (-c * Real.sqrt (s j * coefficientRgEdgeTupleDiameter e))) ∧
    ∀ j (e : Fin 2 → CoefficientRgEdge),
      ‖coefficientRgSourceTupleReadout (fun E => T.shellSource (E := E) j) e‖ ≤
        (8 * (B + B / q) + B) * ∑ k ∈ Finset.range (j + 1), q ^ (j - k) * q ^ (2 * k) *
          Real.exp (-c * Real.sqrt (s k * coefficientRgEdgeTupleDiameter e)) := by
  intro s ζ U κ' q c τ θ t M C B r G hpoint hU hSmall hMass hζ hOrdinary hSeed hWord
  have hs (j : ℕ) : 0 < s j := (G false j).scale_pos
  have hi := (G false 0).line_pos
  have hcg := (G false 0).gram_pos
  have hg₂ : growth ≤ 2 := by
    have h : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa only [Real.rpow_one] using hg'.trans h
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hGq : growth / 2 ≤ q := by
    refine (div_le_div_of_nonneg_right hg' (by norm_num)).trans_eq ?_
    unfold q
    rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num), Real.rpow_one]
  have hFlow (b : Bool) := T.runningSourceWordRows_allScales_of_seed_and_shellBudgets
    σ hσ hMarked hρ hCpoint (G b) (hpoint b) hR radius hr hPack hB₀ hlin hg hg₂ hη hReserve
    b₀ hb₀ hbS hbMass hMass (hU b) hζ hOrdinary hSeed (hWord b)
  have hSmall' (j : ℕ) : (U j).FiniteAt κ ρ (s j) ∧
      (Cint / Cgram) * ((U j).normAt κ ρ (s j)).toReal ≤ 1 / 4 :=
    ⟨(hU false j).1, (mul_le_mul_of_nonneg_left (hU false j).2 (div_nonneg hi.le hcg.le)).trans hSmall⟩
  have hW (b : Bool) (j : ℕ) {m : ℕ} (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :=
    (hFlow b j).2 hm e
  have hF (b j) := (hFlow b j).1
  obtain ⟨hC, hc, hRad, hPower, hReadout, hPoint⟩ :=
    T.shellSource_series_and_pointwise_of_runningWordBudget σ hσ hMarked hκ hρ hCpoint.le
      (G false) (hpoint false) hDegree hR hB₀ hg hg' radius hr hSmall'
      (fun j => hF false j) (fun j {m} hm e => ⟨(hW false j hm e).1, (hW false j hm e).2.1⟩)
  have hAnalytic (j : ℕ) (E : Finset CoefficientRgEdge) (n : ℕ) (a : Fin n → JetLeg)
      (x : Fin n → ℤ × ℤ) : AnalyticAt ℂ (fun A => T.runningSourceInput j E A n a x) 0 := by
    obtain ⟨p, hp⟩ := hF false j E n a x
    exact analyticAt_const.fun_add hp.analyticAt
  have hDamp (j : ℕ) : s j * growth ^ j ≤ s 0 * q ^ j := calc
    _ = s 0 * (growth / 2) ^ j := by simp only [s, infraredScale, pow_zero, div_one, div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hGq _) (hs 0).le
  have hVac (b : Bool) (j : ℕ) {m : ℕ} (hm : m ≠ 0) (e : Fin m → CoefficientRgEdge) :
      s j * (∑' z, T.runningSourceWordRow j (κ' b) ρ e z) ≤ M * q ^ j * R⁻¹ ^ m := by
    have h := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (pow_pos hR _)).mpr (hW b j hm e).2.1) (hs j).le
    rw [div_eq_mul_inv, ← inv_pow, ← mul_assoc, ← mul_assoc] at h
    have he : s j * growth ^ j * B₀ * R⁻¹ ^ m ≤ M * q ^ j * R⁻¹ ^ m := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hDamp j) hB₀)
        (by positivity)).trans_eq ?_
      unfold M
      ring
    exact h.trans he
  have ht₀ : 0 ≤ t := by unfold t; positivity
  have ht : t ≤ η := by
    have hθ : 0 ≤ θ := div_nonneg hCpoint.le hi.le
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hθ (hs 0).le) hB₀))
      (by positivity : 0 ≤ (Cint / Cgram) / 2)).trans hMass
  have ht₁ : t < 1 := ht.trans_lt (hη.trans_lt (by norm_num))
  have hζPair (j : ℕ) :
      let a := 1 / Real.sqrt (2 * ‖ζ j‖)
      ζ j ≠ 0 ∧ a + τ ≤ 4 / 5 ∧ a + 4 * τ ≤ 1 ∧
        (‖ζ j‖⁻¹ + 2 * jetKernelOneStepSelfConstant * τ ^ 2 + t / (1 - t)) / 2 ≤ q := by
    obtain ⟨hn, hs, hb, hl⟩ := hζ j
    have hnorm : ζ j ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hc' : t / (1 - t) ≤ 2 * η := by
      have hη₀ := ht₀.trans ht
      apply (div_le_iff₀ (sub_pos.mpr ht₁)).mpr
      nlinarith [mul_nonneg hη₀ (show 0 ≤ 1 / 2 - t by linarith)]
    exact ⟨hnorm, hs, hb, (div_le_div_of_nonneg_right
      ((add_le_add hl hc').trans hReserve) (by norm_num)).trans hGq⟩
  have hB : 0 ≤ B := (sq_nonneg C).trans (le_max_left _ _)
  have hJ : 0 ≤ M * R⁻¹ := mul_nonneg (mul_nonneg (hs 0).le hB₀) (inv_nonneg.mpr hR.le)
  have hTail (e : Fin 2 → CoefficientRgEdge) : s 0 * (∑' z, T.runningSourceWordRow 0 (2 * κ) ρ e z) ≤ B := by
    have he := hVac true 0 (by decide : (2 : ℕ) ≠ 0) e
    have h' : M * R⁻¹ ^ 2 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
    have he' : s 0 * (∑' z, T.runningSourceWordRow 0 (2 * κ) ρ e z) ≤ M * R⁻¹ ^ 2 := by
      simpa only [κ', ite_true, pow_zero, mul_one] using he
    exact he'.trans h'
  have hSingle (j : ℕ) (e : Fin 1 → CoefficientRgEdge) :
      s j * (∑' z, T.runningSourceWordRow j (2 * κ) ρ e z) ≤ (M * R⁻¹) * q ^ j := by
    simpa only [κ', ite_true, pow_one, mul_right_comm M] using
      hVac true j (by decide : (1 : ℕ) ≠ 0) e
  obtain ⟨X, hX, hPerm, hInit, hStep, hXMass⟩ :=
    T.runningSourcePairFieldBudget_of_countedTaylor σ hσ hMarked hκ.le hρ hCpoint.le hu hq hB hJ
      G hpoint hU hζPair hAnalytic (fun b j {m} hm e => (hW b j hm e).1)
      (fun j e => (hW false j (by decide : (2 : ℕ) ≠ 0) e).2.2)
      hTail hSingle ht₁ ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨hC, hc, hRad, hPower, hPoint, ?_⟩
  have hpair := T.shellSource_pair_of_runningWordEnvelope σ hσ hMarked hρ hCpoint.le
    (mul_nonneg (hs 0).le hB₀) (inv_nonneg.mpr hR.le) hB (G false) (hpoint false) hDegree
    hSmall' hAnalytic (fun j {m} hm e => ⟨(hW false j hm e).1, hVac false j hm e⟩)
    (fun j E e => hReadout j E 2 e) (show C ^ 2 ≤ B from le_max_left _ _)
    X hX hPerm (fun e => (hInit e).le) (fun e j => (hStep e j).le) hXMass
  simpa only [κ', Bool.false_eq_true, ite_false, q, c, s, neg_mul] using hpair

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
