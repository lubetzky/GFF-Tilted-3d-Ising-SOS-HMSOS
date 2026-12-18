-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningResponse
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningOrdinary
import Mathlib.Tactic

/-! # Native vacuum shells directly from the compensated seed -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped NNReal ENNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The geometric seed in the two spatial weights yields all native
vacuum estimates. The auxiliary ordinary Wick budget is supplied by the
sampled caps on this history (§5.5.1 [`sec:bulk-sources`]). -/
theorem shellSource_allScales_of_geometricSeed_and_sampledCaps
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hCpoint : 0 < Cpoint)
    (hDegree : 16 * Real.sqrt Cgram ≤ ρ)
    {A L R : ℝ} (hA : 0 < A) (hL : 0 < L) (hR : 0 < R) (hRσ : R < σ)
    (hLR : L * R < 1) (radius : Finset CoefficientRgEdge → NNReal) (hr : ∀ E, 0 < radius E)
    (hPack : ∀ E, (E.card : ℝ) * (radius E : ℝ) ≤ R)
    {u B₀ lin growth η : ℝ} (hu : 0 ≤ u) (hB₀ : 0 ≤ B₀) (hlin : 0 ≤ lin)
    (hg : 0 ≤ growth) (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ)) (hη : η ≤ 1 / 2)
    (hReserve : lin + 2 * η ≤ growth) (hSeedMass : A * (L * R) / (1 - L * R) ≤ B₀) :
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
    let reserve := 2 * ρ * Real.sqrt (s 0) / min 1 T.fieldWeight.val
    let frac := R / (σ : ℝ)
    κ * Real.sqrt (s 0) ≤ T.spatialWeight.val → s 0 ≤ 1 → reserve < 1 →
    (4 * (firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ).toReal / s 0) *
      (reserve ^ 2 / (1 - reserve)) * (frac / (1 - frac)) ≤ B₀ →
    (∀ (E : Finset CoefficientRgEdge) n a x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun A : CoefficientRgFiniteSource E => T.sourceField A n a x) p 0 (radius E)) →
    (∀ (b : Bool) {m : ℕ}, m ≠ 0 → ∀ (E : Finset CoefficientRgEdge) (e : Fin m → E),
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight (κ' b) ρ (s 0) (Subtype.val ∘ e) z *
        ‖coefficientRgSourceTaylorReadout (fun t => T.sourceField t z.1.val
          (fun j => (z.2 j).1) (fun j => (z.2 j).2)) e‖
      Summable row ∧ (∑' z, row z) ≤ A * L ^ m) →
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
  intro s ζ U κ' q c τ θ t M C B r G hpoint hU hSmall hMass hζ
    reserve frac hSpace hs₁ hFermion hAux hSeed hWord
  let b₀ (m : ℕ) := A * (L * R) ^ m
  have hS : HasSum (fun m : ℕ => b₀ (m + 1)) (A * (L * R) / (1 - L * R)) := by
    have h := hasSum_geometric_of_norm_lt_one (by
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hL hR)]
      exact hLR)
    simpa only [b₀, pow_succ', mul_assoc, div_eq_mul_inv] using h.mul_left (A * (L * R))
  have hg₂ : growth ≤ 2 := by
    have h : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa only [Real.rpow_one] using hg'.trans h
  have hOrdinary := T.runningSourceOrdinaryWickWordBudget_allScales_of_sampledCaps σ hσ hρ
    hCpoint (G false) (hpoint false) hR hRσ hB₀ hlin hg hg₂ hη hReserve hMarked hSpace hs₁
    hFermion hAux hMass (fun j => ⟨(hU false j).1, (hU false j).2,
      (mul_le_mul_of_nonneg_left (hU false j).2
        (div_nonneg (G false j).line_pos.le (G false j).gram_pos.le)).trans hSmall⟩) hζ
  refine T.shellSource_allScales_of_seed_and_runningCaps σ hσ hMarked hκ hρ hCpoint hDegree hR
    radius hr hPack hu hB₀ hlin hg hg' hη hReserve b₀ (fun m => by unfold b₀; positivity)
    hS.summable (hS.tsum_eq.trans_le hSeedMass) G hpoint hU hSmall hMass hζ
    (fun j E => hOrdinary j E (radius E)) hSeed ?_
  intro b m hm e
  let E := coefficientRgSourceTupleSupport e
  let eE (i : Fin m) : E := ⟨e i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hAna (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
      AnalyticAt ℂ (fun A : CoefficientRgFiniteSource E => T.sourceField A n a z) 0 := by
    obtain ⟨p, hp⟩ := hSeed E n a z
    exact hp.analyticAt
  have hEq := T.runningSourceFixedWordMass_zero_of_seed (κ' b) ρ (Nat.pos_of_ne_zero hm) e hAna
  obtain ⟨hSum, hBound⟩ := hWord b hm E eE
  have hSum' : Summable (T.runningSourceWordRow 0 (κ' b) ρ e) :=
    hSum.congr (fun z => (hEq z).symm)
  refine ⟨hSum', ?_⟩
  calc
    _ = (∑' z : SourceRGFixedMarkWord,
        sourceRGFixedMarkWordWeight (κ' b) ρ (s 0) (Subtype.val ∘ eE) z *
          ‖coefficientRgSourceTaylorReadout (fun t => T.sourceField t z.1.val
            (fun i => (z.2 i).1) (fun i => (z.2 i).2)) eE‖) * R ^ m :=
      congrArg (· * R ^ m) (tsum_congr hEq)
    _ ≤ _ := (mul_le_mul_of_nonneg_right hBound (pow_nonneg hR.le _)).trans_eq (by
      unfold b₀
      rw [mul_pow, mul_assoc])

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
