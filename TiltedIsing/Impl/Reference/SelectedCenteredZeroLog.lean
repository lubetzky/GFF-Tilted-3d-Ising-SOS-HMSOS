-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredLogBound
public import TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import TiltedIsing.Impl.Reference.SelectedCenteredConnected
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import Mathlib.Tactic

/-! # Nonlinear part of the selected shell-zero centered readout -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Every nonlinear arity of the actual shell-zero outgoing pair has
a geometric bound, uniform in the restored period. Two ordinary
endpoints pay two powers of the bare coupling. The outgoing carry
is explicit in this estimate, with the original field divisor. -/
theorem selectedCenteredZeroLog_nonlinear_bound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A κ : ℝ, 0 < d ∧ 0 < A ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
        ‖g‖ < d → ∀ {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        1 ≤ t*L →
        ‖adaptedMode L (0,0)‖ ≤ c →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        ∀ n : ℕ,
          ‖nativeOutgoingProbe D g w L 1
            (nativeCenteredLogCoefficient D g w L 0 x τ (n+2))‖ₑ ≤
            ENNReal.ofReal (A * ‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc) * ‖g‖^2) *
              (2 : ℝ≥0∞)⁻¹ ^ n := by
  classical
  obtain ⟨Γ, B, κ, hΓ, hB, hκ, H⟩ := selectedCenteredZeroLog_nonlinear_le_of_inputSeries P
  let ρ := 1 + 4 * Real.sqrt Γ
  have hρ : 1 ≤ ρ := le_add_of_nonneg_right (by positivity : 0 ≤ 4 * Real.sqrt Γ)
  obtain ⟨du, C, k, hdu, hC, hk, U, Uplane, hPlane, hU⟩ :=
    selectedCenteredZeroInput_signedBudget P ρ (zero_lt_one.trans_le hρ)
  obtain ⟨dz, C', hdz, hC', hGuard⟩ := selectedNativeUV_kinetic_le P
  let θ := B/Γ
  have hθ : 0 < θ := div_pos hB (zero_lt_one.trans_le hΓ)
  let d := min (min du dz) ((2 * θ * C)⁻¹)
  let A := 2 * θ * C^2
  have hd : 0 < d := lt_min (lt_min hdu hdz) (by positivity)
  refine ⟨d, A, κ, hd, by positivity, hκ, ?_⟩
  intro i g w hg L hL x τ D c t Q hSide hp hτ hn n
  let T := t*L
  letI periodPositive : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  let z := nativeStepRatio D g 0
  let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
  let b₀ := g / (Q.discriminant : ℂ)
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
  let width : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let side : {T : ℝ // 1 ≤ T} := ⟨T,hSide⟩
  let μ := nativeCenteredC3KineticCoefficient Q t T 0 z a
  let V := nativeCenteredZeroMeasure z b₀ (fun f hf β r => U f hf β width side r) μ
  let J := rescaleEven (1+z)⁻¹
    (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
      nativeCenteredKinetic Q c L 0 z)
  have hgu : ‖g‖ < du := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgz : ‖g‖ < dz := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hz : ‖z‖ ≤ 1/2 := (hGuard i g hgz).2.1
  have hInput := (hU i g hgu).2 L hL hSide
  obtain ⟨hmass, hcoord, hsum⟩ := hInput.2.2.2.2 hρ
  let mass := ∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ
  have hm : mass ≤ ENNReal.ofReal (C * ‖g‖) := hmass
  haveI hV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation := by
    refine ⟨lt_of_le_of_lt (le_trans ?_ (ENNReal.le_tsum
      (f := fun l => ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (V l).variation univ) l))
        (hm.trans_lt ENNReal.ofReal_lt_top)⟩
    apply le_mul_of_one_le_left'
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
  have hsmall : ENNReal.ofReal θ * mass ≤ (2 : ℝ≥0∞)⁻¹ := by
    have hcut : ‖g‖ ≤ (2 * θ * C)⁻¹ := hg.le.trans (min_le_right _ _)
    have htwo : 2 * (θ * (C * ‖g‖)) ≤ 1 := by
      have h := (le_div_iff₀ (show 0 < 2 * θ * C by positivity)).mp
        (show ‖g‖ ≤ 1 / (2 * θ * C) by simpa only [one_div] using hcut)
      simpa only [mul_left_comm, mul_assoc, mul_comm] using h
    have hreal : θ * (C * ‖g‖) ≤ 1/2 := by linarith only [htwo]
    refine (mul_le_mul' le_rfl hm).trans ?_
    rw [← ENNReal.ofReal_mul hθ.le]
    refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat, one_div]
  have he (l : NativeCenteredZeroIndex) : Even (nativeCenteredZeroDegree l) := by
    cases l with
    | inl l => exact l.1.property.2
    | inr l => change Even 2; decide
  have hmesh : planeNorm (adaptedMode L (0,0)) ≤ packet7InitialRadius D / 2^0 := by
    simpa only [pow_zero, div_one] using (Finset.mem_filter.mp hn).2.le
  have hlocal := (nativeCenteredLogCoefficient_eq_localizedKinetic D g w L 0 x τ (n+2) hmesh).2
  have Bound := (H i g w hL x τ hz hp hτ hn nativeCenteredZeroDegree he nativeCenteredZeroColors V
    ρ (le_refl _) hsmall J hcoord hsum).1 n
  rw [hlocal]
  refine Bound.trans (mul_le_mul' ?_ le_rfl)
  let E := ‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc)
  have hE : 0 ≤ E := by positivity [packet7Radius_pos D, Q.sqrtDisc_pos]
  calc
    ENNReal.ofReal E * (2 * ENNReal.ofReal θ * mass^2) ≤
        ENNReal.ofReal E * (2 * ENNReal.ofReal θ * (ENNReal.ofReal (C * ‖g‖))^2) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' hm _))
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hE]
      congr 1
      dsimp [A, E]
      ring

/-- The nonlinear terms in the centered pencil difference have a
summable, period-independent geometric envelope at shell zero. Each
summand compares the two signed coefficients on the same carrier. -/
theorem selectedCenteredZeroLog_nonlinear_difference_bound
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d A κ : ℝ, 0 < d ∧ 0 < A ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ),
        ‖g‖ < d → ∀ {L : ℝ}, 0 < L → ∀ (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        1 ≤ t*L →
        ‖adaptedMode L (0,0)‖ ≤ c →
        ‖τ‖ * ((‖x.1‖ + ‖x.2‖) * (continuumSourceJetWeight κ 1 x).toReal) ≤ 1 →
        ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        let q τ n := nativeOutgoingProbe D g w L 1 (nativeCenteredLogCoefficient D g w L 0 x τ n)
        ∀ n : ℕ, ‖q τ (n+2) - q 0 (n+2)‖ₑ ≤
          ENNReal.ofReal (A * ‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc) * ‖g‖^2) *
            (2 : ℝ≥0∞)⁻¹ ^ n := by
  obtain ⟨d, A, κ, hd, hA, hκ, H⟩ := selectedCenteredZeroLog_nonlinear_bound P
  refine ⟨d, 2*A, κ, hd, by positivity, hκ, ?_⟩
  intro i g w hg L hL x τ D c t Q hSide hp hτ hn q n
  let B := A * ‖nativeCarry D 0 g‖ * (t*Q.sqrtDisc) * ‖g‖^2
  have h₁ : ‖q τ (n+2)‖ₑ ≤ ENNReal.ofReal B * (2 : ℝ≥0∞)⁻¹ ^ n :=
    H i g w hg hL x τ hSide hp hτ hn n
  have h₀ : ‖q 0 (n+2)‖ₑ ≤ ENNReal.ofReal B * (2 : ℝ≥0∞)⁻¹ ^ n :=
    H i g w hg hL x 0 hSide hp (by simp) hn n
  calc
    _ ≤ ‖q τ (n+2)‖ₑ + ‖q 0 (n+2)‖ₑ := enorm_sub_le
    _ ≤ ENNReal.ofReal B * (2 : ℝ≥0∞)⁻¹ ^ n +
        ENNReal.ofReal B * (2 : ℝ≥0∞)⁻¹ ^ n := add_le_add h₁ h₀
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add _ _]
      · congr 2
        dsimp only [B]
        ring
      all_goals
        dsimp only [B]
        positivity [packet7Radius_pos D, Q.sqrtDisc_pos]

end TiltedIsing.Impl.Reference.Packet7R1
