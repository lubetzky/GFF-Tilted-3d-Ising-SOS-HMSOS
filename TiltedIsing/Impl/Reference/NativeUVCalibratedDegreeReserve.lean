-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVWordsDegreeReserve
public import TiltedIsing.Impl.Reference.PositionShellContacts
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.NativeContactProbeGain
import all TiltedIsing.Impl.Reference.NativeUVCalibratedSeed
import TiltedIsing.Impl.Reference.NativeUVColumnSeed
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits

public import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.NativeSourceSymmetry
import TiltedIsing.Impl.Reference.NativeUVProbeLimit
import TiltedIsing.Impl.Reference.PositionTorusTrimReadout
import TiltedIsing.Impl.Reference.PositionWordSupport
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

/-! # A spatial reserve for the calibrated initial column -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At the fixed UV spatial exponent, every admissible degree price
admits a common coupling disc and a uniform mass budget for the actual
centered calibrated initial column. -/
theorem selectedNativeUVCalibratedColumnSeed_with_degreeReserve
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ Metric.ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := c/2*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ (μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (γ : ℂ),
        let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
        let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
        let Y₀ := nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
          (fun _ => []) atom
        (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, HasSum
          (Sum.elim (fun l => read (Y l)) (fun _ : Unit => read Y₀))
          (read (nativeCalibratedInsertion D g w L 0 -
            nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0))) ∧
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1 (fun _ _ => []) μ +
          nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => []) atom ≤ ENNReal.ofReal (C*‖g‖) := by
  obtain ⟨κ, hκ, hWeights⟩ := selectedNativeUVInteraction_signedWords_with_degreeReserve P
  refine ⟨κ, hκ, ?_⟩
  intro ρ hρ₁
  have hρ := zero_lt_one.trans_le hρ₁
  obtain ⟨ds, C₀, hds, hC₀, hWords⟩ := hWeights ρ hρ₁
  obtain ⟨dc, hdc, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  let C := 3*C₀
  refine ⟨min ds dc, 2*C, lt_min hds hdc, by dsimp [C]; positivity, ?_⟩
  intro i D c
  have hσ : 0 < packet7InitialRadius D / 2 := (packet7C3_selectedTopCarrier D).1
  filter_upwards [hWords i, eventually_zeroMode_mem D,
    eventually_cornerMomentum_le hσ zero_lt_one zero_lt_one] with L hWordsL hn hLπ
  have hL := hLπ.1
  intro g hg w T a _ _
  obtain ⟨hdiv, _, hcal⟩ := hGuard i w g (Metric.ball_subset_ball (min_le_right ..) hg)
  obtain ⟨H, μ, hUV, hM, _, hCoords⟩ :=
    hWordsL g (Metric.ball_subset_ball (min_le_left ..) hg) w
  obtain ⟨hReads, hMass₀⟩ := nativeUVColumnSeed_centered_of_signedWords D g w hL
    hn hdiv κ ρ hκ.le hρ (by simpa using hLπ.2) H μ (hM.trans_lt ENNReal.ofReal_lt_top) hCoords
  let z := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  let γ := -(nativeOutgoingProbe D g w L 0 H * nativeSourceUnitAtomAmplitude D g 0)
  let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
  have hMass : nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
      (fun _ _ => []) μ + nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => []) atom ≤
        ENNReal.ofReal (C*‖g‖) := by
    refine hMass₀.trans ?_
    change _ ≤ ENNReal.ofReal ((3*C₀)*‖g‖)
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
    exact mul_le_mul' le_rfl hM
  have hμ (l : NativeUVMarkedIndex) : IsFiniteMeasure (μ l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ 1 1 hκ.le hρ zero_lt_one
      (by have := l.1.property.1; omega) (fun _ => []) (μ l)
      (((ENNReal.le_tsum l).trans le_self_add).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
  refine ⟨fun l => z • μ l, z * γ, ?_, ?_⟩
  · intro read
    rw [calibratedInitialRemainder_eq D g w hL hn hdiv hUV, map_smul, smul_eq_mul]
    refine ((hReads read).mul_left z).congr_fun ?_
    intro x
    cases x with
    | inl l =>
      have := hμ l
      symm
      change z * read (nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)) =
        read (nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (z • μ l))
      rw [markedWord_smul (by exact l.1.property.2) c L T a z l.2.2 (μ l), map_smul, smul_eq_mul]
    | inr x =>
      symm
      change z * read (nativeSuccessorPairedJetWord c L T a
        (nativePositionLocalPairColors (decide (w = 1))) (fun _ => []) atom) =
        read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
          (fun _ => []) (VectorMeasure.dirac 0 (z * γ)))
      rw [← vectorMeasure_smul_dirac]
      change _ = read (nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
        (fun _ => []) (z • atom))
      rw [markedWord_smul even_two, map_smul, smul_eq_mul]
  · rw [← vectorMeasure_smul_dirac]
    simp only [nativeJetFamilyMass, nativeJetMass_smul_eq, ENNReal.tsum_mul_left, ← mul_add]
    have hz : ‖z‖ₑ ≤ 2 := by simpa only [← ofReal_norm, ← ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hcal
    calc
      _ ≤ 2 * ENNReal.ofReal (C * ‖g‖) := mul_le_mul' hz hMass
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring

end TiltedIsing.Impl.Reference.Packet7R1
