-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVUniformProbe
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

/-! # The calibrated initial column in the signed word mass -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The centred interaction at the base of the initial column has a
native marked representation of mass at most a common constant times
the coupling. The period guard is eventual on each selected chart. -/
private theorem selectedNativeUVColumnSeed_uniform
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ Metric.ball (0 : ℂ) d,
      nativeDivisor D g 0 ≠ 0 → ∀ w : ℤˣ,
      let T := (c/2)*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ (H : Alg (irDim c L)) (μ : ∀ l : NativeUVMarkedIndex,
          VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ),
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g c L w H ∧
        let p := nativeOutgoingProbe D g w L 0 H
        let γ := -(p * nativeSourceUnitAtomAmplitude D g 0)
        let X := H - p • nativeSourceUnit D g w L 0
        let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L T a l.2.2 (fun _ => []) (μ l)
        let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
        let Y₀ := nativeSuccessorPairedJetWord c L T a (nativePositionLocalPairColors (decide (w = 1)))
          (fun _ => []) atom
        (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, HasSum
          (Sum.elim (fun l => read (Y l)) (fun _ : Unit => read Y₀)) (read X)) ∧
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1 (fun _ _ => []) μ +
          nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => []) atom ≤ ENNReal.ofReal (C*‖g‖) := by
  obtain ⟨κ, d, C, hκ, hd, hC, hWords⟩ :=
    selectedNativeUVInteraction_signedWords_uniform P ρ hρ
  refine ⟨κ, d, 3*C, hκ, hd, by positivity, ?_⟩
  intro i D c
  have hσ : 0 < packet7InitialRadius D / 2 := (packet7C3_selectedTopCarrier D).1
  filter_upwards [hWords i, eventually_zeroMode_mem D,
    eventually_cornerMomentum_le hσ zero_lt_one zero_lt_one] with L hLWords hn hLπ
  intro g hg hdiv w T a _ _
  obtain ⟨H, μ, hUV, hM, _, hReads⟩ := hLWords g hg w
  obtain ⟨hCenter, hMass⟩ := nativeUVColumnSeed_centered_of_signedWords D g w hLπ.1
    hn hdiv κ ρ hκ.le hρ (by simpa using hLπ.2) H μ (hM.trans_lt ENNReal.ofReal_lt_top) hReads
  refine ⟨H, μ, hUV, hCenter, hMass.trans ?_⟩
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl hM

/-- The initial-column seed is the actual calibrated insertion with its
finite-period outgoing density subtracted. Its signed UV words and one
coincidence atom cost at most a common constant times the coupling. -/
theorem selectedNativeUVCalibratedColumnSeed_uniform
    {W : CoefficientRgCompactLiquidWeightSet}
    {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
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
  obtain ⟨κ, ds, C, hκ, hds, hC, hSeed⟩ := selectedNativeUVColumnSeed_uniform P ρ hρ
  obtain ⟨dc, hdc, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  refine ⟨κ, min ds dc, 2*C, hκ, lt_min hds hdc, by positivity, ?_⟩
  intro i D c
  filter_upwards [hSeed i, eventually_nativeSeedTrim_periodGuards D 0] with L hSeedL hPeriod
  obtain ⟨hL, _, hn, _, _⟩ := hPeriod
  intro g hg w T a _ _
  obtain ⟨hdiv, _, hcal⟩ := hGuard i w g (Metric.ball_subset_ball (min_le_right ..) hg)
  obtain ⟨H, μ, hUV, hReads, hMass⟩ :=
    hSeedL g (Metric.ball_subset_ball (min_le_left ..) hg) hdiv w
  let z := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  let γ := -(nativeOutgoingProbe D g w L 0 H * nativeSourceUnitAtomAmplitude D g 0)
  let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ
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
      _ = _ := by rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

end TiltedIsing.Impl.Reference.Packet7R1
