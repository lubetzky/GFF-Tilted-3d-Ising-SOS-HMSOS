-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVSelectedPlane
public import TiltedIsing.Impl.Reference.PositionShellContacts
import all TiltedIsing.Impl.Reference.NativeUVCalibratedSeed
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

/-! # The aligned calibrated initial column at the UV restart -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The calibrated initial remainder has aligned positive-order torus and
plane words and a converging signed coincidence atom. These words read
the actual finite-period remainder after subtracting the local density. -/
theorem selectedNativeUVCalibratedColumn_planeSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κT κ d A : ℝ, 0 < κT ∧ 0 < κ ∧ 0 < d ∧ 0 < A ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ Metric.ball (0 : ℂ) d → ∀ w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (γ : ℝ → ℂ) (γP : ℂ),
        Tendsto γ atTop (𝓝 γP) ∧
        (∑' l, ENNReal.ofReal (ρ ^ l.1.val) *
          (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(V l).variation)) ≤ ENNReal.ofReal (A*‖g‖) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (fun l : NativeUVMarkedIndex => l.1.val) (T L)
          κ ρ 1 1 (fun _ _ => []) (fun l => U L l - V l)) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ [Fact (0 < T L)] [Fact (0 < (1 : ℝ)*T L)],
          let atom := VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) (γ L)
          let Y (l : NativeUVMarkedIndex) := nativeSuccessorPairedJetWord c L (T L) a l.2.2
            (fun _ => []) (U L l)
          let Y₀ := nativeSuccessorPairedJetWord c L (T L) a (nativePositionLocalPairColors (decide (w = 1)))
            (fun _ => []) atom
          nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) (T L) κT ρ 1 1
            (fun _ _ => []) (U L) + nativeJetMass (T L) κT ρ 1 1 (fun _ : Fin 2 => []) atom ≤
              ENNReal.ofReal (A*‖g‖) ∧
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
            HasSum (Sum.elim (fun l => read (Y l)) (fun _ : Unit => read Y₀))
              (read (nativeCalibratedInsertion D g w L 0 -
                nativeFiniteDensity D g w L 0 • nativeSourceUnit D g w L 0)) := by
  classical
  obtain ⟨κT, κ, d, A, hκT, hκ, hd, hA, hSeed⟩ :=
    selectedNativeUVInteraction_signedWords_and_plane P ρ hρ
  obtain ⟨dc, hdc, hCal⟩ := selectedNativeUVRestart_initialColumn_guards P
  obtain ⟨da, hda, hAtom⟩ := selectedNativeUVCalibratedColumn_atom_tendsto P
  refine ⟨κT, κ, min d (min dc da), 6*A, hκT, hκ, lt_min hd (lt_min hdc hda), by positivity, ?_⟩
  intro i g hg w D c T a
  obtain ⟨U,V,hV,hCmp,hU⟩ := hSeed i g (Metric.ball_subset_ball (min_le_left ..) hg) w
  obtain ⟨hDiv,_,hCalScale⟩ := hCal i w g (Metric.ball_subset_ball
    ((min_le_right ..).trans (min_le_left ..)) hg)
  obtain ⟨γP, hAtomLim⟩ := hAtom i g (Metric.ball_subset_ball
    ((min_le_right ..).trans (min_le_right ..)) hg) w
  let z := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  have hz : ‖z‖ₑ ≤ 2 := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hCalScale
  let good (L : ℝ) (H : Alg (irDim c L)) : Prop :=
    NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian g c L w H ∧
    ∀ [Fact (0 < T L)], ∀ u, HasSum (fun l => (basis _).coord u
        (nativeSuccessorPairedJetWord c L (T L) a l.2.2 (fun _ => []) (U L l)))
      ((basis _).coord u H)
  let H (L : ℝ) : Alg (irDim c L) := if hh : ∃ F, good L F then hh.choose else 0
  have hH : ∀ᶠ L : ℝ in atTop, good L (H L) := by
    filter_upwards [hU, eventually_nativeSeedTrim_periodGuards D 0] with L hUL hPer
    have hT : 0 < T L := mul_pos (packet7C3_selectedTopCarrier D).1 hPer.1
    letI : Fact (0 < T L) := ⟨hT⟩
    letI : Fact (0 < (1 : ℝ)*T L) := ⟨by simpa using hT⟩
    obtain ⟨F,hF,_,hFr⟩ := hUL
    have hEx : ∃ F, good L F := by
      refine ⟨F, hF, ?_⟩
      intro _ u
      exact hFr u
    rw [show H L = hEx.choose from dite_eq_left hEx]
    exact hEx.choose_spec
  let γ₀ (L : ℝ) := -(nativeOutgoingProbe D g w L 0 (H L) * nativeSourceUnitAtomAmplitude D g 0)
  let γ (L : ℝ) := z * γ₀ L
  refine ⟨fun L l => z • U L l, fun l => z • V l, γ, γP, hAtomLim H (hH.mono fun _ h => h.1),
    ?_, ?_, ?_⟩
  · simp only [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, ← enorm_eq_nnnorm]
    simp_rw [mul_left_comm (ENNReal.ofReal (ρ^_)) ‖z‖ₑ]
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul' hz hV).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hA.le (norm_nonneg g)])
  · have ht := ENNReal.Tendsto.const_mul hCmp (a := ‖z‖ₑ) (Or.inr enorm_ne_top)
    rw [mul_zero] at ht
    apply ht.congr
    intro L
    change ‖z‖ₑ * nativeJetFamilyMassAt _ (T L) κ ρ 1 1 _ _ = _
    by_cases hL : 0 < T L
    · simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hL, ← smul_sub,
        nativeJetFamilyMass, nativeJetMass_smul_eq, ENNReal.tsum_mul_left]
    · simp only [nativeJetFamilyMassAt, one_mul, dite_eq_right hL, mul_zero]
  · filter_upwards [hU, hH, eventually_nativeSeedTrim_periodGuards D 0] with L hUL hHL hPer
    obtain ⟨hL, _, hn, _, hπ⟩ := hPer
    intro _ _
    obtain ⟨_,_,hMass,_⟩ := hUL
    let M := nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) (T L) κT ρ 1 1
      (fun _ _ => []) (U L)
    have hM : M < ⊤ := hMass.trans_lt ENNReal.ofReal_lt_top
    have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
    have hmesh : Real.pi / T L ≤ 1 := hπ.trans (by norm_num)
    obtain ⟨hRead,hCenterMass⟩ := nativeUVColumnSeed_centered_of_signedWords D g w hL hn hDiv
      κT ρ hκT.le hρ' hmesh (H L) (U L) hM hHL.2
    let finite (l : NativeUVMarkedIndex) : IsFiniteMeasure (U L l).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κT ρ 1 1 hκT.le hρ' zero_lt_one
        (by have := l.1.property.1; omega) (fun _ => []) (U L l) ((ENNReal.le_tsum l).trans_lt hM)
    refine ⟨?_, ?_⟩
    · dsimp only [γ]
      rw [← vectorMeasure_smul_dirac]
      simp only [nativeJetFamilyMass, nativeJetMass_smul_eq, ENNReal.tsum_mul_left, ← mul_add]
      refine (mul_le_mul' hz (hCenterMass.trans (mul_le_mul' le_rfl hMass))).trans_eq ?_
      rw [← mul_assoc]
      norm_num
      rw [← show ENNReal.ofReal 6 = 6 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 6)]
      congr 1
      ring
    · intro read
      rw [calibratedInitialRemainder_eq D g w hL hn hDiv hHL.1, map_smul, smul_eq_mul]
      refine ((hRead read).mul_left z).congr_fun ?_
      intro l
      cases l with
      | inl l =>
        have := finite l
        change read (nativeSuccessorPairedJetWord c L (T L) a l.2.2 (fun _ => []) (z • U L l)) = _
        rw [markedWord_smul l.1.property.2, map_smul, smul_eq_mul] <;> rfl
      | inr l =>
        change read (nativeSuccessorPairedJetWord c L (T L) a
          (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
          (VectorMeasure.dirac 0 (z*γ₀ L))) = _
        rw [← vectorMeasure_smul_dirac, markedWord_smul even_two, map_smul, smul_eq_mul] <;> rfl

end TiltedIsing.Impl.Reference.Packet7R1
