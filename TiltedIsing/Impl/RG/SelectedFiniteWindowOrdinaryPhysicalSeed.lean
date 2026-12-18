-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPilotHistory
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedOrdinaryMask
import TiltedIsing.Impl.RG.SelectedFiniteWindowCalibratedSteinerGrouping
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySeedWordPrice

/-! # The calibrated seed on the physical receiving mask -/

public section

open Filter
open scoped ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 Grassmann TwoBlock GMT20Parameters

/-- The physical-window ordinary seed supplies the mass and full receiving
mask read of the first Taylor successor on one coupling disc. -/
theorem selectedFiniteWindow_ordinarySeedMass_read_on_disc
    {W₀ : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W₀ support s b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (ρ B : ℝ) (hρ : 1 ≤ ρ) (hB : 0 < B) :
    ∃ κ > 0, ∃ d > 0, ∀ (i : W₀.weights × DressedSourceParameter s.val b)
      (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∃ (M : ℝ≥0∞) (E : PlaneInputIndex → ℝ≥0∞),
        M < ⊤ ∧ ENNReal.ofReal B * M ≤ 2⁻¹ ∧
        (∀ p, E p < ⊤) ∧ (∑' p, 2 * envelopeActivity ρ 1 0 E p) ≤ 2 * M ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨D,L,hL,N⟩
          let c := packet7InitialRadius D
          let T := c/2*L
          let Q := nativeReceivingLowModeProjection c L 0
          letI : Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹*T) := ⟨by
            simpa only [pow_zero, inv_one, one_mul] using
              mul_pos (packet7InitialRadius_half_pos D) hL⟩
          ∃ v : ∀ q : SectorWord 0, VM q.1 0,
            ‖zAt w g 0‖ ≤ 1/2 ∧
            (∀ p, torusReceivingWordMass T κ 0 (finiteWindowOrdinaryAsPlaneWords v) p ≤ E p) ∧
            nativeJetFamilyMassAt (fun q : SectorWord 0 => q.1) T κ ρ 1 1
              (fun q => selectedPlaneDirections ∘ q.2.1) v ≤ M ∧
            ∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
              scalarPart (packet9PilotAmplitudeHistory w g J 0 0) ≠ 0 ∧
              let X := gmt20NativeShellInput (packet7C3Parameters D) c L (zAt w g 0)
                (logNormalized (packet9PilotAmplitudeHistory w g J 0 0))
              ∀ u, HasSum (fun p : SelectedScalarInputWord => (basis _).coord u (Q
                (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
                  Fin.elim0 (v ⟨p.1.val,p.2,Fin.elim0⟩)))) ((basis _).coord u (Q X)) := by
  obtain ⟨κ, hκ, d₁, hd₁, H⟩ := selectedFiniteWindowCalibratedOrdinaryWords_of_steinerMass P ρ B hρ hB
  obtain ⟨κr, hκr, d₂, hd₂, Hr⟩ := selectedFiniteWindowCalibratedOrdinarySteinerMass P ρ B hρ hB
  obtain ⟨d₃, hd₃, Hp⟩ := selectedFiniteWindow_pilotZero_eq_ordinary_on_disc P ε hε hsmall
  refine ⟨κ,hκ,min (min d₁ d₂) d₃,lt_min (lt_min hd₁ hd₂) hd₃,?_⟩
  intro i g hg D
  obtain ⟨M,hM,hSmall,hGrouped⟩ := H i g
    (hg.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨Mr,hMr,_,hRaw⟩ := Hr i g
    (hg.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hPilot := Hp i g (hg.trans_le (min_le_right _ _))
  let price (q : SectorWord 0) : ℝ≥0∞ := ∑' p : auxiliaryCompensatedSectorWord ⁻¹' {q}, M p.val
  have hPrice : (∑' q, price q) = ∑' p, M p := ENNReal.tsum_fiberwise M auxiliaryCompensatedSectorWord
  obtain ⟨E,hE,hActivity,hWord⟩ := finiteWindowOrdinarySeed_wordPrice_of_engineeringPrice
    ρ (zero_lt_one.trans_le hρ) price (hPrice ▸ hM)
  refine ⟨∑' q, M q,E,hM,hSmall,hE,hActivity.trans_eq (congrArg (2 * ·) hPrice),?_⟩
  filter_upwards [hGrouped,hRaw,hPilot,eventually_ge_atTop (1 : ℝ)] with L hG hR hP hLarge
  intro hL
  filter_upwards [hG hL,hR hL,hP hL] with N hG hR hP
  intro w c T Q
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  let : Fact (0 < T) := ⟨hT⟩
  let : Fact (0 < (1 : ℝ)*T) := ⟨by simpa only [one_mul] using hT⟩
  obtain ⟨hz,U,hU⟩ := hG T
  let v (q : SectorWord 0) := U q.1 0 q.2.1 q.2.2
  let : Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹*T) := ⟨by
    simpa only [pow_zero, inv_one, one_mul] using hT⟩
  refine ⟨v,hz,hWord T κ v ?_,?_,?_⟩
  · intro q
    simpa only [pow_zero, inv_one, one_mul, v] using (hU q).1
  · rw [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < (1 : ℝ)*T)]
    unfold nativeJetFamilyMass
    calc
      _ ≤ ∑' q : SectorWord 0, ∑' p : auxiliaryCompensatedSectorWord ⁻¹' {q}, M p.val := by
        apply ENNReal.tsum_le_tsum
        intro q
        simpa only [nativeJetMass, Real.sqrt_one, one_pow, mul_one, one_mul, div_one, one_smul, v]
          using (hU q).1
      _ = _ := ENNReal.tsum_fiberwise M auxiliaryCompensatedSectorWord
  · intro J
    refine ⟨(hP J).1, ?_⟩
    intro X u
    have hRawMass := (ENNReal.tsum_le_tsum (hR T).2).trans_lt hMr
    have hRead := finiteWindowCalibratedOrdinaryMask_of_seedMass
      w hLarge g ⟨L,hL⟩ κr ρ hκr.le hρ U hRawMass (fun q => (hU q).2) u
    have hX : X = gmt20NativeShellInput (packet7C3Parameters D) c L (zAt w g 0)
        (ordinary w g 0 L) :=
      congrArg (gmt20NativeShellInput (packet7C3Parameters D) c L (zAt w g 0)) ((hP J).2 0)
    rw [hX]
    exact hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
