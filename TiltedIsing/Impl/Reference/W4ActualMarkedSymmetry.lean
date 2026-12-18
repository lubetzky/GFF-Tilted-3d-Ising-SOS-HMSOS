-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInitialSymmetry
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.NativeColumnSymmetry
import all TiltedIsing.Impl.Reference.PositionTargetSupport

/-! # Symmetries for the full marked depth-zero insertion -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The actual full calibrated insertion meets the incoming evenness and
translation conditions of the signed torus shell. -/
theorem nativeW4CalibratedInsertion_even_translate
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L) (T : ℝ) :
    let c := packet7InitialRadius D
    let x := nativeCalibratedInsertion D g w L 0
    parityMap _ x = x ∧ ∀ z, nativeOrdinaryTranslate c L T z x = x := by
  refine ⟨parityMap_nativeCalibratedInsertion D g w L 0, ?_⟩
  intro z
  simp only [nativeCalibratedInsertion, map_smul]
  rw [translate_sourceUV (packet7C3Parameters D) packet7C3UVProfile
    (packet7InitialRadius_pos D) hL packet7Gaussian g T z w w]

/-- With the UV interaction limit, the centered output of the full
calibrated insertion has the two symmetries used by the torus corner bound. -/
theorem selectedNativeW4CalibratedRemainder_symmetry_of_uvInteractionLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L →
        ∀ {H : Alg (irDim c L)},
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
          g c L w H →
        let y := nativeReceivingRemainder D g w L 0 (nativeCalibratedInsertion D g w L 0)
        nativeChargeMap c L y = y ∧
          packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL y =
            (Complex.I * ((w : ℤ) : ℂ)) • y := by
  obtain ⟨d, hd, hTurn⟩ := selectedNativeReceivingTransfer_quarterTurn P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c w L hL hSide H hUV y
  constructor
  · let Φ := (nativeChargeMap c L).toLinearMap
    have hT : ∀ j x, Φ (nativeReceivingTransfer D g L j x) =
        nativeReceivingTransfer D g L j (Φ x) := by
      intro j x
      simp only [Φ, AlgHom.toLinearMap_apply]
      exact nativeChargeMap_sourceTransfer (packet7C3Parameters D) packet7C3UVProfile c
        packet7Gaussian g j L x
    have hUnit (j : ℕ) : Φ (nativeSourceUnit D g w L j) =
        (1 : ℂ) • nativeSourceUnit D g w L j := by
      simpa only [Φ, AlgHom.toLinearMap_apply, one_smul] using nativeChargeMap_sourceUnit D g w L j
    have hx : Φ (nativeCalibratedInsertion D g w L 0) =
        (1 : ℂ) • nativeCalibratedInsertion D g w L 0 := by
      simp only [Φ, c, AlgHom.toLinearMap_apply, nativeCalibratedInsertion, map_smul, one_smul]
      rw [nativeChargeMap_sourcePotential_zero]
    simpa only [y, c, Φ, AlgHom.toLinearMap_apply, nativeReceivingRemainder, one_smul] using
      trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
        (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ 1 hT hUnit 0 hx
  · let Φ := (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL).toLinearMap
    let ω := Complex.I * ((w : ℤ) : ℂ)
    have hx : Φ (nativeCalibratedInsertion D g w L 0) =
        ω • nativeCalibratedInsertion D g w L 0 := by
      simp only [Φ, AlgHom.toLinearMap_apply, nativeCalibratedInsertion, map_smul]
      rw [quarterTurn_sourcePotential_zero_of_uvInteractionLimit _ _ _ _
        (packet7InitialRadius_pos D) hL w hUV, smul_comm _ ω]
    have hT : ∀ j x, Φ (nativeReceivingTransfer D g L j x) =
        nativeReceivingTransfer D g L j (Φ x) := by
      intro j x
      simp only [Φ, AlgHom.toLinearMap_apply]
      exact hTurn i g hg L hL hSide j x
    have hUnit (j : ℕ) : Φ (nativeSourceUnit D g w L j) = ω • nativeSourceUnit D g w L j :=
      quarterTurn_sourceUnit D g w hL j
    exact trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ ω hT hUnit 0 hx

end TiltedIsing.Impl.Reference.Packet7R1
