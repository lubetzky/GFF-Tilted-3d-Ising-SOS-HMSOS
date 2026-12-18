-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeInitialSymmetry
public import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.NativeColumnSymmetry
import TiltedIsing.Impl.Reference.NativeUVProbeLimit
import all TiltedIsing.Impl.Reference.PositionTargetSupport

/-! # Parity and translation of the calibrated initial column -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The calibrated initial column satisfies the parity and translation
conditions for the marked receiving transfer at every depth. -/
theorem selectedInitialIterate_even_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (T : ℝ) (j : ℕ),
        let x := nativeInitialIterate D g w L j
        parityMap _ x = x ∧ ∀ z, nativeOrdinaryTranslate c L T z x = x := by
  obtain ⟨d, hd, hTransport⟩ := selectedRemainderEvolution_even_translate P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c w L hL hSide T j x
  apply hTransport i g hg w L hL hSide T 0 j (nativeInitialInput D g w L)
  · simp only [nativeInitialInput, map_sub, map_smul]
    rw [parityMap_nativeCalibratedInsertion D g w L 0, parityMap_nativeSourceUnit D g w L 0]
  · intro z
    simp only [nativeInitialInput, nativeCalibratedInsertion, map_sub, map_smul]
    rw [translate_sourceUV (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius_pos D) hL packet7Gaussian g T z w w,
      nativeOrdinaryTranslate_nativeSourceUnit D g w L 0 T z]

/-- On a common selected disc the initial remainder and all its iterates
have the quarter-turn eigenvalue of their chirality. The period threshold
can be chosen before the iteration depth. -/
theorem selectedInitialIterate_quarterTurn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ w : ℤˣ, ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L), 1 ≤ (c/2)*L → ∀ j : ℕ,
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (nativeInitialIterate D g w L j) =
          (Complex.I * ((w : ℤ) : ℂ)) • nativeInitialIterate D g w L j := by
  obtain ⟨dT, hdT, hTurn⟩ := selectedNativeReceivingTransfer_quarterTurn P
  obtain ⟨dU, A, hdU, hA, hUV⟩ := selectedNativeUVInteraction_probe_tendsto_uniform P
  refine ⟨min dT dU, lt_min hdT hdU, ?_⟩
  intro i g hg D c w
  obtain ⟨H, p, hH, hp, hBound⟩ :=
    hUV i g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_right ..))) w
  filter_upwards [hH] with L hL
  intro hPos hSide j
  let Φ := (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hPos).toLinearMap
  let μ := Complex.I * ((w : ℤ) : ℂ)
  have hT : ∀ k x, Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) :=
    fun k x => hTurn i g (hg.trans_le (min_le_left ..)) L hPos hSide k x
  have hUnit (k : ℕ) : Φ (nativeSourceUnit D g w L k) = μ • nativeSourceUnit D g w L k :=
    quarterTurn_sourceUnit D g w hPos k
  have hR : ∀ k x, Φ x = μ • x → Φ (nativeReceivingRemainder D g w L k x) =
      μ • nativeReceivingRemainder D g w L k x :=
    fun k x hx => trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ μ hT hUnit k hx
  exact sourceRemainderEvolution_eigen (nativeReceivingRemainder D g w L) Φ μ hR 0 j
    (quarterTurn_initialInput_of_uvInteractionLimit D g w hPos hL)

end TiltedIsing.Impl.Reference.Packet7R1
