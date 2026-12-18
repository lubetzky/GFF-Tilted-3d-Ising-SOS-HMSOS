-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnSymmetry

/-! # Quarter-turn symmetry for all selected birth columns -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Every trimmed iterate of a local birth has the same quarter-turn
eigenvalue as its unit density on a common selected disc. -/
theorem selectedBirthIterate_quarterTurn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L → ∀ j t : ℕ,
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL (nativeBirthIterate D g w L j t) =
          (Complex.I * ((w : ℤ) : ℂ)) • nativeBirthIterate D g w L j t := by
  obtain ⟨d, hd, hTurn⟩ := selectedNativeReceivingTransfer_quarterTurn P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c w L hPos hSide j t
  let Φ := (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hPos).toLinearMap
  let μ := Complex.I * ((w : ℤ) : ℂ)
  have hT : ∀ k x, Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) :=
    fun k x => hTurn i g hg L hPos hSide k x
  have hUnit (k : ℕ) : Φ (nativeSourceUnit D g w L k) = μ • nativeSourceUnit D g w L k :=
    quarterTurn_sourceUnit D g w hPos k
  have hR : ∀ k x, Φ x = μ • x → Φ (nativeReceivingRemainder D g w L k x) =
      μ • nativeReceivingRemainder D g w L k x :=
    fun k x hx => trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
      (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ μ hT hUnit k hx
  exact sourceRemainderEvolution_eigen (nativeReceivingRemainder D g w L) Φ μ hR (t+1) j
    (hR t _ (hUnit t))

end TiltedIsing.Impl.Reference.Packet7R1
