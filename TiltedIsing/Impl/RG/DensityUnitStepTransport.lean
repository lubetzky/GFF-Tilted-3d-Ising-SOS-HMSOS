-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityUnitNormalizedTrim
public import TiltedIsing.Impl.RG.DensityNativeUnitProbe
import TiltedIsing.Impl.RG.DensityInitialContractions

/-! # Positive-lag Item 5 transfer and native unit read -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- After the birth shell, the prepared unit remainder evolves by its
direct carry and the signed marked contraction, followed by the receiving
trim in outgoing field units. -/
theorem Item5PrimitivePrefix.withUnitSource_sourcePrepared_succ_eq_normalizedCarry
    {D : KernelChart} (B : Item5PrimitivePrefix D) {k j : ℕ} (hk : k < j)
    (e : CoefficientRgEdge) (a b : Fin 2)
    (hζ : (B.history (j + 1)).2 = B.outgoing j) :
    let P := B.withUnitSource k e a b
    let U := P.sourcePrepared j [e]
    P.sourcePrepared (j + 1) [e] =
      D.sourceR (j + 1) e (sourceRGRawNormalize (1 + B.outgoing j)
        (sourceRGRawAdd U
          (sourceRGRawMarkedContraction (B.paired j) (B.sourcePrepared j []) U))) := by
  intro P U
  rw [B.withUnitSource_sourcePrepared_succ_after_birth hk.le e a b, hζ]
  change sourceRGRawNormalize (1 + B.outgoing j)
    (D.sourceR (j + 1) e (orderedField (B.paired j) (P.sourcePrepared j) [e])) = _
  rw [D.sourceR_normalize, orderedField_singleton_eq_carry_add_marked,
    B.withUnitSource_sourcePrepared_nil]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped Topology

/-- A limit of the four-corner receiving row in outgoing units supplies
the actual native unit column on the same selected chart. -/
theorem selectedNativeBirthColumn_tendsto_of_fourCorner
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      ∀ (w : ℤˣ) (j t : ℕ) (v : ℂ),
        Tendsto (fun L : ℝ =>
          let U := if t = j then nativeSourceUnit D g w L j else nativeBirthIterate D g w L j t
          (finiteLocalValues (packet7InitialRadius D) L (nativeReceivingTransfer D g L j U)).nu w /
            nativeDivisor D g (j + 1) - if t = j then nativeCarry D j g else 0)
          atTop (𝓝 v) →
        Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t) atTop (𝓝 v) := by
  obtain ⟨d, hd, hAt⟩ := selectedNativeBirthColumn_eq_fourCorner_outgoing P
  refine ⟨d, hd, ?_⟩
  intro i g hg D w j t v hLimit
  apply hLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (1 / (packet7InitialRadius D / 2))] with L hL hSide
  have hp : 0 < packet7InitialRadius D / 2 := half_pos (packet7InitialRadius_pos D)
  have hside : 1 ≤ (packet7InitialRadius D / 2) * L := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp hSide
  exact (hAt i g hg w L hL hside j t).symm

end TiltedIsing.Impl.Reference.Packet7R1
