-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarFlowMarkedTrees
public import TiltedIsing.Impl.RG.JetKernelFlowSamplingStatements
public import TiltedIsing.Impl.RG.JetKernelSharpFlowBound
import Mathlib.Tactic

/-! # Normalization reserve for planar marked trees -/

public section
namespace TiltedIsing.Impl.RG

/-- The marked-tree normalization reserve follows from the prescribed
normalization bound and the reserves built into the flow constants. -/
theorem referencePlanar_markedTree_normalization_reserve
    (C : JetFlowConstants) (H : JetKernelPrescribedHistory) (j : ℕ) (ε : ℝ)
    (hε : ε ≤ C.ε₀) (hnorm : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε) :
    ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
  intro h hh
  have hε96 : ε ≤ 1 / 96 := hε.trans (C.epsilon_le.trans (min_le_left _ _))
  have hz := jetSharp_normalization_reserve _ ((hnorm h hh).trans hε96)
  have hg := C.gram_reserve
  linarith

/-- Construct the marked-tree flow assumptions without a separate
normalization-reserve hypothesis. -/
theorem referencePlanar_markedTreeFlow_of_bounds {p : Fin 2 → ℝ × ℝ}
    (C : JetFlowConstants) (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (j : ℕ) (ε δ : ℝ)
    (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hstep : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h))
    (hnorm : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
    (htrim : ∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hlocal : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hsmall : ∀ h ≤ j, (C.c₁ / C.cΓ) *
      (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1) :
    ReferencePlanarMarkedTreeFlow C G D H j ε δ :=
  ⟨hδε, hε, hstep, hnorm,
    referencePlanar_markedTree_normalization_reserve C H j ε hε hnorm,
    htrim, hlocal, hsmall⟩

end TiltedIsing.Impl.RG
