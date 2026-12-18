-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
public import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointAggregate
import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration

/-! # Bare input chart norm of the physical first integration -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

private theorem normAt_le_initialMomentNorm
    {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    K.normAt κ ρ s ≤ K.initialMomentNorm κ ρ s := by
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  refine (K.degreeNorm_le_initialMomentMass κ s hs n).trans (mul_le_mul_left ?_ _)
  exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.factorial_le (Nat.le_succ (n + 1)))

set_option backward.isDefEq.respectTransparency false in
/-- The spatial and degree reserves of the signed first-step series
bound the chart norm before the bare shell. Finiteness of the anchored
series suffices for periodizing the physical zero-jet input
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingPhysicalJet_normAt_le_anchored
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (sites : ℕ ≃ HexCoord) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    (a c radius : {x : ℝ // 0 < x}) (p : Fin 2 → ℝ × ℝ)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val < momentumTorusDistance (p ω) (p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites member) a c ≠ ⊤)
    (ε : ConditionalRGDegreeParameter) (s κ : {x : ℝ // 0 < x}) (ρ η : ℝ)
    (hs : s.val ≤ 1) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hη : 0 < η) (hmargin : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hreserve : 4 / ε.val ≤ c.val) :
    let K := movingFirstStepSignedKernel Q D L packing 1 sites member
    let V := (movingFirstStepPhysicalInteraction Q L packing D member sites a c radius p hp hK).toJetKernel
    V.normAt κ.val ρ s.val ≤
      ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s.val ^ 2)⁻¹) *
        anchoredKernelNorm K a c := by
  intro K V
  let W := movingFirstStepPhysicalInteraction Q L packing D member sites a c radius p hp hK
  have hmoment := W.initialMomentNorm_le_endpointNorm ε s κ ρ hρ hρε
  have hkernel : W.kernel = coefficientRgTorusFirstStepOrderedBulkKernel K p := rfl
  rw [hkernel, coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm] at hmoment
  exact (normAt_le_initialMomentNorm V κ.val ρ s.val s.property.le).trans
    (hmoment.trans (initialEndpoint_norm_le K p ε s κ η a c hs hη hmargin hreserve))

end TiltedIsing.Impl.Transfer
