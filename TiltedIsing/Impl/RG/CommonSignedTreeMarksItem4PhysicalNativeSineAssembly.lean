-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalNativeSinePrescribed

/-! # Native prescribed covariance from the actual folded top and inner shells -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Metric
open scoped ENNReal

/-- Apply the native prescribed-history theorem with the actual folded
top pairing controlled at incoming ratio zero. The positive-shell tangent
and reverse correction use the same folded displaced line and
Gram norms. The signed sums and restricted masses use the native sampler. -/
theorem chartTwoStartUnit_prescribedCovariance_of_topControl (D : InfraredShellData)
    {κTop cTop gTop : ℝ} (hκTop : 0 < κTop)
    (hTop : ∀ v : JetFlowLocalVector, Nonempty (JetKernelTreeShellControl
      ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (v, 0)))
      κTop (infraredScale D 0) cTop gTop)) :
    let K := chartTwoStartUnitCandidate D
  ∃ cap : ℝ, 0 < cap ∧
    ∃ (Q Qin : JetKernelTreeNormParameters) (Qout : ℕ → JetKernelTreeNormParameters)
      (ε₀ κ b C rWide r R₀ : ℝ),
      0 < ε₀ ∧ ε₀ ≤ 1 / 96 ∧ 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < r ∧
      r < rWide ∧ rWide < 1 ∧ 0 < R₀ ∧ Q.s = infraredScale D 0 ∧ Q.κ ≤ cap ∧
      (∀ J, 0 < (Qout J).κ ∧ 1 ≤ (Qout J).ρ ∧ (Qout J).s = infraredScale D (J + 1)) ∧
      ∀ (W : RenormalizedQuasiparticleInteraction), W.fermiPoint = K.p →
      ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
      ∀ (V : JetKernel K.p), wickJoinedNormAt V Q.κ Q.ρ Q.s < ENNReal.ofReal (ε.val * R₀) →
      ∀ (J : ℕ),
      ∃ B R : Item4PhysicalHistory J → JetKernelTreeFullSpace K.p (Qout J),
        ∀ x ∈ ball (0 : Item4PhysicalHistory J) ε.val,
          let h := item4PhysicalHistory x
          (B x).val = K.step (j := J) (fun i => h i.val) (K.prescribed V h J) ∧
          (R x).val = K.rem (J + 1) (B x).val ∧
          HasFDerivAt B (fderiv ℂ B x) x ∧ HasFDerivAt R (fderiv ℂ R x) x ∧
          ∀ (v : Item4PhysicalHistory J) (η : ℕ → ℝ), (∀ k, 0 < η k) →
            (∀ k, ‖(item4PhysicalHistory v k).2‖ ≤ η k) →
            let p : Item4Pencil K := ⟨JetKernel.zero K.p, h,
              chartTwoStartUnit_prescribedTangent (item4PhysicalHistory v) h, η, ε.val, 0⟩
            ∃ (y : Item4EndpointCoordinates K.p Qin J) (L : Item4Lift K Qin (Qout J) J),
              let d := item4PhysicalPrefixDirection (Q := Qin) v ε.val η
              y.endpoint.smul (ε.val : ℂ) = V ∧ y.2 = 0 ∧ y ∈ ball 0 r ∧
              HasSum (fun a => L.marked a y d) (fderiv ℂ B x v) ∧
              HasSum (fun a => L.trimMarked a y d) (fderiv ℂ R x v) ∧
              (∀ a, (L.marked a y d).val = p.mark y d a ∧
                (L.trimMarked a y d).val = K.rem (J + 1) (p.mark y d a)) ∧
              ∀ k : Fin (J + 1), p.RestrictedMass y d 0 κ b C k := by
  obtain ⟨c₁, cΓ, cap, hc₁, hcΓ, hcap, hPrim⟩ :=
    chartTwoStartUnit_prescribedPrimitive_of_topControl D hκTop hTop
  exact ⟨cap, hcap, chartTwoStartUnit_prescribedCovariance_of_primitive D hc₁ hcΓ hcap hPrim⟩

end TiltedIsing.Impl.Reference.GMT17Native
