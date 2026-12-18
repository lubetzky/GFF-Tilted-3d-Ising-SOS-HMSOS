-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CriticalFlowNativeResponseMember

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

local instance s8TrajectoryFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
variable {S : S8Selection F W} {Nseed : ℕ} {β d : ℝ}

/-- Read the running native trajectory on the same member and marked first
step as the S-8 receiving windows. -/
@[expose] noncomputable def S8SelectorPoint.toNativeTrajectory
    (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal d)
    (c : SourceCriticalCoordinates) :
    Packet8NativeTrajectoryAt p.hβ p.ξ.property p.i.val d :=
  ⟨W, S.support.val, S.s, S.b, S.P, p.i, rfl, p.sites, S.A, S.ε, p.y, hm, c⟩

/-- The S-8 receiver and the running trajectory use the same compensated
endpoint, with the marked finiteness proof irrelevant. -/
theorem S8SelectorPoint.toNativeTrajectory_compensated
    (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal d)
    (c : SourceCriticalCoordinates) (hw : p.Marked) :
    (p.toNativeTrajectory hm c).compensated = p.kernel hw := by
  rfl

/-- Retain the causal history, field normalization and sampled input on the
trajectory read from this receiver's matched endpoint. -/
theorem S8SelectorPoint.exists_toNativeTrajectory_of_causalMatch
    (p : S8SelectorPoint S Nseed β)
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal d)
    {κ ρ : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput
      (physicalNativeShellChart (movingNativeChart (S.P.O p.i p.y))) κ ρ)
    (hw : p.Marked) (hV : M.initialInteraction = p.kernel hw) (hM : M.FlowIsCausal) :
    ∃ c : SourceCriticalCoordinates,
      let T := p.toNativeTrajectory hm c
      T.compensated = M.initialInteraction ∧
      T.history = M.flow.history ∧ T.normalization.Z = M.referenceNormalization ∧
      T.shells = M.normalizedShells ∧ T.prescription = M.prescribedHistory := by
  obtain ⟨c, hComp, hH, hZ, hShell, hPresc, _, _⟩ :=
    physicalPacketFive_nativeResponseMember_of_causalMatch p.hβ p.ξ.property
      S.P p.i p.y p.sites S.A S.ε hm M hV hM
  exact ⟨c, hComp, hH, hZ, hShell, hPresc⟩

end TiltedIsing.Impl.RG.Packet3
