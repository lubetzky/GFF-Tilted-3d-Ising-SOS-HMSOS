-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartS8Trajectory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartImageMemberProduction
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedZeroImageCoordinates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartStoppedProductionEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageFibre

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

local instance stoppedS8ZeroImageOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Reassociate the signed bare history and specialize the relative-image
production equality to the original ordered source positions of this frame. -/
theorem s8Stopped_zeroImageCoordinates_of_bareImageProduction
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {Nseed : ℕ} (p : S8SelectorPoint S Nseed β) {d : ℝ}
    (hm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert
      (S.P.K p.i) S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal d) (critical : SourceCriticalCoordinates)
    (a c : {z : ℝ // 0 < z})
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel p.cert (S.P.K p.i) S.P.packingSize
      (S.P.packing p.i) 1 p.sites p.y) a c ≠ ⊤)
    {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge) (I : Finset (Fin (2 * p.G.modes))) :
    let O := S.P.O p.i p.y
    let K := S.P.K p.i
    let T := p.toNativeTrajectory hm critical
    let V := (movingFirstStepPhysicalInteraction p.cert S.P.packingSize (S.P.packing p.i)
      K p.y p.sites a c (movingNativeScale O.shell.dStar) O.shell.p
      (physicalT2_nativeSeparated O) hK).toJetKernel
    let U : SourceWord → Raw := fun w => match w with
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val p.y.val).value
      | f :: fs => firstStepOrderedSourceEndpoint
          (movingFirstStepBulkKernel p.cert K S.P.packingSize (S.P.packing p.i) p.sites p.y)
          O.shell.p (f,fs)
    let A := movingNativeChart O
    let proj := ExteriorAlgebra.map (p.G.projection T.native 0)
    let H k := Σ owner : Fin (m+1) → Fin (k+1),
      Σ v : VacuumPlanarTuple p.T marks owner, PhysicalFieldBarePlanarHistory v.val.1 p.G.modes
    let row k (x : H k) := physicalFieldBarePlanarCutoffRow (F.D.slice β) β p.ξ.val K.weights
      p.G p.frame O marks x.1 x.2.1 x.2.2 0 I
    (∀ γ : Fin m → rgPeriodLattice p.T.basis,
      (monomialBasis p.G.modes).coord I
        (proj ((physicalKernelGrid p.G A).source 0
          (physicalNativeUVBulkSource O U (List.ofFn (vacuumLiftedSourceEdge p.T marks γ))))) =
        ∑' k, ∑' x : {x : H k // x.2.1.val.2 = γ}, row k x.val) →
    let Q k := Σ owner : Fin (m+1) → Fin (k+1), VacuumPlanarTuple p.T marks owner
    let H' k := Σ v : Q k, PhysicalFieldBarePlanarHistory v.2.val.1 p.G.modes
    (monomialBasis p.G.modes).coord I
      (proj ((physicalKernelGrid p.G A).source 0 (T.correctedSource (List.ofFn marks)))) =
      ∑' k, ∑' x : {x : H' k // x.1.2.val.2 = 0},
        physicalFieldBarePlanarCutoffRow (F.D.slice β) β p.ξ.val K.weights p.G p.frame O
          marks x.val.1.1 x.val.1.2 x.val.2 0 I := by
  intro O K T V U A proj H row hProd Q H'
  have hEndpoint : T.correctedSource = physicalNativeUVBulkSource O U :=
    T.correctedSource_eq_imageProductionEndpoint_of_normWeights a c hK
  apply T.zeroImage_coordinates_of_imageProduction p.G p.frame U hEndpoint marks I
  intro γ
  refine (hProd γ).trans (tsum_congr (fun k => ?_))
  let e : {x : H' k // x.1.2.val.2 = γ} ≃ {x : H k // x.2.1.val.2 = γ} :=
    { toFun := fun x => ⟨⟨x.val.1.1, x.val.1.2, x.val.2⟩, x.property⟩
      invFun := fun x => ⟨⟨⟨x.val.1, x.val.2.1⟩, x.val.2.2⟩, x.property⟩
      left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, _⟩; rfl
      right_inv := by rintro ⟨⟨_, ⟨_, _⟩⟩, _⟩; rfl }
  exact (e.tsum_eq _).symm

end TiltedIsing.Impl.RG.Packet3
