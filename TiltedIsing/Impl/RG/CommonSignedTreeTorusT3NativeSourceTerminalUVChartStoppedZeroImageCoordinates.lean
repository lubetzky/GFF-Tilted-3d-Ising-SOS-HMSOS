-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVZeroImageMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumT3PlaneImageFibre

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Grassmann Lozenge Packet3 Transfer Weak51

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- Specialize the relative-image production identity to the original
source positions and put the bare history in the order of the UV pin readout. -/
theorem zeroImage_coordinates_of_imageProduction
    (T : Packet8NativeTrajectoryAt hb hx w d) {S : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid S) (M : LastModeMovingCoordinates S G.twist)
    (U : SourceWord → Raw) (hU : T.correctedSource = physicalNativeUVBulkSource T.outer U)
    {m : ℕ} (marks : Fin (m+1) → CoefficientRgEdge) (I : Finset (Fin (2 * G.modes))) :
    let A := movingNativeChart T.outer
    let proj := ExteriorAlgebra.map (G.projection T.native 0)
    let read (v : Raw) := (monomialBasis G.modes).coord I
      (proj ((physicalKernelGrid G A).source 0 v))
    let Q k := Σ owner : Fin (m+1) → Fin (k+1), VacuumPlanarTuple S marks owner
    let H k := Σ p : Q k, PhysicalFieldBarePlanarHistory p.2.val.1 G.modes
    let bare k (i : H k) := physicalFieldBarePlanarCutoffRow (F.D.slice β) β (x,y)
      (T.packetOne.K T.weight).weights G M T.outer marks i.1.1 i.1.2 i.2 0 I
    (∀ γ : Fin m → rgPeriodLattice S.basis,
      read (physicalNativeUVBulkSource T.outer U (List.ofFn (vacuumLiftedSourceEdge S marks γ))) =
        ∑' k, ∑' i : {i : H k // i.1.2.val.2 = γ}, bare k i.val) →
    read (T.correctedSource (List.ofFn marks)) =
      ∑' k, ∑' i : {i : H k // i.1.2.val.2 = 0}, bare k i.val := by
  intro A proj read Q H bare hImage
  let γ : Fin m → rgPeriodLattice S.basis := 0
  have hWord := congrArg List.ofFn (vacuumLiftedSourceEdge_zero S marks)
  have hField : T.correctedSource (List.ofFn marks) =
      physicalNativeUVBulkSource T.outer U (List.ofFn (vacuumLiftedSourceEdge S marks γ)) :=
    (congrFun hU _).trans (congrArg (physicalNativeUVBulkSource T.outer U) hWord.symm)
  exact (congrArg read hField).trans (hImage γ)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
