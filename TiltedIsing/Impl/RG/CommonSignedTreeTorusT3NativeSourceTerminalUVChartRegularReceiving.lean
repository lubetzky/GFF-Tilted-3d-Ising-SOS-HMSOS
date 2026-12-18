-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothLift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothSiteMap

/-! # Signed receiving on the original lifted UV slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The full exterior image sum on a regular history is the bare lifted
smooth wave times its site gauge. The equality holds before the
terminal projection and hence on every test of the weighted chart. -/
theorem physicalT3_uvSmoothOutgoingVector_eq_regularLiftWave
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0) (o : X[T] → HexCoord)
    (ho : ∀ q, (o q : X[T]) = q)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    {E : Finset CoefficientRgEdge} {k m n : ℕ} {word : Fin (m+1) → E}
    (a : PhysicalFieldRegularAllocatedHistory D T word k n) (u : a.Lifts hT)
    (l : Fin (Fintype.card (FirstTreeInputSlot (physicalTorusOuterWords a.outer.1)))) :
    let p := firstTreeInputSlotLabel (physicalTorusOuterWords a.outer.1) l
    let x := a.liftedSlot hT u l
    let gauge := if p.2 = 0 then torusFirstTreesBlackSiteGauge G.twist x
      else torusFirstTreesWhiteSiteGauge G.twist x
    physicalT3UVSmoothOutgoingVector G S O cut r o p =
      gauge • physicalFieldBarePlanarSmoothWave G S O (x, decide (p.2 = 0)) := by
  intro p x gauge
  have hq : (x : X[T]) = rgBerezinCoordinateIndex T p.1 := (a.liftedSlot_spec hT u l).1
  rw [physicalT3_uvSmoothOutgoingVector_eq_outerSiteMap G S O cut r o ho p]
  simpa only [gauge, physicalTorusOuterWordVector, Bool.decide_coe, decide_eq_true_eq] using
    physicalFieldSmoothSiteMap_eq_gauge_smul_wave G S O cut r hr hsep hslow
      (x, decide (p.2 = 0)) p.1 hq

end TiltedIsing.Impl.RG.Packet3
