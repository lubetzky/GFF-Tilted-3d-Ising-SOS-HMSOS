-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparationCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVOrderExhaustion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowConnected
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorPreparationBoundary
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeClassRecursion

/-! # The normalized physical preparation after formal order exhaustion -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Grassmann
open scoped FirstSourceGaussianBanach Topology

attribute [local instance] vacuumPlanarConnectedRing uvExternalBoundedSMul uvExternalContinuousSMul

private theorem shellLogOrder_even
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) {W : Algebra G.modes}
    (hW : GrassmannEven W) (d : ℕ) :
    GrassmannEven (physicalShellLogOrder G A V k W d) := by
  let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
  let P := G.projection (physicalNativeShellChart A) (k+1)
  let F := (externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap
  let M := firstSourceExternalMomentSeries F W
  rw [grassmannEven_iff_parityMap]
  change parityMap _ (firstSourceOrdinaryLogCoefficient M d) = _
  rw [firstSourceOrdinaryLogCoefficient_map]
  congr 1
  ext j
  simp only [PowerSeries.coeff_map, M, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
  apply congrArg (((j.factorial : ℂ)⁻¹) • ·)
  apply (grassmannEven_iff_parityMap _).mp
  change GrassmannEven (finiteVolumeShellMoment C LinearMap.id P (W ^ j))
  apply shellMoment_even
  induction j with
  | zero => simpa using grassmannEven_algebraMap G.modes 1
  | succ j ih => rw [pow_succ]; exact ih.mul hW

/-- Exhaust the independent formal shell orders at the actual incoming
interaction. Absolute convergence in the full retained algebra gives the
normalized preparation at the next depth, in the same field units as
the finite cutoffs. -/
theorem tendsto_prepareAtShellLogCutoff_of_summable
    {T : RGTorusShape} {E : Finset CoefficientRgEdge}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E)
    (hEven : GrassmannEven (Z X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0) :
    let W := preparedInteraction G A V Z k
    Summable (fun d => ‖physicalShellLogOrder G A V k (W X) d‖) →
    Tendsto (fun F => prepareAtShellLogCutoff G A V k F W X)
      atTop (𝓝 (preparedInteraction G A V Z (k+1) X)) := by
  intro W hSum
  let a := grassmannScalarPart G.modes
  let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
  let P := G.projection (physicalNativeShellChart A) (k+1)
  let order := physicalShellLogOrder G A V k (W X)
  let M := ∑' d, order d
  let Y := moment G A V Z (k+1) X
  let u := a (moment G A V Z k X)
  let J := bilinearForm G.modes (kineticSubtraction G A V (k+1))
  let S := (fieldMap G A V (k+1)).toLinearMap.toContinuousLinearMap
  obtain ⟨hNil, hShell⟩ := preparedInteraction_exp G A V Z k X hEven hVac
  have hPreparedEven : GrassmannEven (W X) := by
    let Q := parityMap (GeneratorSpace G.modes)
    have hYEven := moment_even G A V Z X hEven k
    have hYp : Q (moment G A V Z k X) = moment G A V Z k X :=
      (grassmannEven_iff_parityMap _).mp hYEven
    have hConnectedEven : GrassmannEven (connected G (moment G A V Z k X)) := by
      rw [grassmannEven_iff_parityMap]
      unfold connected
      rw [show ∀ U : Algebra G.modes, Q (finiteVolumeConnectedInteraction U) =
        finiteVolumeConnectedInteraction (Q U) from finiteVolumeConnectedInteraction_map (-LinearMap.id),
        map_smul, hYp]
    unfold W preparedInteraction
    split
    · exact hConnectedEven
    · exact map_even _ (hConnectedEven.add (bilinearForm_even _))
  have hResum := shellMoment_eq_centeredOrders_of_summable
    C P (W X) hSum (fun d => shellLogOrder_even G A V k hPreparedEven d)
  let regularOrderRat : NormedAlgebra ℚ (Algebra G.modes) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hEval : finiteVolumeShellMoment C LinearMap.id P (NormedSpace.exp (W X)) = u⁻¹ • Y := by
    rw [finiteVolume_exp_eq_nilpotent_exp _ hNil]
    exact hShell
  change a (finiteVolumeShellMoment C LinearMap.id P (NormedSpace.exp (W X))) = Complex.exp (a M) ∧
    connected G (finiteVolumeShellMoment C LinearMap.id P (NormedSpace.exp (W X))) =
      M - a M • 1 at hResum
  rw [hEval] at hResum
  have hConnected : connected G Y = M - a M • 1 :=
    (connected_smul G Y (inv_ne_zero hVac)).symm.trans hResum.2
  have hZero : order 0 = 0 := by simp [order, physicalShellLogOrder, firstSourceOrdinaryLogCoefficient]
  have hCenter := tendsto_centeredOrders_add order hZero hSum J
  have hLimit := (S.continuous.tendsto (M - a M • 1 + J)).comp hCenter
  change Tendsto (fun F => prepareAtShellLogCutoff G A V k F W X) atTop
    (𝓝 (fieldMap G A V (k+1) (connected G Y + J)))
  rw [hConnected]
  exact hLimit

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
