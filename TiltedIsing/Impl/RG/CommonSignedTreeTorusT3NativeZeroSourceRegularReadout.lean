-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeKernelReferenceGenerated
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import all TiltedIsing.Impl.RG.DiracParityFullQuartic

/-! # The scalar orders in the native regular preparation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

/-- The native prefix relation fixes exactly the states used by the
ordered regular moment and prepared-row APIs. -/
theorem PhysicalT3ReferenceHistory.eq_state
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (j : ℕ) : u j = PhysicalT2BulkHistory.state A V j := by
  induction j with
  | zero => exact h.1
  | succ j ih =>
    have hStep : u (j+1) = (physicalKernelChart A false).referenceAdvance
        (physicalT2ReferenceScalar A) (u j) := h.2 j
    rw [hStep, ih]
    rfl

/-- The actual source-free native regular input in the shell's contraction
units. At zero it is the normalized UV connected interaction. At positive
shells the kinetic subtraction precedes the one field division. -/
@[expose] def physicalT3NativeRegularPrepared
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (j : ℕ) : Algebra G.modes :=
  let Y := physicalT3RegularMoment G A u UV j
  let W := finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)
  if j = 0 then W else
    let K := Matrix.diagonal fun i =>
      -KernelChart.z (u j).1 * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
    ExteriorAlgebra.map (diracScalarGeneratorMap ((1 + KernelChart.z (u j).1)^(-(1/2 : ℂ))) id id)
      (W + bilinearForm G.modes K)

private theorem nativeRegularPrepared_eq_map
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) (UV : Algebra G.modes) (j : ℕ) :
    physicalT3NativeRegularPrepared G A u UV j =
      ExteriorAlgebra.map (diracScalarGeneratorMap (nativeRegularFieldScale u j) id id)
        (nativeVacuumInput (physicalT3RegularMoment G A u UV j) (nativeRegularKinetic G u j)) := by
  cases j with
  | zero =>
    unfold physicalT3NativeRegularPrepared nativeVacuumInput nativeRegularFieldScale nativeRegularKinetic
    dsimp only
    rw [ite_eq_left rfl, show bilinearForm G.modes 0 = 0 by simp [bilinearForm], add_zero]
    have hId : diracScalarGeneratorMap (n := G.modes) 1 id id = LinearMap.id := by
      rw [diracScalarGeneratorMap, one_smul]
      exact gaussianGeneratorMap_id _
    rw [hId, ExteriorAlgebra.map_id, AlgHom.id_apply]
  | succ j =>
    simp only [physicalT3NativeRegularPrepared, nativeVacuumInput, nativeRegularFieldScale,
      nativeRegularKinetic, Nat.succ_ne_zero, ite_false]

/-- The native regular vacuum reads the formal connected coefficient of
the full shell preparation at each arity. This is the coefficient for
the original covariance and the original prepared interaction, after
moving the square of the field map out of the scalar functional. -/
theorem physicalT3_nativeRegularVacuumOrder_eq_prepared_of_history
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (UV : Algebra G.modes) (j r : ℕ) :
    let C := physicalTorusGridMatrix G A j (u j).1
    physicalT3NativeRegularVacuumOrder G A u UV j r =
      firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C)
          (physicalT3NativeRegularPrepared G A u UV j)) r := by
  intro C
  have hC : nativeRegularCovariance G A u j = C := by
    cases j with
    | zero =>
      dsimp only [nativeRegularCovariance, C]
      rw [h.1] <;> rfl
    | succ j => rfl
  rw [physicalT3NativeRegularVacuumOrder, nativeVacuumOrder, hC, nativeRegularPrepared_eq_map]
  apply congrArg (fun f => firstSourceOrdinaryLogCoefficient f r)
  apply PowerSeries.ext
  intro n
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk]
  congr 1
  rw [← map_pow]
  exact (LinearMap.congr_fun
    (gaussianCovarianceFunctional_scalar_change
      ((nativeRegularFieldScale u j)^2 • C) C (nativeRegularFieldScale u j) rfl) _).symm

end

end TiltedIsing.Impl.RG.Packet3
