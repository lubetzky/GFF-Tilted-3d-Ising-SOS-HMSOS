-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularComparison
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceRegularReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuumOrders
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridRetainedHistory
import all TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalUnits
import TiltedIsing.Impl.RG.CoefficientRgReferenceVacuumContraction
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridDegreeReserve
import TiltedIsing.Impl.Transfer.LastModeMovingCausalCorrectionBudget
import Mathlib.Tactic

/-! # One unnormalized native successor from a prepared quotient chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped InnerProductSpace

noncomputable section

private theorem nativeRegularShellMoment_restrict
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (j : ℕ) (h : Hist j) (F : Algebra G.modes) :
    let D := physicalNativeShellChart A
    let C := physicalTorusGridMatrix G A j h
    let P := G.projection D j
    let Q := G.projection D (j+1)
    finiteVolumeShellMoment C LinearMap.id Q (ExteriorAlgebra.map P F) =
      finiteVolumeShellMoment C LinearMap.id Q F := by
  classical
  intro D C P Q
  let Γ := torusFirstStepModePeriodLattice T
  let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist D) ∘ G.grid
  let g i := criticalComplexShells D (physicalShellRatio h) false j (G.grid i).1 (q i)
  let S k := coefficientRgRetainedCutoffModes D k q
  have hC : C = Matrix.diagonal g := physicalTorusGridMatrix_eq_grid G A j h
  have hComp : Q.comp P = Q :=
    finiteVolumeActiveModeProjection_comp (S j) (S (j+1))
      (coefficientRgRetainedCutoffModes_succ_subset D j q)
  have hg (i : Fin G.modes) (hi : i ∉ S j) : g i = 0 := by
    have hzero : adaptedInfraredCutoff D j (q i) = 0 := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    have hnext : adaptedInfraredCutoff D (j+1) (q i) = 0 := by
      by_contra hn
      exact hi (coefficientRgRetainedCutoffModes_succ_subset D j q
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
    exact nativeRegularMultiplier_zero_of_inactive D j (physicalShellRatio h)
      (G.grid i).1 (q i) hzero hnext
  rw [← finiteVolumeShellMoment_restrict, hComp, LinearMap.id_comp, hC]
  exact finiteVolumeShellMoment_diagonal_project_noise (S j) g hg Q F

/-- A prepared finite interaction on the incoming active modes determines
the unnormalized native successor. The incoming augmentation is kept,
and the outgoing polynomial is in the current shell's field units. -/
theorem physicalT3_nativeRegularMoment_succ_of_prepared
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (UV : Algebra G.modes)
    (huv : GrassmannEven UV) (j : ℕ) (X : Algebra G.modes)
    (hX : IsNilpotent X) :
    let D := physicalNativeShellChart A
    let Y := physicalT3RegularMoment G A u UV j
    let a := grassmannScalarPart G.modes Y
    let P := ExteriorAlgebra.map (G.projection D j)
    a ≠ 0 →
    P (physicalT3NativeRegularPrepared G A u UV j) = P X →
    physicalT3RegularMoment G A u UV (j+1) =
      a • finiteVolumeShellMoment (physicalTorusGridMatrix G A j (u j).1)
        LinearMap.id (G.projection D (j+1)) (IsNilpotent.exp X) := by
  intro D Y a P ha hIn
  let W := finiteVolumeConnectedInteraction (a⁻¹ • Y)
  let K := nativeRegularKinetic G u j
  let B := bilinearForm G.modes K
  let f := ExteriorAlgebra.map (diracScalarGeneratorMap (n := G.modes) (nativeRegularFieldScale u j) id id)
  have hUnit : grassmannScalarPart G.modes (a⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ha]
  have hEven : GrassmannEven Y := physicalT3_regularMoment_even_of_uvEven G A u UV huv j
  obtain ⟨hW, hExp⟩ := finiteVolume_exp_connectedInteraction _ (hEven.smul _) hUnit
  have hY : Y = a • IsNilpotent.exp W := by
    rw [hExp, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have hB : IsNilpotent B := ⟨_, bilinearForm_pow_eq_zero K⟩
  have hWB : Commute W B := ((bilinearForm_even K).commute W).symm
  have hPrepared : physicalT3NativeRegularPrepared G A u UV j = f (W + B) :=
    nativeRegularPrepared_eq_map G A u UV j
  have hNil : IsNilpotent (physicalT3NativeRegularPrepared G A u UV j) :=
    by
      rw [hPrepared]
      exact (hWB.isNilpotent_add hW hB).map f
  have hProduct : f (Y * bilinearExp G.modes K) =
      a • IsNilpotent.exp (physicalT3NativeRegularPrepared G A u UV j) := by
    rw [hPrepared, ← IsNilpotent.map_exp (hWB.isNilpotent_add hW hB),
      IsNilpotent.exp_add_of_commute hWB hW hB, ← Dimers.bipartiteBilinearExp_eq_nilpotent_exp]
    conv_lhs => rw [hY]
    rw [smul_mul_assoc, map_smul]
  have hC : nativeRegularCovariance G A u j = physicalTorusGridMatrix G A j (u j).1 := by
    cases j with
    | zero =>
      dsimp only [nativeRegularCovariance]
      rw [h.1]
    | succ j => rfl
  rw [nativeRegularMoment_step, hC]
  change finiteVolumeShellMoment _ LinearMap.id _ (f (Y * bilinearExp _ K)) = _
  rw [hProduct]
  simp only [finiteVolumeShellMoment, map_smul]
  change a • finiteVolumeShellMoment _ LinearMap.id _
      (IsNilpotent.exp (physicalT3NativeRegularPrepared G A u UV j)) =
    a • finiteVolumeShellMoment _ LinearMap.id _ (IsNilpotent.exp X)
  congr 1
  rw [← nativeRegularShellMoment_restrict G A j (u j).1
      (IsNilpotent.exp (physicalT3NativeRegularPrepared G A u UV j)),
    ← nativeRegularShellMoment_restrict G A j (u j).1 (IsNilpotent.exp X)]
  change finiteVolumeShellMoment _ LinearMap.id _ (P (IsNilpotent.exp _)) =
    finiteVolumeShellMoment _ LinearMap.id _ (P (IsNilpotent.exp X))
  rw [IsNilpotent.map_exp hNil, IsNilpotent.map_exp hX, hIn]

/-- The signed successor in an arbitrary outgoing field unit. The scalar
orders are unchanged by this outgoing generator map. -/
theorem physicalT3_nativeRegularMoment_succ_of_normalizedChartOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (UV : Algebra G.modes) (huv : GrassmannEven UV)
    (κ ρ cGram : ℝ) (hρ : 0 < ρ) (hGram : 0 < cGram) (j : ℕ)
    (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (incoming : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hBal : WitnessGridChartBalanced incoming) :
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let g := PhysicalT2BulkHistory.shells A V j
    let s := infraredScale D.shell j
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let C := finiteVolumeBBFGridCovariance Γ (G.flavorTwist D) G.grid g
    let X := G.read D κ ρ j incoming
    let P := ExteriorAlgebra.map (G.projection D j)
    let Q := ExteriorAlgebra.map (G.projection D (j+1))
    let a := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j)
    let f : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes := t • LinearMap.id
    let orders := finiteVolumeBBFGridOrderChart Γ G.modes (G.flavorTwist D) g
      κ ρ s cGram hρ hs ζ incoming
    let vac r := grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient C LinearMap.id X r)
    let out := G.read D κ ρ (j+1) (∑' r, orders r)
    let Y := physicalT3RegularMoment G A u UV (j+1)
    let b := a * Complex.exp (∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r)
    a ≠ 0 →
    P (physicalT3NativeRegularPrepared G A u UV j) = P X →
    Summable (fun r => ‖orders r‖) →
    Summable (fun r => ‖vac r‖) →
    (∀ r, physicalT3NativeRegularVacuumOrder G A u UV j r = vac r) ∧
    grassmannScalarPart G.modes Y = b ∧ b ≠ 0 ∧
    ExteriorAlgebra.map f Y = b • IsNilpotent.exp (Q out) ∧
    finiteVolumeConnectedInteraction (b⁻¹ • ExteriorAlgebra.map f Y) = Q out := by
  intro D Γ g s hs C X P Q a f orders vac out Y b ha hIn hSum hVac
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
  have hX : IsNilpotent X :=
    finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ D.shell.p (G.flavorTwist D)
      G.grid κ ρ s incoming hBal
  have hBalOut : FiniteVolumeJetChart.Balanced (∑' r, orders r) :=
    FiniteVolumeJetChart.balanced_tsum _ (fun r =>
      finiteVolumeBBFGridOrderChart_balanced Γ G.modes (G.flavorTwist D) g
        κ ρ s cGram hρ hs ζ incoming hBal r)
  have hOut : IsNilpotent out :=
    finiteVolumeBBFGridChartPolynomial_nilpotent_of_balanced Γ D.shell.p (G.flavorTwist D)
      G.grid κ ρ (infraredScale D.shell (j+1)) _ hBalOut
  have hOrder : ∀ r, physicalT3NativeRegularVacuumOrder G A u UV j r = vac r :=
    physicalT3_nativeRegularVacuumOrder_eq_chart_of_projection G h UV κ ρ j incoming hIn
  have hC : physicalTorusGridMatrix G A j (u j).1 = C := by
    rw [physicalTorusGridMatrix_eq_grid, h.eq_state j]
    rfl
  have hStep := physicalT3_nativeRegularMoment_succ_of_prepared G h UV huv j X hX ha hIn
  rw [hC] at hStep
  have hRetain : finiteVolumeShellMoment C LinearMap.id (G.projection D (j+1))
      (IsNilpotent.exp X) = Q (finiteVolumeShellMoment C LinearMap.id LinearMap.id
        (IsNilpotent.exp X)) := by
    simpa only [LinearMap.comp_id] using finiteVolumeShellMoment_comp_retained C
      LinearMap.id (G.projection D (j+1)) (IsNilpotent.exp X)
  have hSigned := finiteVolumeNormalizedPartitionStep_eq_gridChart_of_summable Γ D.shell.p θ hθ
    g G.grid site κ ρ s cGram hρ hs hGram ζ t ht incoming
    ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs incoming).mp hBal)
  dsimp only at hSigned
  have hVacMap (r : ℕ) :
      grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient C f X r) = vac r := by
    dsimp only [vac, finiteVolumeBBFGridLogCoefficient]
    simp only [grassmannScalarPart_eq_augmentation]
    let aug : Algebra G.modes →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    change aug (firstSourceOrdinaryLogCoefficient _ r) = aug (firstSourceOrdinaryLogCoefficient _ r)
    rw [firstSourceOrdinaryLogCoefficient_map, firstSourceOrdinaryLogCoefficient_map]
    congr 1
    rw [firstSourceExternalMomentSeries_map, firstSourceExternalMomentSeries_map]
    apply PowerSeries.ext
    intro k
    simp only [PowerSeries.coeff_mk]
    congr 1
    change aug (finiteVolumeShellMoment C LinearMap.id f (X ^ k)) =
      aug (finiteVolumeShellMoment C LinearMap.id LinearMap.id (X ^ k))
    have he : grassmannScalarPart G.modes (finiteVolumeShellMoment C LinearMap.id f (X ^ k)) =
      grassmannScalarPart G.modes (finiteVolumeShellMoment C LinearMap.id LinearMap.id (X ^ k)) := by
      have hMap := finiteVolumeShellMoment_comp_retained C LinearMap.id f (X ^ k)
      rw [LinearMap.comp_id] at hMap
      rw [hMap, grassmannScalarPart_exteriorMap]
    change aug.toLinearMap (finiteVolumeShellMoment C LinearMap.id f (X ^ k)) =
      aug.toLinearMap (finiteVolumeShellMoment C LinearMap.id LinearMap.id (X ^ k))
    simpa only [grassmannScalarPart_eq_augmentation, aug] using he
  let M := finiteVolumeShellMoment C LinearMap.id f (IsNilpotent.exp X)
  let W := finiteVolumeBBFGridChartPolynomial Γ D.shell.p (G.flavorTwist D) G.grid
    κ ρ (s / 2) (∑' r, orders r)
  let vac' r := grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient C f X r)
  have hEqVac : vac' = vac := funext hVacMap
  change Summable (fun r => ‖orders r‖) → Summable (fun r => ‖vac' r‖) →
    IsNilpotent W → grassmannScalarPart G.modes M = Complex.exp (∑' r, vac' r) ∧
      finiteVolumeNormalizedPartitionStep C LinearMap.id f 0 (IsNilpotent.exp X) =
        IsNilpotent.exp W at hSigned
  rw [hEqVac] at hSigned
  have hApply := hSigned hSum hVac (by
    dsimp only [W]
    rw [← infraredScale_succ D.shell j]
    exact hOut)
  have hScalar : grassmannScalarPart G.modes M = Complex.exp (∑' r, vac r) := hApply.1
  have hn : grassmannScalarPart G.modes M ≠ 0 := hScalar.symm ▸ Complex.exp_ne_zero _
  have hNormalized : (grassmannScalarPart G.modes M)⁻¹ • M = IsNilpotent.exp out := by
    let W := finiteVolumeBBFGridChartPolynomial Γ D.shell.p (G.flavorTwist D) G.grid
      κ ρ (s / 2) (∑' r, orders r)
    have hW : W = out := by
      change finiteVolumeBBFGridChartPolynomial Γ D.shell.p (G.flavorTwist D) G.grid
        κ ρ (infraredScale D.shell j / 2) (∑' r, orders r) =
          finiteVolumeBBFGridChartPolynomial Γ D.shell.p (G.flavorTwist D) G.grid
            κ ρ (infraredScale D.shell (j+1)) (∑' r, orders r)
      rw [infraredScale_succ]
    have he : finiteVolumeNormalizedPartitionStep C LinearMap.id f
        0 (IsNilpotent.exp X) = IsNilpotent.exp W := hApply.2
    rw [hW, finiteVolumeNormalizedPartitionStep, IsNilpotent.exp_zero, mul_one] at he
    exact he
  have hM : M = (Complex.exp (∑' r, vac r)) • IsNilpotent.exp out := by
    rw [← hScalar, ← hNormalized, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hComm : f.comp (G.projection D (j+1)) = (G.projection D (j+1)).comp f := by
    simp [f, LinearMap.smul_comp, LinearMap.comp_smul]
  have hNext : ExteriorAlgebra.map f Y = b • IsNilpotent.exp (Q out) := by
    rw [show Y = a • finiteVolumeShellMoment C LinearMap.id (G.projection D (j+1))
      (IsNilpotent.exp X) by exact hStep, map_smul, hRetain]
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hComm,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    change a • Q (ExteriorAlgebra.map f (finiteVolumeShellMoment C LinearMap.id LinearMap.id
      (IsNilpotent.exp X))) = _
    rw [← finiteVolumeShellMoment_comp_retained, LinearMap.comp_id]
    change a • Q M = _
    rw [hM, map_smul, IsNilpotent.map_exp hOut, smul_smul]
    congr 1
    exact congrArg (fun x => a * Complex.exp x) (tsum_congr fun r => (hOrder r).symm)
  have hb : b ≠ 0 := mul_ne_zero ha (Complex.exp_ne_zero _)
  have hNil : IsNilpotent (Q out) := hOut.map Q
  refine ⟨hOrder, ?_, hb, hNext, ?_⟩
  · rw [← grassmannScalarPart_exteriorMap f Y, hNext, map_smul, grassmannScalarPart_eq_augmentation]
    let aug : Algebra G.modes →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    change b * aug (IsNilpotent.exp (Q out)) = b
    rw [IsNilpotent.map_exp hNil, isNilpotent_iff_eq_zero.mp (hNil.map aug),
      IsNilpotent.exp_zero, mul_one]
  · rw [hNext, smul_smul, inv_mul_cancel₀ hb, one_smul]
    exact finiteVolumeConnectedInteraction_nilpotentExp _ hNil

/-- Resum the prepared quotient chart on the native regular shell. Each
scalar order is the actual native vacuum order, and the unnormalized
successor retains their exponential and the incoming augmentation.
The chart contraction uses no field conversion on the output: the
next shell performs its own kinetic subtraction and field conversion. -/
theorem physicalT3_nativeRegularMoment_succ_of_chartOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (UV : Algebra G.modes) (huv : GrassmannEven UV)
    (κ ρ cGram : ℝ) (hρ : 0 < ρ) (hGram : 0 < cGram) (j : ℕ)
    (incoming : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hBal : WitnessGridChartBalanced incoming) :
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let g := PhysicalT2BulkHistory.shells A V j
    let s := infraredScale D.shell j
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let C := finiteVolumeBBFGridCovariance Γ (G.flavorTwist D) G.grid g
    let X := G.read D κ ρ j incoming
    let P := ExteriorAlgebra.map (G.projection D j)
    let Q := ExteriorAlgebra.map (G.projection D (j+1))
    let a := grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j)
    let orders := finiteVolumeBBFGridOrderChart Γ G.modes (G.flavorTwist D) g
      κ ρ s cGram hρ hs 1 incoming
    let vac r := grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient C LinearMap.id X r)
    let out := G.read D κ ρ (j+1) (∑' r, orders r)
    let Y := physicalT3RegularMoment G A u UV (j+1)
    let b := a * Complex.exp (∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r)
    a ≠ 0 →
    P (physicalT3NativeRegularPrepared G A u UV j) = P X →
    Summable (fun r => ‖orders r‖) →
    Summable (fun r => ‖vac r‖) →
    (∀ r, physicalT3NativeRegularVacuumOrder G A u UV j r = vac r) ∧
    grassmannScalarPart G.modes Y = b ∧ b ≠ 0 ∧
    Y = b • IsNilpotent.exp (Q out) ∧
    finiteVolumeConnectedInteraction (b⁻¹ • Y) = Q out := by
  simpa only [one_smul, ExteriorAlgebra.map_id, AlgHom.id_apply] using
    physicalT3_nativeRegularMoment_succ_of_normalizedChartOrders
      G h UV huv κ ρ cGram hρ hGram j 1 1 (by simp) incoming hBal

/-- Propagate the native prepared readout and the signed regular scalar
from the ultraviolet seed along the quotient chart recursion. The
restart equation is entirely on the chart side, in the receiving
shell's kinetic and field units. It can be supplied by a chart winding
estimate with inactive changes of representatives. -/
theorem physicalT3_nativeRegularPrefix_of_chartRecursion
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData} {V : JetKernel A.shell.p}
    {u : (j : ℕ) → KernelState (physicalKernelChart A false) j}
    (h : PhysicalT3ReferenceHistory A V u) (UV : Algebra G.modes) (huv : GrassmannEven UV)
    (uv : ℂ) (hUV : grassmannScalarPart G.modes UV = Complex.exp uv)
    (κ ρ cGram : ℝ) (hρ : 0 < ρ) (hGram : 0 < cGram) (J : ℕ)
    (incoming : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hBal : ∀ j < J, WitnessGridChartBalanced (incoming j)) :
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let g := PhysicalT2BulkHistory.shells A V
    let s := infraredScale D.shell
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
    let C j := finiteVolumeBBFGridCovariance Γ (G.flavorTwist D) G.grid (g j)
    let X j := G.read D κ ρ j (incoming j)
    let P j := ExteriorAlgebra.map (G.projection D j)
    let orders j := finiteVolumeBBFGridOrderChart Γ G.modes (G.flavorTwist D) (g j)
      κ ρ (s j) cGram hρ (hs j) 1 (incoming j)
    let vac j r := grassmannScalarPart G.modes
      (finiteVolumeBBFGridLogCoefficient (C j) LinearMap.id (X j) r)
    let out j := G.read D κ ρ (j+1) (∑' r, orders j r)
    P 0 (physicalT3NativeRegularPrepared G A u UV 0) = P 0 (X 0) →
    (∀ j < J, Summable (fun r => ‖orders j r‖) ∧ Summable (fun r => ‖vac j r‖)) →
    (∀ j < J, let z := KernelChart.z (u (j+1)).1
      let B := bilinearForm G.modes (Matrix.diagonal fun i =>
        -z * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i))
      let f := ExteriorAlgebra.map (diracScalarGeneratorMap (n := G.modes) ((1+z)^(-(1/2 : ℂ))) id id)
      P (j+1) (f (P (j+1) (out j) + B)) = P (j+1) (X (j+1))) →
    (∀ j < J, (∀ r, physicalT3NativeRegularVacuumOrder G A u UV j r = vac j r) ∧
      Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) ∧
    ∀ j ≤ J,
      P j (physicalT3NativeRegularPrepared G A u UV j) = P j (X j) ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) =
        Complex.exp (uv + ∑ k ∈ Finset.range j,
          ∑' r, physicalT3NativeRegularVacuumOrder G A u UV k r) := by
  intro D Γ g s hs C X P orders vac out hSeed hSum hNext
  let Z j := physicalT3RegularMoment G A u UV j
  let a j := grassmannScalarPart G.modes (Z j)
  let v j := ∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r
  have hReadout : ∀ j ≤ J,
      P j (physicalT3NativeRegularPrepared G A u UV j) = P j (X j) ∧
      a j = Complex.exp (uv + ∑ k ∈ Finset.range j, v k) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨hSeed, by simpa only [a, Z, physicalT3RegularMoment, Finset.range_zero,
        Finset.sum_empty, add_zero] using hUV⟩
    | succ j ih =>
      have hj' : j < J := hj
      obtain ⟨hRead, hA⟩ := ih hj'.le
      have ha : a j ≠ 0 := hA.symm ▸ Complex.exp_ne_zero _
      obtain ⟨_, hScalar, _, _, hConnected⟩ :=
        physicalT3_nativeRegularMoment_succ_of_chartOrders G h UV huv κ ρ cGram hρ hGram j
          (incoming j) (hBal j hj') ha hRead (hSum j hj').1 (hSum j hj').2
      have hA' : a (j+1) = a j * Complex.exp (v j) := hScalar
      refine ⟨?_, ?_⟩
      · simp only [physicalT3NativeRegularPrepared, Nat.succ_ne_zero, ite_false]
        change P (j+1) (ExteriorAlgebra.map (diracScalarGeneratorMap
          ((1 + KernelChart.z (u (j+1)).1)^(-(1/2 : ℂ))) id id)
          (finiteVolumeConnectedInteraction ((a (j+1))⁻¹ • Z (j+1)) + _)) = _
        rw [hA', hConnected]
        exact hNext j hj'
      · rw [hA', hA, ← Complex.exp_add, Finset.sum_range_succ, add_assoc]
  refine ⟨?_, hReadout⟩
  intro j hj
  have hOrders : ∀ r, physicalT3NativeRegularVacuumOrder G A u UV j r = vac j r :=
    physicalT3_nativeRegularVacuumOrder_eq_chart_of_projection G h UV κ ρ j
      (incoming j) (hReadout j hj.le).1
  exact ⟨hOrders, (hSum j hj).2.congr (fun r => congrArg norm (hOrders r).symm)⟩

/-- The native kinetic subtraction has an onsite quotient chart, so
a balanced outgoing chart gives a receiving representative after the
single field division. A reserve at the outgoing degree weight pays
that division. The correction has no inverse shell-scale cost. -/
theorem physicalT3_nativeRegularReceivingChart_of_output
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (j : ℕ) (κ ρ ρ' : ℝ) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) :
    let D := physicalNativeShellChart A
    let z := KernelChart.z (u (j+1)).1
    let t := (1+z)^(-(1/2 : ℂ))
    let f := ExteriorAlgebra.map (diracScalarGeneratorMap (n := G.modes) t id id)
    let Q := ExteriorAlgebra.map (G.projection D (j+1))
    let B := bilinearForm G.modes (Matrix.diagonal fun i =>
      -z * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i))
    ‖t‖ * ρ' ≤ ρ →
    ∃ V : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T),
      WitnessGridChartBalanced V ∧
      ‖V‖ ≤ ‖U‖ + ρ ^ 2 * ‖z‖ *
        (∑ w : Fin 2, ∑ a : Fin 2,
          ‖linearDispersion A.shell w (if a = 0 then (1, 0) else (0, 1))‖) ∧
      Q (f (Q (G.read D κ ρ (j+1) U) + B)) = Q (G.read D κ ρ' (j+1) V) := by
  intro D z t f Q B ht
  let Γ := torusFirstStepModePeriodLattice T
  let τ := G.flavorTwist D
  let s := infraredScale D.shell (j+1)
  let θ := physicalTorusBoundary G
  let K := lastMode_causalLinearCorrectionChart Γ τ D.shell κ ρ s z
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖τ w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨hBal, hRead, _⟩ := lastMode_causalLinearCorrectionChart_activeReadout Γ D θ hθ
    G.grid κ ρ hρ (j+1) z
  have hB : G.read D κ ρ (j+1) K = B := hRead
  obtain ⟨V, hV, hNorm, hVRead⟩ := physicalT3_nativeChart_read_fieldScale G D (j+1)
    κ ρ ρ' t hρ hρ' ht (U + K) (hU.add hBal)
  have hK := lastMode_causalLinearCorrectionChart_norm_le Γ τ hτ D.shell κ ρ s hρ hs z
  refine ⟨V, hV, hNorm.trans ((norm_add_le _ _).trans (add_le_add le_rfl hK)), ?_⟩
  rw [hVRead, show G.read D κ ρ (j+1) (U + K) =
    G.read D κ ρ (j+1) U + G.read D κ ρ (j+1) K from
      finiteVolumeBBFGridChartPolynomial_add Γ D.shell.p τ G.grid κ ρ s U K, hB]
  change Q (f (Q (G.read D κ ρ (j+1) U) + B)) =
    Q (f (G.read D κ ρ (j+1) U + B))
  simp only [map_add]
  congr 1
  let p := G.projection D (j+1)
  let M := diracScalarGeneratorMap (n := G.modes) t id id
  have hComm : p.comp M = M.comp p := by
    simp only [M, diracScalarGeneratorMap, gaussianGeneratorMap_id, LinearMap.smul_comp,
      LinearMap.comp_smul, LinearMap.comp_id, LinearMap.id_comp]
  have hIdem : p.comp p = p :=
    finiteVolumeActiveModeProjection_comp _ _ (Finset.Subset.refl _)
  change ExteriorAlgebra.map p (ExteriorAlgebra.map M (ExteriorAlgebra.map p _)) =
    ExteriorAlgebra.map p (ExteriorAlgebra.map M _)
  have hCombined : p.comp (M.comp p) = p.comp M := by
    calc
      _ = (p.comp M).comp p := (LinearMap.comp_assoc p M p).symm
      _ = M.comp (p.comp p) := by rw [hComm, LinearMap.comp_assoc]
      _ = _ := by rw [hIdem, ← hComm]
  simp only [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hCombined]

/-- The regular grid chart and the scalar sector have absolutely summable
orders on the same reserved ball, with a common Gram realization and
weighted line bound. This uses the native grid's own character. -/
theorem physicalT3_nativeRegularChartOrders_summable_of_reserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (j : ℕ)
    (κ ρ cGram Λ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hReserve : (5 / 4 : ℝ) * (1 / Real.sqrt 2) +
      4 * ((5 / 4 : ℝ) * (Real.sqrt cGram / ρ)) ≤ 1)
    (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hU : WitnessGridChartBalanced U) (hSmall : Λ * ‖U‖ ≤ 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (L R : JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) → H) :
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let s := infraredScale D.shell j
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := G.flavorTwist D
    let g := PhysicalT2BulkHistory.shells A V j
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, J l m = ⟪L l, R m⟫_ℂ) →
    (∀ l, ‖L l‖ ≤ 1) → (∀ m, ‖R m‖ ≤ 1) →
    (∀ l m, (∑' x, ‖J (l, x) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s x)
      ≤ Λ / s ^ 2) →
    Summable (fun r => ‖finiteVolumeBBFGridOrderChart Γ G.modes τ g
      κ ρ s cGram hρ hs 1 U r‖) ∧
    Summable (fun r => ‖grassmannScalarPart G.modes (finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ G.grid g) LinearMap.id (G.read D κ ρ j U) r)‖) := by
  intro D Γ s hs τ g J hPair hL hR hLine
  let θ := physicalTorusBoundary G
  have hθ (x : ℤ × ℤ) : ‖θ x‖ = 1 := by
    simp [θ, physicalTorusBoundary, torusFirstStepOrientationCharacter_norm]
  have hτ : ∀ w x, ‖τ w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hTrans x (l m : JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
      J (l.1, l.2+x) (m.1, m.2+x) = J l m := by
    simp only [J, finiteVolumeJetBBFUnitPairing, add_sub_add_right_eq_sub]
  have hDegree : 4 * (Real.sqrt cGram / ρ) ≤ 1 := by
    have hq : 0 ≤ Real.sqrt cGram / ρ := div_nonneg (Real.sqrt_nonneg _) hρ.le
    have hp : 0 ≤ (5 / 4 : ℝ) * (1 / Real.sqrt 2) := by positivity
    linarith only [hReserve, hq, hp]
  refine ⟨?_, ?_⟩
  · exact finiteVolumeBBFGridOrderChart_summable_of_reservedShell Γ G.modes τ hτ g
      κ ρ s cGram Λ hκ hρ hs hGram hΛ 1 one_ne_zero
      (by simpa only [norm_one, mul_one] using hReserve) U hSmall hTrans L R hPair hL hR hLine
  · let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    exact coefficientRgReferenceGridVacuum_summable_of_reservedShell Γ D.shell.p θ hθ
      g G.grid site κ ρ s cGram Λ hκ hρ hs hGram hΛ hDegree LinearMap.id U hU hSmall
      hτ L R hPair hL hR hLine

end

end TiltedIsing.Impl.RG.Packet3
