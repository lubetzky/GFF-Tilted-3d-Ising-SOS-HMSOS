-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAction
public import TiltedIsing.Impl.RG.TorusFirstStepSingularTwistNode
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential
import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import Mathlib.Tactic

/-! # Signed ordinary vacuum orders of the actual native moments -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeVacuumRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance nativeVacuumSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private def nativeVacuumInput {n : ℕ} (Y : Algebra n) (K : Matrix (Fin n) (Fin n) ℂ) :
    Algebra n :=
  finiteVolumeConnectedInteraction ((grassmannScalarPart n Y)⁻¹ • Y) + bilinearForm n K

private def nativeVacuumCovariance {n : ℕ} (t : ℂ) (C : Matrix (Fin n) (Fin n) ℂ) :
    Algebra n →ₗ[ℂ] ℂ :=
  gaussianCovarianceFunctional (t ^ 2 • C)

private def nativeVacuumOrder {n : ℕ} (Y : Algebra n)
    (t : ℂ) (C K : Matrix (Fin n) (Fin n) ℂ) (r : ℕ) : ℂ :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (nativeVacuumCovariance t C) (nativeVacuumInput Y K)) r

private theorem nativeVacuum_step_of_summableOrders {n d : ℕ} (Y : Algebra n)
    (t : ℂ) (C K : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hEven : GrassmannEven Y) (hY : grassmannScalarPart n Y ≠ 0)
    (hs : Summable (fun r => ‖nativeVacuumOrder Y t C K r‖)) :
    grassmannScalarPart d (finiteVolumeShellMoment C LinearMap.id P
      (ExteriorAlgebra.map (diracScalarGeneratorMap t id id) (Y * bilinearExp n K))) =
      grassmannScalarPart n Y * Complex.exp (∑' r, nativeVacuumOrder Y t C K r) := by
  let m := grassmannScalarPart n Y
  let W := finiteVolumeConnectedInteraction (m⁻¹ • Y)
  let B := bilinearForm n K
  let f := nativeVacuumCovariance t C
  have hUnit : grassmannScalarPart n (m⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hY]
  obtain ⟨hW, hExp⟩ := finiteVolume_exp_connectedInteraction _ (hEven.smul _) hUnit
  have hB : IsNilpotent B := ⟨_, bilinearForm_pow_eq_zero K⟩
  have hWB : Commute W B := ((bilinearForm_even K).commute W).symm
  have hYExp : Y = m • IsNilpotent.exp W := by
    rw [hExp, smul_smul, mul_inv_cancel₀ hY, one_smul]
  have hf : f 1 = 1 := by
    change gaussianCovarianceFunctional (t ^ 2 • C) 1 = 1
    rw [gaussianCovarianceFunctional, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
      gaussianExpectationLinearMap_apply, gaussianExpectation_one]
  have hlog := firstSourceFunctional_exp_log_of_summable f.toContinuousLinearMap hf (W + B) hs
  change NormedSpace.exp (∑' r, nativeVacuumOrder Y t C K r) = f (NormedSpace.exp (W + B)) at hlog
  have hSplit : NormedSpace.exp (W + B) = IsNilpotent.exp W * bilinearExp n K :=
    (firstBulkNormedExp_eq_nilpotentExp _ (hWB.isNilpotent_add hW hB)).trans
      ((IsNilpotent.exp_add_of_commute hWB hW hB).trans
        (congrArg (IsNilpotent.exp W * ·) (Dimers.bipartiteBilinearExp_eq_nilpotent_exp K).symm))
  have hLog : Complex.exp (∑' r, nativeVacuumOrder Y t C K r) =
      f (IsNilpotent.exp W * bilinearExp n K) :=
    (congrFun Complex.exp_eq_exp_ℂ _).trans (hlog.trans (congrArg f hSplit))
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  have hchange := LinearMap.congr_fun
    (gaussianCovarianceFunctional_scalar_change (t ^ 2 • C) C t rfl) (Y * bilinearExp n K)
  change gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (diracScalarGeneratorMap t id id) (Y * bilinearExp n K)) =
        f (Y * bilinearExp n K) at hchange
  rw [hchange]
  conv_lhs => rw [hYExp]
  rw [smul_mul_assoc, map_smul, ← hLog, smul_eq_mul]

private def nativeRegularFieldScale {A : AdaptedInfraredCutoffData}
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) : ℕ → ℂ
  | 0 => 1
  | j + 1 => (1 + KernelChart.z (u (j + 1)).1) ^ (-(1 / 2 : ℂ))

private def nativeRegularKinetic {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {A : AdaptedInfraredCutoffData}
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) :
    ℕ → Matrix (Fin G.modes) (Fin G.modes) ℂ
  | 0 => 0
  | j + 1 => Matrix.diagonal fun i =>
    -KernelChart.z (u (j + 1)).1 * linearDispersion A.shell (G.grid i).1
      (physicalT3NativeMomentum G A i)

private def nativeRegularCovariance {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) :
    ℕ → Matrix (Fin G.modes) (Fin G.modes) ℂ
  | 0 => physicalTorusGridMatrix G A 0 (fun _ => (((u 0).1 0).1, 0))
  | j + 1 => physicalTorusGridMatrix G A (j + 1) (u (j + 1)).1

private theorem nativeRegularMoment_step {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (j : ℕ) :
    physicalT3RegularMoment G A u UV (j + 1) =
      finiteVolumeShellMoment (nativeRegularCovariance G A u j) LinearMap.id
        (G.projection (physicalNativeShellChart A) (j + 1))
        (ExteriorAlgebra.map (diracScalarGeneratorMap (nativeRegularFieldScale u j) id id)
          (physicalT3RegularMoment G A u UV j * bilinearExp G.modes (nativeRegularKinetic G u j))) := by
  cases j with
  | zero =>
    change finiteVolumeShellMoment (nativeRegularCovariance G A u 0) LinearMap.id
      (G.projection (physicalNativeShellChart A) 1) UV = _
    rw [nativeRegularKinetic, nativeRegularFieldScale]
    have hg : diracScalarGeneratorMap (n := G.modes) 1 id id = LinearMap.id := by
      rw [diracScalarGeneratorMap, one_smul]
      exact gaussianGeneratorMap_id _
    have hk : bilinearExp G.modes 0 = 1 := by
      rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, show bilinearForm G.modes 0 = 0 by simp [bilinearForm],
        IsNilpotent.exp_zero]
    rw [hg, hk, mul_one, ExteriorAlgebra.map_id, AlgHom.id_apply]
    rfl
  | succ j => rfl

/-- Source-order-zero connected coefficients of the unnormalized native
regular vacuum. The incoming vacuum is factored before taking the
connected interaction, and the original field map is represented by
its square on the integrated covariance. -/
def physicalT3NativeRegularVacuumOrder
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (j r : ℕ) : ℂ :=
  nativeVacuumOrder (physicalT3RegularMoment G A u UV j) (nativeRegularFieldScale u j)
    (nativeRegularCovariance G A u j) (nativeRegularKinetic G u j) r

/-- Absolute summability of the ordinary orders at the actual native
regular shells gives the exact signed regular vacuum at every depth
of the prescribed prefix, including its nonvanishing. -/
theorem physicalT3_nativeRegularVacuum_of_summableOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (huvEven : GrassmannEven UV) (J : ℕ) (uv : ℂ)
    (hUV : grassmannScalarPart G.modes UV = Complex.exp uv)
    (hSum : ∀ j < J, Summable (fun r =>
      ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖)) :
    ∀ j ≤ J, grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) =
      Complex.exp (uv + ∑ k ∈ Finset.range j,
        ∑' r, physicalT3NativeRegularVacuumOrder G A u UV k r) ∧
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) ≠ 0 := by
  have hStep j (hj : j < J)
      (h : grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) ≠ 0) :
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV (j + 1)) =
        grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) *
          Complex.exp (∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r) := by
    rw [nativeRegularMoment_step]
    have hs := hSum j hj
    change Summable (fun r =>
      ‖nativeVacuumOrder (physicalT3RegularMoment G A u UV j) (nativeRegularFieldScale u j)
        (nativeRegularCovariance G A u j) (nativeRegularKinetic G u j) r‖) at hs
    exact nativeVacuum_step_of_summableOrders _ _ _ _ _
      (physicalT3_regularMoment_even_of_uvEven G A u UV huvEven j) h hs
  intro j hj
  induction j with
  | zero =>
    simp only [physicalT3RegularMoment, Finset.range_zero, Finset.sum_empty, add_zero]
    exact ⟨hUV, hUV.symm ▸ Complex.exp_ne_zero uv⟩
  | succ j ih =>
    obtain ⟨he, hn⟩ := ih (Nat.le_of_succ_le hj)
    have h := hStep j (Nat.lt_of_succ_le hj) hn
    refine ⟨?_, h.symm ▸ mul_ne_zero hn (Complex.exp_ne_zero _)⟩
    rw [h, he, ← Complex.exp_add, Finset.sum_range_succ, add_assoc]

/-- Source-order-zero connected coefficients of the same terminal
integration that produces the four-field native interaction. The
selected fields have zero integrated covariance. -/
def physicalT3NativeTerminalVacuumOrder
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes) (r : ℕ) : ℂ :=
  let z := KernelChart.z (u J).1
  let t := (1+z)^(-(1/2 : ℂ))
  let C := physicalT3TerminalCovariance G A J (u J).1 selected
  let K := Matrix.diagonal fun i =>
    -z * linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
  nativeVacuumOrder (physicalT3RegularMoment G A u UV J) t C K r

/-- The terminal vacuum increment is the signed sum of its ordinary
orders. The final field conversion and the bare selected quadratic
preserve augmentation. -/
theorem physicalT3_nativeTerminalVacuum_of_summableOrders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
    (hEven : GrassmannEven UV)
    (hReg : grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J) ≠ 0)
    (hSum : Summable (fun r => ‖physicalT3NativeTerminalVacuumOrder G A u J selected UV r‖)) :
    grassmannScalarPart 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) =
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J) *
        Complex.exp (∑' r, physicalT3NativeTerminalVacuumOrder G A u J selected UV r) := by
  let Q := physicalT3NativeStoppedInteraction G A u J selected UV
  let bare w := (T.scale : ℂ) *
    (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + KernelChart.z (u J).1))
  let K := bilinearForm 2 (Matrix.diagonal bare)
  have hK : IsNilpotent K := ⟨_, bilinearForm_pow_eq_zero _⟩
  have hPoly : physicalT3NativeStoppedPolynomial G A u J selected UV = Q * IsNilpotent.exp K :=
    physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare G A u J selected UV
  have hScalar : grassmannScalarPart 2 (Q * IsNilpotent.exp K) = grassmannScalarPart 2 Q := by
    rw [grassmannScalarPart_eq_augmentation]
    let aug : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    change aug (Q * IsNilpotent.exp K) = aug Q
    rw [map_mul, IsNilpotent.map_exp hK, isNilpotent_iff_eq_zero.mp (hK.map aug),
      IsNilpotent.exp_zero, mul_one]
  rw [hPoly, hScalar]
  unfold Q physicalT3NativeStoppedInteraction
  rw [grassmannScalarPart_exteriorMap]
  exact nativeVacuum_step_of_summableOrders _ _ _ _ _
    (physicalT3_regularMoment_even_of_uvEven G A u UV hEven J) hReg hSum

/-- The signed regular and terminal orders supply the scalar
factorization once the raw signed Berezin identity is available. The
inverse Fourier Jacobian remains the complex phase throughout. -/
theorem physicalT3_nativeSignedVacuumFactor_of_summableOrders_and_rawBerezin
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (UV : Algebra G.modes) (J : ℕ) (selected : Fin 2 → Fin G.modes)
    (uv kinetic Δ Dt Z₀ : ℂ) (hEven : GrassmannEven UV)
    (hUV : grassmannScalarPart G.modes UV = Complex.exp uv)
    (hReg : ∀ j < J, Summable (fun r => ‖physicalT3NativeRegularVacuumOrder G A u UV j r‖))
    (hTerm : Summable (fun r => ‖physicalT3NativeTerminalVacuumOrder G A u J selected UV r‖)) :
    let W := physicalT3NativeStoppedPolynomial G A u J selected UV
    let aug := grassmannScalarPart 2 W
    let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
    let phase := (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹
    let torus j := ∑' r, physicalT3NativeRegularVacuumOrder G A u UV j r
    let terminal := ∑' r, physicalT3NativeTerminalVacuumOrder G A u J selected UV r
    let rem := uv + (∑ j ∈ Finset.range J, torus j) + kinetic + terminal - (rgTorusVolume T : ℂ) * Δ
    Z₀ = phase * (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * Dt * Complex.exp kinetic * berezin 2 W →
    aug ≠ 0 ∧ Z₀ = phase * Complex.exp ((rgTorusVolume T : ℂ) * Δ) *
      (Z ^ 2)⁻¹ * (Z / (T.scale : ℂ)) ^ 2 * Dt * Complex.exp rem * berezin 2 (aug⁻¹ • W) := by
  intro W aug Z phase torus terminal rem hRaw
  have h := physicalT3_nativeRegularVacuum_of_summableOrders G A u UV hEven J uv hUV hReg
  have hStep (j : ℕ) (hj : j < J) :
      grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV (j+1)) =
        grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV j) * Complex.exp (torus j) := by
    rw [(h (j+1) hj).1, (h j hj.le).1, ← Complex.exp_add, Finset.sum_range_succ, add_assoc]
  have ht : aug = grassmannScalarPart G.modes (physicalT3RegularMoment G A u UV J) *
        Complex.exp terminal :=
    physicalT3_nativeTerminalVacuum_of_summableOrders G A u J selected UV hEven (h J le_rfl).2 hTerm
  exact physicalT3_nativeSignedVacuumFactor_of_incrementIdentities G A u UV J selected
    uv kinetic terminal Δ Dt Z₀ torus hUV hStep ht hRaw

end

end TiltedIsing.Impl.RG.Packet3
