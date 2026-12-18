-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartCenteredRestart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlot

/-! # Physical sampled log orders in the restart convention -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The sampled order and the prepared-step log order use the same
covariance and active projection, with the kinetic term already in the
prepared input. -/
theorem physicalT3HybridSampledShells_logOrder_eq_prepared
    (k r : ℕ) (P : Algebra G.modes) :
    (physicalT3HybridSampledShells G A u).logOrder k P r =
      finiteVolumeBBFGridLogCoefficient (physicalT3HybridCovariance G A u k)
        (G.projection (physicalNativeShellChart A) (k + 1)) P r := by
  have hProj : finiteVolumeActiveModeProjection
      ((physicalT3HybridSampledShells G A u).active (k + 1)) =
      G.projection (physicalNativeShellChart A) (k + 1) := rfl
  have hScale : (physicalT3HybridSampledShells G A u).fieldScale k = 1 := rfl
  have hKin : (physicalT3HybridSampledShells G A u).kinetic k = 0 := rfl
  have hInput : P + bilinearForm G.modes ((physicalT3HybridSampledShells G A u).kinetic k) = P := by
    rw [hKin]
    simp [bilinearForm]
  rw [HmsosCanonicalSampledShells.logOrder, hInput, HmsosCanonicalSampledShells.expectation,
    finiteVolumeBBFGridLogCoefficient, hScale, (physicalT3HybridCovariance_diag G A u k).1,
    one_smul, hProj]
  rfl

open scoped FirstSourceGaussianBanach

local instance preparedOrderBridgeRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local instance preparedOrderBridgeSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- The positive sampled orders and their scalar coefficients can be
inserted directly into the prepared restart. Order zero vanishes. -/
theorem physicalT3PreparedStep_centered_connected_eq_of_sampledSums
    (k : ℕ) (P₀ P₁ W Δ : Algebra G.modes) (z₀ zΔ : ℂ)
    (hP₀ : IsNilpotent P₀) (hP₁ : IsNilpotent P₁)
    (hW : IsNilpotent W) (hWΔ : IsNilpotent (W + Δ)) :
    let H := physicalT3HybridSampledShells G A u
    let L₀ := H.logOrder k P₀
    let dif r := H.logOrder k P₁ r - L₀ r
    let vac r := grassmannScalarPart G.modes (dif (r + 1))
    let ret r := dif (r + 1) - vac r • 1
    Summable (fun r => ‖L₀ r‖) → HasSum L₀ (z₀ • 1 + W) →
    Summable (fun r => ‖vac r‖) → HasSum vac zΔ →
    Summable (fun r => ‖ret r‖) → HasSum ret Δ →
    let M₀ := physicalT3PreparedStep G A u k P₀
    let M₁ := physicalT3PreparedStep G A u k P₁
    let normalized (M : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes M)⁻¹ • M)
    grassmannScalarPart G.modes M₀ ≠ 0 ∧ grassmannScalarPart G.modes M₁ ≠ 0 ∧
      normalized M₁ - normalized M₀ = Δ := by
  intro H L₀ dif vac ret h₀ h₀sum hVac hVacSum hRet hRetSum M₀ M₁ normalized
  let C := physicalT3HybridCovariance G A u k
  let ψ := G.projection (physicalNativeShellChart A) (k + 1)
  let L (P : Algebra G.modes) := finiteVolumeBBFGridLogCoefficient C ψ P
  have hL (P : Algebra G.modes) : H.logOrder k P = L P :=
    funext (fun r => physicalT3HybridSampledShells_logOrder_eq_prepared G A u k r P)
  let v r := grassmannScalarPart G.modes (L P₁ r - L P₀ r) • (1 : Algebra G.modes)
  let t r := L P₁ r - L P₀ r - v r
  have hV r : v (r + 1) = vac r • 1 := by simp only [v, vac, dif, L₀, hL]
  have hT r : t (r + 1) = ret r := by simp only [t, hV, ret, dif, L₀, hL]
  have hZ (P : Algebra G.modes) : L P 0 = 0 := by
    simp [L, finiteVolumeBBFGridLogCoefficient, firstSourceOrdinaryLogCoefficient]
  have hvZ : v 0 = 0 := by simp [v, hZ]
  have htZ : t 0 = 0 := by simp [t, hZ, hvZ]
  have hvNorm : Summable (fun r => ‖v r‖) := by
    apply (summable_nat_add_iff 1).mp
    refine (hVac.mul_right ‖(1 : Algebra G.modes)‖).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun r => ?_
    rw [hV]
    exact (FirstSourceGaussianBanach.externalAlgebra G.modes).norm_smul_le (vac r) 1
  have hvSum : HasSum v (zΔ • 1) := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [hV, Finset.sum_range_one, hvZ, sub_zero] using
      hVacSum.smul_const (1 : Algebra G.modes)
  have htNorm : Summable (fun r => ‖t r‖) :=
    (summable_nat_add_iff 1).mp (by simpa only [hT] using hRet)
  have htSum : HasSum t Δ := by
    apply (hasSum_nat_add_iff' 1).mp
    simpa only [hT, Finset.sum_range_one, htZ, sub_zero] using hRetSum
  have hBase : L₀ = L P₀ := hL P₀
  rw [hBase] at h₀ h₀sum
  exact (physicalT3PreparedStep_centered_connected_eq_of_splitSum
    G A u k P₀ P₁ W Δ z₀ zΔ hP₀ hP₁ hW hWΔ h₀ h₀sum hvNorm hvSum htNorm htSum).2.2

end TiltedIsing.Impl.RG.Packet3
