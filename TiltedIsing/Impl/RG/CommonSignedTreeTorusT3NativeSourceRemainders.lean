-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceConnected
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScalar
import TiltedIsing.Impl.Transfer.HmsosCanonicalStoppedBerezin

/-! # Scalar and mixed remainders at the native terminal readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeSourceRemaindersRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance nativeSourceRemaindersSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance nativeSourceRemaindersScalarNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- Scalar and mixed connected estimates give the normalized native
Berezin defect of Proposition 5.37 [`prop:last-mode-source-formula`]. The common normalization is the
zero-source augmentation, so the bound applies at singular characters. -/
theorem physicalT3_nativeStoppedBerezin_sub_le_of_connectedRemainders
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    (UV₀ UV₁ : Algebra G.modes) (h₀ : GrassmannEven UV₀) (h₁ : GrassmannEven UV₁)
    (response σ : ℂ) {B U V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E) :
    let W₀ := physicalT3NativeStoppedPolynomial G A u J selected UV₀
    let W₁ := physicalT3NativeStoppedPolynomial G A u J selected UV₁
    let a₀ := grassmannScalarPart 2 W₀
    let a₁ := grassmannScalarPart 2 W₁
    let H := finiteVolumeConnectedInteraction (a₀⁻¹ • W₀)
    let R := finiteVolumeConnectedInteraction (a₁⁻¹ • W₁) - H
    let x := (T.scale : ℝ) ^ (-(1 / 2) : ℝ)
    a₀ ≠ 0 → a₁ = a₀ * Complex.exp σ →
    ‖H‖ ≤ B → ‖response‖ ≤ U → ‖σ - response‖ ≤ V * x → ‖R‖ ≤ E * x →
    ‖berezin 2 (a₀⁻¹ • W₁ - Complex.exp response • (a₀⁻¹ • W₀))‖ ≤
      (Real.exp (U + B + V + E) * ‖(berezin 2).toContinuousLinearMap‖ * (V + E)) * x := by
  intro W₀ W₁ a₀ a₁ H R x ha₀ ha₁ hB hU hscalar hmixed
  obtain ⟨hH, hzero, hsource⟩ :=
    physicalT3_nativeStoppedPolynomial_sourceFactorization G A u J selected UV₀ UV₁
      h₀ h₁ σ ha₀ ha₁
  have hN : 1 ≤ (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hx : 0 ≤ x := Real.rpow_nonneg (zero_le_one.trans hN) _
  have hx₁ : x ≤ 1 := by
    dsimp only [x]
    rw [← Real.rpow_zero (T.scale : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  change a₀⁻¹ • W₀ = NormedSpace.exp H at hzero
  change a₀⁻¹ • W₁ = Complex.exp σ • NormedSpace.exp (H + R) at hsource
  rw [hsource, hzero, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hσ : response + (σ - response) = σ := add_sub_cancel _ _
  simpa only [hσ, one_mul, norm_one] using
    (hmsosStoppedBerezin_sub_le_of_remainders 1 response (σ - response) H R hH
      hx hx₁ hB hU hV hscalar hE hmixed)

end

end TiltedIsing.Impl.RG.Packet3
