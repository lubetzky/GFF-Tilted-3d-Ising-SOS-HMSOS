-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeTerminal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceAction
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.RG.BulkFirstStepMatchingExponential

/-! # Connected readout of the finite-source polynomial on the native stop -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeSourceConnectedRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

/-- The actual stopped polynomial is even, including the last bare
kinetic term. The stopping maps are independent of the sources. -/
theorem physicalT3_nativeStoppedPolynomial_even_of_uvEven
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes)
    (hUV : GrassmannEven UV) :
    GrassmannEven (physicalT3NativeStoppedPolynomial G A u J selected UV) := by
  unfold physicalT3NativeStoppedPolynomial physicalT3TerminalPolynomial
  exact map_even _ ((shellMoment_even _ _ _ (map_even _
    ((physicalT3_regularMoment_even_of_uvEven G A u UV hUV J).mul
      (quadraticExp_even _)))).mul (quadraticExp_even _))

private theorem normalized_even_stopped_eq_exp (W : Algebra 2)
    (hW : GrassmannEven W) (haug : grassmannScalarPart 2 W ≠ 0) :
    let Q := (grassmannScalarPart 2 W)⁻¹ • W
    GrassmannEven (finiteVolumeConnectedInteraction Q) ∧
      Q = NormedSpace.exp (finiteVolumeConnectedInteraction Q) := by
  intro Q
  have he : GrassmannEven Q := hW.smul _
  have ha : grassmannScalarPart 2 Q = 1 := by
    dsimp only [Q]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ haug]
  obtain ⟨hn, hExp⟩ := finiteVolume_exp_connectedInteraction Q he ha
  refine ⟨?_, ?_⟩
  · unfold finiteVolumeConnectedInteraction
    exact grassmannEven_sum _ _ fun i _ =>
      ((Algebra.even 2).pow_mem ((Algebra.even 2).sub_mem he (Algebra.even 2).one_mem) i).smul _
  · exact hExp.symm.trans (firstBulkNormedExp_eq_nilpotentExp _ hn).symm

/-- The actual native stopped polynomials admit a common zero-source
augmentation normalization. The scalar exponent represents the
augmentation ratio, and the mixed action is the difference of the two
connected readouts. Only the augmentations need to be nonzero. -/
theorem physicalT3_nativeStoppedPolynomial_sourceFactorization
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes)
    (UV₀ UV₁ : Algebra G.modes) (h₀ : GrassmannEven UV₀) (h₁ : GrassmannEven UV₁)
    (σ : ℂ) :
    let W₀ := physicalT3NativeStoppedPolynomial G A u J selected UV₀
    let W₁ := physicalT3NativeStoppedPolynomial G A u J selected UV₁
    let a₀ := grassmannScalarPart 2 W₀
    let a₁ := grassmannScalarPart 2 W₁
    let H := finiteVolumeConnectedInteraction (a₀⁻¹ • W₀)
    let R := finiteVolumeConnectedInteraction (a₁⁻¹ • W₁) - H
    a₀ ≠ 0 → a₁ = a₀ * Complex.exp σ →
    GrassmannEven H ∧
      a₀⁻¹ • W₀ = NormedSpace.exp H ∧
      a₀⁻¹ • W₁ = Complex.exp σ • NormedSpace.exp (H + R) := by
  intro W₀ W₁ a₀ a₁ H R ha₀ ha₁
  have ha₁' : a₁ ≠ 0 := ha₁ ▸ mul_ne_zero ha₀ (Complex.exp_ne_zero _)
  obtain ⟨hH, hExp₀⟩ := normalized_even_stopped_eq_exp W₀
    (physicalT3_nativeStoppedPolynomial_even_of_uvEven G A u J selected UV₀ h₀) ha₀
  obtain ⟨_, hExp₁⟩ := normalized_even_stopped_eq_exp W₁
    (physicalT3_nativeStoppedPolynomial_even_of_uvEven G A u J selected UV₁ h₁) ha₁'
  refine ⟨hH, hExp₀, ?_⟩
  rw [show H + R = finiteVolumeConnectedInteraction (a₁⁻¹ • W₁) from
    add_sub_cancel _ _, ← hExp₁, smul_smul]
  congr 1
  change a₀⁻¹ = Complex.exp σ * a₁⁻¹
  rw [ha₁, mul_inv, mul_left_comm (Complex.exp σ),
    mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

end

end TiltedIsing.Impl.RG.Packet3
