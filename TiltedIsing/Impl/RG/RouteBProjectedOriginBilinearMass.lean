-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedUnitDiscInduction
public import TiltedIsing.Impl.RG.RouteBProjectedFirstFullRows
public import TiltedIsing.Impl.RG.RouteBReferenceSingletonDiscPropagation
import TiltedIsing.Impl.RG.DensityInitialContractions

/-! # Origin bilinear mass of a prepared singleton -/

public section

open scoped ENNReal
namespace TiltedIsing.Impl.RG.Packet3

/-- The shell-zero ordered singleton has finite source-anchored bilinear mass.
The self and branching conditions are imposed at normalization one. -/
theorem orderedSingleton_originBilinearMass_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    {κ ρ σ c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ σ c₁ cΓ)
    (hρ : 0 < ρ)
    (hSelf : Real.sqrt (‖(1 : ℂ)⁻¹‖ / 2) + Real.sqrt cΓ / ρ ≤ 4 / 5)
    (hBranch : Real.sqrt (‖(1 : ℂ)⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (B : JetKernel D.p) (hOrd : X.sourcePrepared j [] = B.value)
    (hB : B.FiniteAt κ ρ σ) (hSmall : c₁ / cΓ * (B.normAt κ ρ σ).toReal ≤ 1 / 2)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ σ 0 z * ‖X.sourcePrepared j [(0,e)] z.1 z.2.1 z.2.2‖) :
    sourceBilinearMass κ σ (bilinear (0,e)
      (orderedField (X.paired j) (X.sourcePrepared j) [(0,e)])) < ⊤ := by
  have hNorm (U : Raw) : sourceRGRawNormalize 1 U = U := by
    funext n a x
    simp only [sourceRGRawNormalize, inv_one, one_pow, one_mul]
  rw [orderedField_singleton_eq_carry_add_marked, hOrd]
  simpa only [ite_false, hNorm] using sourceBilinearMass_of_incomingContraction G hρ 1
    hSelf hBranch B hB hSmall (X.sourcePrepared j [(0,e)]) hDisc (0,e) rfl False

end TiltedIsing.Impl.RG.Packet3
