-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.CoefficientRgProjection
import TiltedIsing.Impl.V2.DiagonalLocalLimitEnergy
import TiltedIsing.Impl.V2.LocalFieldLimit
import TiltedIsing.Impl.V2.LocalFieldRealization
import TiltedIsing.Impl.V2.LocalFieldTight
import TiltedIsing.Impl.V2.PinnedModeFidi

/-! # The diagonal local Sobolev limit -/

public section

open MeasureTheory ProbabilityTheory

namespace TiltedIsing.V2

/-- The finite-test GFF limit of the diagonal fields extends to convergence in law
in each local Sobolev carrier. -/
theorem diagonalLocalLimitStatement : DiagonalLocalLimitStatement := by
  intro μ σ L hroot hstat hvar hgff ψ hψ hψc hψ1 _ χ hχ s hs
  obtain ⟨X, hX, hXm⟩ := exists_localFieldRealization μ hs hψ hψc hχ
  have hE := diagonalLocalLimitEnergy_of_realization μ σ L hroot hstat hvar hψ hψc hψ1 hχ hs X hX hXm
  have hT := isTightMeasureSet_localField (half_pos hs) _ hE
  let G (m : ℕ) (ji : Fin m → ℕ × ((ℤ × ℤ) × Bool)) : Measure (EuclideanSpace ℝ (Fin m)) :=
    multivariateGaussian 0 (Matrix.of fun a b ↦ gffCovariance σ L
      (pinnedMode s ψ χ (ji a).1 (ji a).2) (pinnedMode s ψ χ (ji b).1 (ji b).2))
  obtain ⟨γ, hγ, hG⟩ :=
    exists_tendstoInDistribution_of_tight_of_fidi (μ : Measure (ℤ × ℤ → ℤ)) X hXm hT G
      (fun m ji ↦ ⟨by dsimp [G]; infer_instance,
        pinnedFidi_tendstoInDistribution μ hgff hψ hψc hψ1 hχ X hX m ji⟩)
  exact ⟨X, γ, hX, hγ, hG⟩

end TiltedIsing.V2

end
