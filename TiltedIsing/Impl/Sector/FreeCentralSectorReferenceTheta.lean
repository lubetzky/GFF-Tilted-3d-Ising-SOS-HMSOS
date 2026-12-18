-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaPath
public import TiltedIsing.Impl.Sector.FreeCentralSectorReferenceShape

/-! # Uniform theta comparison for nearby reference Hessians -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix Set

noncomputable section

private theorem thetaArgument_mem_half (z : Circle) :
    freeSectorThetaArgument z ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
  unfold freeSectorThetaArgument
  refine ⟨(le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr ?_,
    (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr ?_⟩
  · linarith only [Complex.neg_pi_lt_arg (-(z : ℂ))]
  · linarith only [Complex.arg_le_pi (-(z : ℂ))]

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The single-node factor is
uniformly bounded and uniformly close for nearby Hessians from the
compact liquid set. The relative character is the same in both factors.
The compact family and shape bound precede the common upper bound
and the Hessian tolerance for each prescribed error. -/
theorem freeSector_referenceTheta_uniform (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (H : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧
      (∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ θ : Circle × Circle,
        freeSectorThetaCorrection θ (freeSectorConformalShape T ρ) ≤ M) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ T : RGTorusShape, rgTorusShapeNorm T ≤ H → ∀ ρ ∈ K, ∀ σ ∈ K,
          (∀ i j, |freeSectorNodeHessian ρ i j - freeSectorNodeHessian σ i j| ≤ δ) →
          ∀ θ : Circle × Circle,
            |freeSectorThetaCorrection θ (freeSectorConformalShape T ρ) -
              freeSectorThetaCorrection θ (freeSectorConformalShape T σ)| ≤ ε := by
  obtain ⟨L, hL, hLpos, hLmem⟩ := freeSectorConformalShape_mem_compact K hK H
  let I := Icc (-(1 / 2 : ℝ)) (1 / 2)
  let S := (I ×ˢ I) ×ˢ L
  let f (x : (ℝ × ℝ) × ℂ) := freeSectorThetaRealPhase x.1.1 x.1.2 x.2
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).prod hL
  have hf : ContinuousOn f S := fun p hp =>
    (freeSectorThetaRealPhase_continuousAt p (hLpos _ hp.2)).continuousWithinAt
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf
  let a (θ : Circle × Circle) := (freeSectorThetaArgument θ.1, freeSectorThetaArgument θ.2)
  have ha (θ : Circle × Circle) : a θ ∈ I ×ˢ I :=
    ⟨thetaArgument_mem_half _, thetaArgument_mem_half _⟩
  refine ⟨max 1 M, le_max_left .., ?_, ?_⟩
  · intro T hT ρ hρ θ
    have hm := hM (a θ, freeSectorConformalShape T ρ) ⟨ha θ, hLmem T hT ρ hρ⟩
    exact (le_abs_self _).trans (hm.trans (le_max_right ..))
  · intro ε hε
    obtain ⟨ω, hω, hcont⟩ := Metric.uniformContinuousOn_iff_le.mp
      (hS.uniformContinuousOn_of_continuous hf) ε hε
    obtain ⟨δ, hδ, hd⟩ := freeSector_conformalShape_uniform_hessian K hK H ω hω
    refine ⟨δ, hδ, ?_⟩
    intro T hT ρ hρ σ hσ hM θ
    have h := hcont (a θ, freeSectorConformalShape T ρ) ⟨ha θ, hLmem T hT ρ hρ⟩
      (a θ, freeSectorConformalShape T σ) ⟨ha θ, hLmem T hT σ hσ⟩
      (by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        exact hd T hT ρ hρ σ hσ hM)
    rw [Real.dist_eq] at h
    exact h

end

end TiltedIsing.Impl.RG

end
