-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalCutoff
public import TiltedIsing.Impl.Transfer.HmsosPhysicalHeightTransferFidiTheorem
public import TiltedIsing.Frozen.Defs.HasGFFScalingLimit
import TiltedIsing.Impl.Transfer.CoordinateMatrix

/-! # From the contour-weighted interface to the Ising theorem form -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge

/-- The height conclusion of the Ising application of the perturbed interface
theorem, the proof of Theorem 6.4 [`thm:ising-gff-complete`]. The finite laws in this clause are the
infinite-height single-surface laws before comparison with the full cylinder. -/
def IsingSingleSurfaceHeightLimitStatement : Prop :=
  ∀ (θ₁ θ₂ : ℝ), 0 < θ₁ → 0 < θ₂ →
    ∀ (Θ : ℕ+ → ℕ+ × ℕ+), IsAdmissibleWinding θ₁ θ₂ Θ →
      ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
        ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
          ConvergesLocally (fun n ↦ isingSingleSurfaceHeightLaw β n (Θ n).1 (Θ n).2) μ ∧
          (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ))
            (μ : Measure (ℤ × ℤ → ℤ))) ∧
          ∃ s : ℝ, 0 < s ∧
            ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
              HasGFFScalingLimit μ s L

/-- For the height marginal of the proof of Theorem 6.4 [`thm:ising-gff-complete`], apply the smooth-test
transfer (`hmsosPhysicalHeightTransferFidi`, not a premise) to the interface
decoder coupling. The reference orientation
density gives the positive amplitude of the physical field. -/
theorem isingPhysicalHeightGff_of_interfaceCoupling
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (hD2 : HmsosDiagonalHeightSecondMoment L)
    (μφ : ProbabilityMeasure (ℤ × ℤ → ℤ))
    (hμφ : (μφ : Measure (ℤ × ℤ → ℤ)) =
      (hmsosTransferPalmMeasure L).map physicalPalmReferenceHeight)
    (hSlopes : ∀ i : Fin 2,
      Integrable (fun φ : ℤ × ℤ → ℤ =>
        ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)) (μφ : Measure (ℤ × ℤ → ℤ)) ∧
      (∫ φ : ℤ × ℤ → ℤ, ((φ (physicalSlopeBaseStep i) - φ 0 : ℤ) : ℝ)
        ∂(μφ : Measure (ℤ × ℤ → ℤ))) =
          -lozengeOrientationDensity L i.castSucc / lozengeOrientationDensity L 2)
    (Q : ProbabilityMeasure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ)))
    (hQfst : (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map Prod.fst = (μφ : Measure (ℤ × ℤ → ℤ)))
    (hDisplacement : HmsosStationaryErgodicDisplacement
      ((Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))).map hmsosTransferDisplacement))
    (hDisplacement2 : Integrable
      (fun p => ((hmsosTransferDisplacement p 0 : ℤ) : ℝ) ^ 2) (Q : Measure ((ℤ × ℤ → ℤ) × (ℤ × ℤ → ℤ))))
    (aU : ℝ) (AD Ld : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hDiag : InterfaceDiagonalGffStatement aU AD Ld
      (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)))
    (hDiagonalGff : HasGFFScalingLimit (hmsosDiagonalHeightLaw L)
      (Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)) Ld) :
    ∃ s : ℝ, 0 < s ∧
      ∃ A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
        HasGFFScalingLimit (Q.map Prod.snd) s A := by
  let σ := Real.sqrt (aU / |LinearMap.det AD.toLinearMap|)
  have hdet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hσ : 0 < σ := Real.sqrt_pos_of_pos (div_pos hDiag.1 (abs_pos.mpr hdet))
  have hphysical := hmsosPhysicalHeightTransferFidi L hMix hD2 (hmsosDiagonalHeightLaw L) μφ
    rfl hμφ hSlopes σ Ld (hmsosPhysicalCoordinateEquiv L)
    (hmsosPhysicalCoordinateEquiv_formula L) hDiagonalGff
  exact ⟨σ / lozengeOrientationDensity L 2, div_pos hσ (L.density_positive 2),
    (hmsosPhysicalCoordinateEquiv L).symm.trans Ld,
    hphysical.2 Q hQfst hDisplacement hDisplacement2⟩

/-- Assemble the frozen Ising conclusion at the height-marginal boundary.
The proof of Theorem 6.4 [`thm:ising-gff-complete`] uses the cutoff estimate for local convergence. The GFF
is the same infinite-volume law furnished by the interface application. -/
theorem ising_gff_limits_of_singleSurfaceHeight_and_cutoff
    (hSurface : IsingSingleSurfaceHeightLimitStatement)
    (hCutoff : IsingJointCutoffHeightStatement)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ isingLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L := by
  let K : Set (ℝ × ℝ) := {(θ₁, θ₂)}
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_singleton, ?_⟩
    rintro p (hp : p ∈ K)
    rw [Set.mem_singleton_iff.mp hp]
    exact ⟨hθ₁, hθ₂⟩
  obtain ⟨βS, hS⟩ := hSurface θ₁ θ₂ hθ₁ hθ₂ Θ hΘ
  obtain ⟨βC, _, hC⟩ := hCutoff K hK
  refine ⟨max βS βC, fun β hβ hthreshold => ?_⟩
  obtain ⟨μ, hlocal, hint, hGff⟩ := hS β hβ ((le_max_left _ _).trans hthreshold)
  obtain ⟨ε, hε, htv⟩ := hC β ((le_max_right _ _).trans hthreshold)
    θ₁ θ₂ (by simp [K]) Θ hΘ
  exact ⟨μ, isingHeightConvergesLocally_of_cutoffTV hε htv hlocal, hint, hGff⟩

end TiltedIsing.Impl.Transfer
end
