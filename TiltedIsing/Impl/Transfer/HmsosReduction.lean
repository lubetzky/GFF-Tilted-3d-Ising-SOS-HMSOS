-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosLeafSectorReduction
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSourceIdentification

/-! # HMSOS Theorem 1 from the source-node inputs -/

public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing
open MeasureTheory

/-- The canonical law, shared tuning and central-sector pair, pressure
and witness inputs used for the local conclusion. -/
structure HmsosP124MilestoneALeaves : Prop where
  sector : HmsosFixedSectorLeaves
  envelopeWitnessTail : HmsosEnvelopeWitnessTailLeaf

/-- Adds the same-member bulk matching, scalar spectrum and
finite-dimensional height theorem at one producer-selected setup. -/
structure HmsosP124MilestoneBLeaves : Prop where
  localLeaves : HmsosP124MilestoneALeaves
  heightInputs : HmsosHeightInputs

/-- Insert the proved prescribed-sector reduction into the Gaussian inputs. -/
theorem hmsosMilestoneBLeaves_of_p124Leaves (h : HmsosP124MilestoneBLeaves) :
    HmsosMilestoneBLeaves :=
  ⟨⟨hmsosFixedSectorLeaf_of_sectorLeaves h.localLeaves.sector, h.localLeaves.envelopeWitnessTail⟩,
    h.heightInputs⟩

/-- The first two frozen HMSOS conjuncts, conditional on the physical
local-limit paper inputs (Theorem 1 [`thm:gff-limits`]). -/
theorem hmsos_local_limit_of_p124Leaves
    (h : HmsosP124MilestoneALeaves)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) :=
  hmsos_local_limit_of_milestoneALeaves ⟨hmsosFixedSectorLeaf_of_sectorLeaves h.sector,
    h.envelopeWitnessTail⟩ θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The full frozen HMSOS conclusion conditional on the physical paper
inputs, through the finite-test transfer (Theorem 1 [`thm:gff-limits`]). -/
theorem hmsos_gff_limits_of_p124Leaves
    (h : HmsosP124MilestoneBLeaves)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (Θ : ℕ+ → ℕ+ × ℕ+) (hΘ : IsAdmissibleWinding θ₁ θ₂ Θ) :
    ∃ β₀ : ℝ, ∀ β : ℝ, 0 < β → β₀ ≤ β →
      ∃ μ : ProbabilityMeasure (ℤ × ℤ → ℤ),
        ConvergesLocally (fun n ↦ hmsosLaw β n (Θ n).1 (Θ n).2) μ ∧
        (∀ x : ℤ × ℤ, Integrable (fun h : ℤ × ℤ → ℤ ↦ (h x : ℝ)) (μ : Measure (ℤ × ℤ → ℤ))) ∧
        ∃ s : ℝ, 0 < s ∧
          ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
            HasGFFScalingLimit μ s L :=
  hmsos_gff_limits_of_milestoneBLeaves (hmsosMilestoneBLeaves_of_p124Leaves h) θ₁ θ₂ hθ₁ hθ₂ Θ hΘ

/-- The accompanying physical finite-dimensional envelope and every-member
covariance reduction at the envelope's selected matched setup. -/
theorem hmsosEnvelopeAndCovarianceFidi_of_p124Leaves (h : HmsosP124MilestoneBLeaves) :
    HmsosCanonicalEnvelopeFidiStatement ∧ HmsosEnvelopeWitnessTailLeaf ∧
      HmsosCanonicalEnvelopeFidiWith HmsosEveryMatchedCovarianceFidiAt :=
  hmsosEnvelopeAndCovarianceFidi_of_milestoneBLeaves (hmsosMilestoneBLeaves_of_p124Leaves h)

/-- The canonical finite-test envelope and its physical witness tail. -/
theorem hmsosEnvelopeFidi_of_p124Leaves (h : HmsosP124MilestoneBLeaves) :
    HmsosCanonicalEnvelopeFidiStatement ∧ HmsosEnvelopeWitnessTailLeaf :=
  let hf := hmsosEnvelopeAndCovarianceFidi_of_p124Leaves h
  ⟨hf.1, hf.2.1⟩

end TiltedIsing.Impl.Transfer

end
