-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitLaw
public import TiltedIsing.Impl.Sos.PlanarHistoryCarrier
import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientFibers
import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Whole-line certificates for the two limiting SOS sortings -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
noncomputable section

/-- Each sorting line is read in a single complete finite history.
The first certificate sees the intermediate and reference spins on the
entire direction-0 line. The second sees the final and intermediate spins
on the entire direction-1 line (§6.4 [`sec:sos-physical-limit`]). -/
def SosPhysicalSortingLineCertificates (p : SosPhysicalTriple) : Prop :=
  ∀ c : Cube,
    (∃ (φ : PlanarFootprintReference) (h : SosFinitePlanarHistory φ),
      fiber 0 (occupiedCubeConfiguration (p 1)) c = fiber 0 h.intermediate.1 c ∧
      occupiedCubeConfiguration (p 2) c = φ.spin c) ∧
    (∃ (φ : PlanarFootprintReference) (h : SosFinitePlanarHistory φ),
      fiber 1 (occupiedCubeConfiguration (p 0)) c = fiber 1 h.finalState.1 c ∧
      occupiedCubeConfiguration (p 1) c = h.intermediate.1 c)

/-- Convert the two spin sorting equations to the physical height equations. -/
theorem sosPhysicalSortingIdentities_of_tetris (p : SosPhysicalTriple)
    (h₁ : tetris 0 (occupiedCubeConfiguration (p 1)) = occupiedCubeConfiguration (p 2))
    (h₂ : tetris 1 (occupiedCubeConfiguration (p 0)) = occupiedCubeConfiguration (p 1)) :
    physicalSosT1Height (p 1) = p 2 ∧ physicalSosT2Height (p 0) = p 1 := by
  have hfix : tetris 2 (occupiedCubeConfiguration (p 0)) = occupiedCubeConfiguration (p 0) := by
    apply tetris_eq_self_of_antitone
    · rintro ⟨x,y,z⟩
      refine ⟨⟨p 0 (x,y), ?_⟩, ⟨p 0 (x,y), ?_⟩⟩
      · intro k hk
        exact decide_eq_true hk
      · intro k hk
        exact decide_eq_false (not_lt_of_ge hk)
    · rintro ⟨x,y,z⟩
      change decide (z + 1 < p 0 (x,y)) ≤ decide (z < p 0 (x,y))
      by_cases hz : z + 1 < p 0 (x,y)
      · simp [hz, show z < p 0 (x,y) by omega]
      · simp [hz]
  constructor
  · funext z
    unfold physicalSosT1Height
    rw [h₁, physicalHmsos_columnHeight_occupied]
  · funext z
    unfold physicalSosT2Height
    rw [hfix, h₂, physicalHmsos_columnHeight_occupied]

/-- Whole-line agreement transfers the exact Tetris equations of the
individual histories to the decoded physical triple. -/
theorem sosPhysicalSortingIdentities_of_lineCertificates
    (p : SosPhysicalTriple) (hcert : SosPhysicalSortingLineCertificates p) :
    physicalSosT1Height (p 1) = p 2 ∧ physicalSosT2Height (p 0) = p 1 := by
  have h₁ : tetris 0 (occupiedCubeConfiguration (p 1)) = occupiedCubeConfiguration (p 2) := by
    funext c
    obtain ⟨φ, h, hf, hp⟩ := (hcert c).1
    change sorted (fiber 0 (occupiedCubeConfiguration (p 1)) c) (cubeCoord c 0) = _
    rw [hf, hp]
    exact congrFun h.spinConstraints.1 c
  have h₂ : tetris 1 (occupiedCubeConfiguration (p 0)) = occupiedCubeConfiguration (p 1) := by
    funext c
    obtain ⟨φ, h, hf, hp⟩ := (hcert c).2
    change sorted (fiber 1 (occupiedCubeConfiguration (p 0)) c) (cubeCoord c 1) = _
    rw [hf, hp]
    exact congrFun h.spinConstraints.2.1 c
  exact sosPhysicalSortingIdentities_of_tetris p h₁ h₂

/-- The two source sorting identities in the temperature regime of
§6.4 [`sec:sos-physical-limit`]. -/
def SosSortingIdentitiesLargeBetaStatement : Prop :=
  ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
      ∀ μ : ProbabilityMeasure SosPhysicalTriple,
        SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
        ∀ᵐ p ∂(μ : Measure SosPhysicalTriple),
          physicalSosT1Height (p 1) = p 2 ∧ physicalSosT2Height (p 0) = p 1

/-- Almost-sure whole-line certificates give the two identities at the
same large-temperature threshold, with the source quantifier order. -/
theorem sosSortingIdentities_largeBeta_of_lineCertificates
    (h : ∀ θ₁ θ₂ : ℝ, 0 < θ₁ → 0 < θ₂ →
      ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β →
        ∀ μ : ProbabilityMeasure SosPhysicalTriple,
          SosPhysicalTripleLocalLimit β θ₁ θ₂ μ →
          ∀ᵐ p ∂(μ : Measure SosPhysicalTriple), SosPhysicalSortingLineCertificates p) :
    SosSortingIdentitiesLargeBetaStatement := by
  intro θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨β₀, hβ₀⟩ := h θ₁ θ₂ hθ₁ hθ₂
  refine ⟨β₀, fun β hβ μ hμ => ?_⟩
  filter_upwards [hβ₀ β hβ μ hμ] with p hp
  exact sosPhysicalSortingIdentities_of_lineCertificates p hp

end
end TiltedIsing.Impl.Transfer
end
