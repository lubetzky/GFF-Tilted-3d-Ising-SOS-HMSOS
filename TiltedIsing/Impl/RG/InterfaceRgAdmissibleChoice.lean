-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleCompletion

/-! # Gluing reference coefficients on torus patterns -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

/-- A pattern is represented if it is contained in one of the prescribed-sector
reference matchings. -/
def InterfaceRgPatternRepresented {n Θ₁ Θ₂ : ℕ+} (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) : Prop :=
  ∃ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
    P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend

/-- Glue the coefficients by choosing a reference containing the pattern. This is
only a prescribed-sector construction; independence of the choice is a separate
obligation. -/
def interfaceRgChosenCoefficient {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) : ℝ :=
  if h : InterfaceRgPatternRepresented T hL P then
    interfaceRgTorusCoefficient U hn (Classical.choose h) β t T hL P
  else 0

/-- If overlapping reference constructions agree, the chosen coefficient agrees
with every reference containing the pattern. -/
theorem interfaceRgChosenCoefficient_eq_of_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (β t : ℝ) (T : RGTorusShape)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (hagree : ∀ (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : RGTorusPattern T),
      P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
        (physicalFootprintReference (interfaceReferenceSurface M)
          (sosPhysicalImageReference_monotone M)).matching.descend →
      P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
        (physicalFootprintReference (interfaceReferenceSurface N)
          (sosPhysicalImageReference_monotone N)).matching.descend →
      interfaceRgTorusCoefficient U hn M β t T hL P =
        interfaceRgTorusCoefficient U hn N β t T hL P)
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : RGTorusPattern T)
    (hP : P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
      (physicalFootprintReference (interfaceReferenceSurface M)
        (sosPhysicalImageReference_monotone M)).matching.descend) :
    interfaceRgChosenCoefficient U hn β t T hL P =
      interfaceRgTorusCoefficient U hn M β t T hL P := by
  have hex : InterfaceRgPatternRepresented T hL P := ⟨M, hP⟩
  simp only [interfaceRgChosenCoefficient, dif_pos hex]
  exact hagree (Classical.choose hex) M P (Classical.choose_spec hex) hP

/-- Under reference independence, the chosen coefficients have positive completion
on every encoded prescribed-sector reference, uniformly for sufficiently large `t`. -/
theorem interfaceRgChosenCompletion_pos_of_agreement {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ β : ℝ, ∀ {n Θ₁ Θ₂ : ℕ+}
      (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
      (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂),
      (∀ (M N : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : RGTorusPattern T),
        P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
          (physicalFootprintReference (interfaceReferenceSurface M)
            (sosPhysicalImageReference_monotone M)).matching.descend →
        P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
          (physicalFootprintReference (interfaceReferenceSurface N)
            (sosPhysicalImageReference_monotone N)).matching.descend →
        interfaceRgTorusCoefficient U hn M β t T hL P =
          interfaceRgTorusCoefficient U hn N β t T hL P) →
      ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        0 < rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β t T hL)
          (interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
            (physicalFootprintReference (interfaceReferenceSurface M)
              (sosPhysicalImageReference_monotone M)).matching.descend) := by
  obtain ⟨t₀, ht₀⟩ := interfaceRgTorusCompletion_pos_of_coefficients U
  refine ⟨t₀, ?_⟩
  intro t ht β n Θ₁ Θ₂ hn T hL hagree M
  apply ht₀ t ht β hn M T hL
  intro P hP
  exact interfaceRgChosenCoefficient_eq_of_agreement U hn β t T hL hagree M P hP

end
end TiltedIsing.Impl.RG
