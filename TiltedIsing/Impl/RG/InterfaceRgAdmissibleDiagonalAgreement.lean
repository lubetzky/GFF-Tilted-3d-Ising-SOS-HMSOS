-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleDiagonalSums
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleTorusCollections

/-! # Reference independence of the chosen interface coefficient -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer TiltedIsing.Impl.Interface.MarkedGas
open scoped Classical

noncomputable section

/-- The chosen torus coefficient agrees with the corrected gas coefficient on each
representing reference when the torus admits the witness radius or is below the witness cutoff. -/
theorem interfaceRgChosenCoefficient_eq_of_scale_or_small :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (t : ℝ) (T : RGTorusShape)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂),
        InterfaceRgWitnessScaleOrSmall β n Θ₁ Θ₂ →
        ∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : RGTorusPattern T),
          P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
            (physicalFootprintReference (interfaceReferenceSurface M)
              (sosPhysicalImageReference_monotone M)).matching.descend →
          interfaceRgChosenCoefficient U hn β t T hL P =
            interfaceRgTorusCoefficient U hn M β t T hL P := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgActualReference_coeff_envelope_eq
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn t T hL hs M P hP
  apply interfaceRgChosenCoefficient_eq_of_agreement U hn β t T hL _ M P hP
  intro A A' Q hA hA'
  let Q' := hmsosRgPattern T n Θ₁ Θ₂ hL Q.1
  let F (B : RootingVolumeTorusTiling n Θ₁ Θ₂) :=
    (physicalFootprintReference (interfaceReferenceSurface B)
      (sosPhysicalImageReference_monotone B)).matching.descend
  have sub (B : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (hB : Q.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL (F B)) :
      Q' ⊆ canonicalMatchingTiles (F B) :=
    (interfaceRgTorusPattern_containment_of_matching_image T n Θ₁ Θ₂ hL (F B) _
      (interfaceRgMatchingEdges_image T n Θ₁ Θ₂ hL (F B)) Q).mp hB
  have mem (B : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (hB : Q.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL (F B)) :
      Q' ∈ canonicalCompletionPatterns (F B) :=
    (interfaceRgTorusPattern_mem_canonical_iff T n Θ₁ Θ₂ hL (F B) Q).mpr (sub B hB)
  have decode (B : RootingVolumeTorusTiling n Θ₁ Θ₂)
      (hB : Q.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL (F B)) :
      interfaceRgTorusCoefficient U hn B β t T hL Q =
        (interfaceMarkedGasData U hn B β t).coeff (interfaceRgPatternFaces B Q') := by
    have htiling : (Q' : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ ''
        surfacePlaquetteImage (interfaceReferenceSurface B).1 := by
      intro q hq
      exact canonicalMatchingTiles_subset_reference _ (sub B hB hq)
    change interfaceRgPeriodicCoefficient U hn B β t Q' = _
    rw [interfaceRgPeriodicCoefficient, if_pos htiling]
    rfl
  rw [decode A hA, decode A' hA']
  exact (hβ₀ U β hβ hn A A' t Q' (mem A hA) (mem A' hA') hs).1

/-- At the witness scales the chosen torus coefficient agrees with the
corrected gas coefficient on each representing reference. -/
theorem interfaceRgChosenCoefficient_eq_at_witness_scales :
    ∃ β₀ : ℝ, ∀ {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ), β₀ ≤ β →
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (t : ℝ) (T : RGTorusShape)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∀ (M : RootingVolumeTorusTiling n Θ₁ Θ₂) (P : RGTorusPattern T),
          P.1 ⊆ interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
            (physicalFootprintReference (interfaceReferenceSurface M)
              (sosPhysicalImageReference_monotone M)).matching.descend →
          interfaceRgChosenCoefficient U hn β t T hL P =
            interfaceRgTorusCoefficient U hn M β t T hL P := by
  obtain ⟨β₀, h⟩ := interfaceRgChosenCoefficient_eq_of_scale_or_small
  refine ⟨β₀, ?_⟩
  intro C₀ U β hβ n Θ₁ Θ₂ hn t T hL hs
  exact h U β hβ hn t T hL (Or.inl hs)

/-- The chosen coefficients give positive completion on each actual
prescribed-sector reference at the witness scales. -/
theorem interfaceRgChosenCompletion_pos_at_witness_scales {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ t₀ : ℝ, ∀ β ≥ β₀, ∀ t ≥ t₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ)) (T : RGTorusShape)
        (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂),
        historyRadius β ≤ interfaceCoverc * flatTorusSystole n Θ₁ Θ₂ →
        ∀ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
          0 < rgTorusPatternCompletion (interfaceRgChosenCoefficient U hn β t T hL)
            (interfaceRgMatchingEdges T n Θ₁ Θ₂ hL
              (physicalFootprintReference (interfaceReferenceSurface M)
                (sosPhysicalImageReference_monotone M)).matching.descend) := by
  obtain ⟨β₀, hβ₀⟩ := interfaceRgChosenCoefficient_eq_at_witness_scales
  obtain ⟨t₀, ht₀⟩ := interfaceRgTorusCompletion_pos_of_coefficients U
  refine ⟨β₀, t₀, ?_⟩
  intro β hβ t ht n Θ₁ Θ₂ hn T hL hs M
  exact ht₀ t ht β hn M T hL _ (hβ₀ U β hβ hn t T hL hs M)

end
end TiltedIsing.Impl.RG
