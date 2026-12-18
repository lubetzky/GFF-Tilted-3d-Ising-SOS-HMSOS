-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityWitnessRows

/-! # The deterministic periodic enlargement is intrinsic

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Complete walls are paired through the common diagonal
shift and prescribed periods; their ball cores close identically in the
common pattern. The original footprint and all retained tubes therefore
produce exactly the same witness in both references.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalityWitnessTransportEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance g101PeriodicLocalityWitnessTransportEq2 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The actual deterministic footprint witnesses coincide under local height
recovery whenever the original witness lies inside the common torus pattern. -/
theorem periodicFootprintWitness_eq_of_localHeight {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂)) (L R : ℝ) (hR : 2 ≤ R)
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K)
    (hcl : periodicFootprintWitness φ D L R hR ⊆ P) :
    periodicFootprintWitness ψ (periodicLocalitySupportTranslation K D) L R hR =
      periodicFootprintWitness φ D L R hR := by
  have hT := periodicReference_footprintPattern_translate_of_localHeight φ ψ D K hheight
  have hrows (v : TransverseTorus n Θ₁ Θ₂)
      (hv : v ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D) (d : Fin 2)
      (ha : footprintWallActive (periodicFootprintNeighborhood n Θ₁ Θ₂ D) v d) :
      (ψ.wallRow (footprintSquareLift (periodicLocalityColumnTranslation K v)) d).length =
          (φ.wallRow (footprintSquareLift v) d).length ∧
      (L ≤ ((φ.wallRow (footprintSquareLift v) d).length : ℝ) →
        projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage ψ.spin)
            (ψ.wallRow (footprintSquareLift (periodicLocalityColumnTranslation K v)) d) R =
          projectedTube n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
            (φ.wallRow (footprintSquareLift v) d) R) := by
    obtain ⟨p, hp⟩ := periodicReference_wallRow_chosenLift φ ψ K D hheight v hv d ha
    refine ⟨by rw [hp]; rfl, ?_⟩
    intro hl
    rw [periodicReference_wallTube_chosenLift φ ψ K D hheight v hv d ha R]
    apply projectedTube_eq_of_subset_commonPattern φ ψ P hPφ hPψ
    exact fun t ht => hcl (periodicWallTube_subset_witness φ D L R hR v hv d ha hl ht)
  ext t
  rw [mem_periodicFootprintWitness_iff_wallTube, mem_periodicFootprintWitness_iff_wallTube]
  constructor
  · rintro (ht | ⟨w, hw, d, ha, hl, ht⟩)
    · exact Or.inl (hT ▸ ht)
    · rw [periodicFootprintNeighborhood_translate] at hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      have ha' := (footprintWallActive_intrinsicShift K D v d).mp ha
      obtain ⟨hlen, htube⟩ := hrows v hv d ha'
      have hl' : L ≤ ((φ.wallRow (footprintSquareLift v) d).length : ℝ) := by
        rwa [hlen] at hl
      exact Or.inr ⟨v, hv, d, ha', hl', (htube hl') ▸ ht⟩
  · rintro (ht | ⟨v, hv, d, ha, hl, ht⟩)
    · exact Or.inl (hT.symm ▸ ht)
    · have hw : periodicLocalityColumnTranslation K v ∈
          periodicFootprintNeighborhood n Θ₁ Θ₂ (periodicLocalitySupportTranslation K D) := by
        rw [periodicFootprintNeighborhood_translate]
        exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have ha' := (footprintWallActive_intrinsicShift K D v d).mpr ha
      obtain ⟨hlen, htube⟩ := hrows v hv d ha
      refine Or.inr ⟨periodicLocalityColumnTranslation K v, hw, d, ha', ?_, ?_⟩
      · rwa [hlen]
      · exact (htube hl).symm ▸ ht

end
end TiltedIsing.Impl.RG
