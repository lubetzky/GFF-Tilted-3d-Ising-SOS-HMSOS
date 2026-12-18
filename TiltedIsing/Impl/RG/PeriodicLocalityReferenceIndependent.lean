-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityFamilyTransport

/-! # Periodic coefficients are independent of the compatible reference

The family-transport mechanism for Lemma 4.10 [`lem:periodic-locality`].
The proof transports actual quotient fiber weights and every geometric
summand test; it does not impose a large-n assumption.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalityReferenceIndependentEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance g101PeriodicLocalityReferenceIndependentEq2 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance g101PeriodicLocalityReferenceIndependentEq3 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Conditional coefficient assembly from actual local-activity transport.
The geometric summand tests are discharged in this theorem. -/
theorem periodicLocality_coefficients_of_localActivity {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (zφ zψ : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal)
    (hlocal : ∀ (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂)),
      (∀ x, QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
        ψ.height (x + (K, K)) = φ.height x + K) →
      zφ D = zψ (periodicLocalitySupportTranslation K D))
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    periodicMixedCoefficient φ zφ B L R hR P = periodicMixedCoefficient ψ zψ B L R hR P ∧
      periodicMixedThinCoefficient φ zφ B L R d hR P =
        periodicMixedThinCoefficient ψ zψ B L R d hR P ∧
      periodicMixedFatCoefficient φ zφ B L R d hR P =
        periodicMixedFatCoefficient ψ zψ B L R d hR P := by
  obtain ⟨K, hface⟩ := periodicReference_faceAt_intrinsicTranslation φ ψ P hPφ hPψ hconn
  have hfaceBack : ∀ t ∈ P,
      (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
          (-K, -K, -K) := by
    intro t ht
    refine ⟨(hface t ht).1.symm, ?_⟩
    rw [(hface t ht).2]
    ext <;> simp
  let e := periodicLocalitySupportTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K
  have hQ (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
      (hF : IsPeriodicMixedSummand φ B L R hR P F) :
      ∀ D ∈ F, periodicEnlargedFootprint ψ (e D) B L R hR =
        periodicEnlargedFootprint φ D B L R hR := by
    intro D hD
    apply periodicEnlargedFootprint_eq_of_intrinsicTranslation φ ψ P hPφ hPψ hconn K hface
    intro t ht
    rw [hF.2.2.2]
    exact Finset.mem_biUnion.mpr ⟨D, hD, ht⟩
  have hfull (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
      IsPeriodicMixedSummand φ B L R hR P F ↔
        IsPeriodicMixedSummand ψ B L R hR P (finiteSupportFamilyEquiv e F) := by
    constructor
    · intro hF
      exact (periodicMixedSummand_map_iff φ ψ B L R hR P K F (hQ F hF)).mpr hF
    · intro hF
      have hQback : ∀ D ∈ finiteSupportFamilyEquiv e F,
          periodicEnlargedFootprint φ (periodicLocalitySupportTranslation (-K) D) B L R hR =
            periodicEnlargedFootprint ψ D B L R hR := by
        intro D hD
        apply periodicEnlargedFootprint_eq_of_intrinsicTranslation ψ φ P hPψ hPφ hconn
          (-K) hfaceBack
        intro t ht
        rw [hF.2.2.2]
        exact Finset.mem_biUnion.mpr ⟨D, hD, ht⟩
      have hh := (periodicMixedSummand_map_iff ψ φ B L R hR P (-K)
        (finiteSupportFamilyEquiv e F) hQback).mpr hF
      simpa only [e, periodicLocalityFamilyTranslation_inverse] using hh
  apply periodicMixedCoefficients_eq_of_summandReindex φ ψ
    zφ zψ B L R d hR P e hfull
  · intro F hF
    exact (periodicReference_goodMass_eq_of_intrinsicTranslation
      φ ψ P hPφ hPψ hconn K hface B L R hR F hF).symm
  · intro F hF
    change (∏ D ∈ F, zφ D) =
      ∏ D ∈ F.image e, zψ D
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro D hD
      apply hlocal K D
      apply periodicReference_columnHeight_shift_of_footprint_fixed_translation
        φ ψ P hPφ hPψ hconn K hface
      intro t ht
      rw [hF.2.2.2]
      exact Finset.mem_biUnion.mpr ⟨D, hD,
        periodicFootprintPattern_subset_enlarged φ D B L R hR ht⟩
    · exact e.injective.injOn

/-- The unrestricted quotient-activity version of reference independence.
This helper is not the source HMSOS coefficient: it omits the two additional
transverse monotonicity tests. -/
theorem periodicLocality_referenceIndependent {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (B L R d : ℝ) (hR : 2 ≤ R) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    periodicActualCoefficient β φ B L R hR P = periodicActualCoefficient β ψ B L R hR P ∧
      periodicActualThinCoefficient β φ B L R d hR P =
        periodicActualThinCoefficient β ψ B L R d hR P ∧
      periodicActualFatCoefficient β φ B L R d hR P =
        periodicActualFatCoefficient β ψ B L R d hR P := by
  apply periodicLocality_coefficients_of_localActivity φ ψ
    (periodicActivity β φ) (periodicActivity β ψ) ?_ B L R d hR P hPφ hPψ hconn
  intro K D hh
  exact periodicActualActivity_eq_of_localHeight β φ ψ K D hh

end
end TiltedIsing.Impl.RG
