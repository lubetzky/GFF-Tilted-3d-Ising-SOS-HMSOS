-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityWitnessTransport

/-! # Intrinsic periodic mixed enlargements

See the proof of Lemma 4.10 [`lem:periodic-locality`]. All geometric enlargement data, including bad-footprint
wall tubes and their closures, are determined by the common pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalityEnlargementEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance g101PeriodicLocalityEnlargementEq2 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance g101PeriodicLocalityEnlargementEq3 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every enlarged candidate lying in the common pattern has exactly the
same enlargement after the intrinsic diagonal support shift. -/
theorem periodicEnlargedFootprint_eq_of_intrinsicTranslation
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 + (K, K, K))
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (B L R : ℝ) (hR : 2 ≤ R)
    (hQ : periodicEnlargedFootprint φ D B L R hR ⊆ P) :
    periodicEnlargedFootprint ψ (periodicLocalitySupportTranslation K D) B L R hR =
      periodicEnlargedFootprint φ D B L R hR := by
  have hD : (periodicFootprintPattern φ D : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂)) :=
    fun t ht => hQ (periodicFootprintPattern_subset_enlarged φ D B L R hR ht)
  have hh := periodicReference_columnHeight_shift_of_footprint_fixed_translation
    φ ψ P hPφ hPψ hconn K hface D hD
  have hT := periodicReference_footprintPattern_translate_of_localHeight φ ψ D K hh
  have hbad : periodicFootprintBad ψ B (periodicLocalitySupportTranslation K D) ↔
      periodicFootprintBad φ B D := by
    simp only [periodicFootprintBad, hT, periodicLocalitySupportTranslation_card]
  by_cases hb : periodicFootprintBad φ B D
  · have hb' := hbad.mpr hb
    simp only [periodicEnlargedFootprint, if_pos hb, if_pos hb'] at hQ ⊢
    exact periodicFootprintWitness_eq_of_localHeight φ ψ P hPφ hPψ K D L R hR hh hQ
  · have hb' : ¬ periodicFootprintBad ψ B (periodicLocalitySupportTranslation K D) :=
      fun h => hb (hbad.mp h)
    simpa only [periodicEnlargedFootprint, if_neg hb, if_neg hb'] using hT

/-- Undoing the intrinsic support translation restores every finite support. -/
theorem periodicLocalitySupportTranslation_inverse {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicLocalitySupportTranslation (-K) (periodicLocalitySupportTranslation K D) = D := by
  change (D.image (periodicLocalityColumnTranslation K)).image
    (periodicLocalityColumnTranslation (-K)) = D
  rw [Finset.image_image]
  have he : (fun v : TransverseTorus n Θ₁ Θ₂ =>
      periodicLocalityColumnTranslation (-K) (periodicLocalityColumnTranslation K v)) = id := by
    funext v
    change (v + QuotientAddGroup.mk (K, K)) + QuotientAddGroup.mk (-K, -K) = v
    rw [add_assoc, ← QuotientAddGroup.mk_add]
    have hp : ((K, K) : HexCoord) + (-K, -K) = 0 := by ext <;> simp
    rw [hp, QuotientAddGroup.mk_zero, add_zero]
  change D.image (fun v => periodicLocalityColumnTranslation (-K)
    (periodicLocalityColumnTranslation K v)) = D
  rw [he, Finset.image_id]

/-- The two family translations are inverse on the entire family carrier. -/
theorem periodicLocalityFamilyTranslation_inverse {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    finiteSupportFamilyEquiv (periodicLocalitySupportTranslation (-K))
        (finiteSupportFamilyEquiv (periodicLocalitySupportTranslation K) F) = F := by
  change (F.image (periodicLocalitySupportTranslation K)).image
    (periodicLocalitySupportTranslation (-K)) = F
  rw [Finset.image_image]
  change F.image (fun D => periodicLocalitySupportTranslation (-K)
    (periodicLocalitySupportTranslation K D)) = F
  have he : (fun D : Finset (TransverseTorus n Θ₁ Θ₂) => periodicLocalitySupportTranslation (-K)
      (periodicLocalitySupportTranslation K D)) = id :=
    funext (periodicLocalitySupportTranslation_inverse K)
  rw [he, Finset.image_id]

end
end TiltedIsing.Impl.RG
