-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityEnlargement
public import TiltedIsing.Impl.RG.PeriodicLocalitySummandReindex

/-! # Whole-family tests under intrinsic translation

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the actual candidate correspondence preserves support
compatibility, overlap paths inside the family, and the exact enlarged union.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable
local instance g101PeriodicLocalityFamilyTransportEq1 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _
local instance g101PeriodicLocalityFamilyTransportEq2 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _
local instance g101PeriodicLocalityFamilyTransportEq3 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Conditional family transport; the geometric enlargement hypothesis is
proved by `periodicEnlargedFootprint_eq_of_intrinsicTranslation`. -/
theorem periodicMixedSummand_map_iff {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂) (B L R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (K : ℤ)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hQ : ∀ D ∈ F, periodicEnlargedFootprint ψ (periodicLocalitySupportTranslation K D) B L R hR =
      periodicEnlargedFootprint φ D B L R hR) :
    IsPeriodicMixedSummand ψ B L R hR P
        (finiteSupportFamilyEquiv (periodicLocalitySupportTranslation K) F) ↔
      IsPeriodicMixedSummand φ B L R hR P F := by
  let e := periodicLocalitySupportTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K
  let E := finiteSupportFamilyEquiv e F
  let I := periodicLocalityFamilyIndexEquiv K F
  let g : periodicMixedOverlapGraph φ B L R hR F ≃g periodicMixedOverlapGraph ψ B L R hR E :=
    { toEquiv := I
      map_rel_iff' := by
        intro D D'
        change (I D ≠ I D' ∧
          (periodicEnlargedFootprint ψ (e D.val) B L R hR ∩
            periodicEnlargedFootprint ψ (e D'.val) B L R hR).Nonempty) ↔
          (D ≠ D' ∧ _)
        rw [I.injective.ne_iff, hQ D.val D.property, hQ D'.val D'.property] }
  have hs : (∀ D ∈ E, PeriodicSupportConnected D) ↔
      ∀ D ∈ F, PeriodicSupportConnected D := by
    change (∀ D ∈ F.image e, PeriodicSupportConnected D) ↔ _
    simp only [Finset.forall_mem_image]
    exact forall₂_congr (fun D _ => periodicSupportConnected_translation_iff K D)
  have hp : (∀ D ∈ E, ∀ D' ∈ E, D ≠ D' → periodicMixedCompatible D D') ↔
      ∀ D ∈ F, ∀ D' ∈ F, D ≠ D' → periodicMixedCompatible D D' := by
    constructor
    · intro h D hD D' hD' hne
      have heD : e D ∈ E := Finset.mem_image.mpr ⟨D, hD, rfl⟩
      have heD' : e D' ∈ E := Finset.mem_image.mpr ⟨D', hD', rfl⟩
      exact (periodicMixedCompatible_translation_iff K D D').mp
        (h (e D) heD (e D') heD' (e.injective.ne hne))
    · intro h D hD D' hD' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hD
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hD'
      exact (periodicMixedCompatible_translation_iff K a b).mpr
        (h a ha b hb (fun hab => hne (congrArg e hab)))
  have hu : E.biUnion (fun D => periodicEnlargedFootprint ψ D B L R hR) =
      F.biUnion (fun D => periodicEnlargedFootprint φ D B L R hR) := by
    change (F.image e).biUnion _ = _
    rw [Finset.image_biUnion]
    exact Finset.biUnion_congr rfl hQ
  change (∀ D ∈ E, _) ∧ _ ∧ _ ∧ _ ↔ _
  rw [hs, hp, ← g.connected_iff, hu]
  rfl

end
end TiltedIsing.Impl.RG
