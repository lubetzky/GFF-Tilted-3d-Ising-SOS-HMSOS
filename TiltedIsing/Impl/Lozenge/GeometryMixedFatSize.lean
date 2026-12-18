-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedSixClasses

/-!
# The minimum size of a fat mixed summand

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]: a summand with good mass below dβ|P| must
contain a bad support, and its footprint already has at least Bβ tiles.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set
noncomputable section
attribute [local instance] Classical.propDecidable
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Every reference footprint is contained in its mixed enlargement,
independently of the good/bad decision (§3.1.4 [`sec:hmsos-rg-input`]). -/
theorem periodicFootprintPattern_subset_enlarged {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (B L R : ℝ) (hR : 2 ≤ R) :
    periodicFootprintPattern φ D ⊆ periodicEnlargedFootprint φ D B L R hR := by
  classical
  unfold periodicEnlargedFootprint
  split_ifs with hb
  · intro q hq
    rw [periodicFootprintWitness, Set.Finite.mem_toFinset]
    exact subset_periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.spin)
      (periodicFootprintPattern φ D)
      (periodicFootprintPiece φ (periodicFootprintNeighborhood n Θ₁ Θ₂ D)) L hR
      (fun i J hi => ((periodicFootprintPiece_rows φ _ i J hi).1)) hq
  · exact Finset.Subset.refl _

/-- The source minimum-size argument applies to every contributing
fat summand, without knowing its activity (the proof of Proposition 3.12 [`prop:mixed-envelopes`]). -/
theorem periodicMixedFat_size {ι : Type*} [Fintype ι] {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : ι → Finset (TransverseTorus n Θ₁ Θ₂)) (hD : ∀ j, (D j).Nonempty)
    (B L R d : ℝ) (hR : 2 ≤ R) (hB : 0 ≤ B) (hd : d < 1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (hPne : P.Nonempty)
    (hP : P = Finset.univ.biUnion (fun j => periodicEnlargedFootprint φ (D j) B L R hR))
    (hgood : periodicMixedGoodMass φ D B < d * P.card) : B ≤ P.card := by
  classical
  have hbad : ∃ j, periodicFootprintBad φ B (D j) := by
    by_contra hn
    have hn' (j : ι) : ¬ periodicFootprintBad φ B (D j) := fun hj => hn ⟨j, hj⟩
    have hcard : (P.card : ℝ) ≤ periodicMixedGoodMass φ D B := by
      have hc : P.card ≤ ∑ j, (periodicEnlargedFootprint φ (D j) B L R hR).card := by
        rw [hP]
        exact Finset.card_biUnion_le
      have hc' : (P.card : ℝ) ≤ ∑ j, ((periodicEnlargedFootprint φ (D j) B L R hR).card : ℝ) := by
        exact_mod_cast hc
      simpa only [periodicMixedGoodMass, periodicEnlargedFootprint, hn', ite_false] using hc'
    have hp : 0 < (P.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hPne
    nlinarith
  obtain ⟨j, hj⟩ := hbad
  have hTP : periodicFootprintPattern φ (D j) ⊆ P := by
    rw [hP]
    exact (periodicFootprintPattern_subset_enlarged φ (D j) B L R hR).trans
      (Finset.subset_biUnion_of_mem (fun j => periodicEnlargedFootprint φ (D j) B L R hR)
        (Finset.mem_univ j))
  have hDc : (1 : ℝ) ≤ (D j).card := by exact_mod_cast Finset.card_pos.mpr (hD j)
  have hTc : ((periodicFootprintPattern φ (D j)).card : ℝ) ≤ P.card :=
    Nat.cast_le.mpr (Finset.card_le_card hTP)
  exact (le_mul_of_one_le_right hB hDc).trans (hj.trans hTc)

end
end TiltedIsing.Impl.Lozenge
