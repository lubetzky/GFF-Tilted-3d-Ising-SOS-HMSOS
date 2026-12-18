-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MixedSummandSplit
public import TiltedIsing.Impl.Lozenge.TorusPatternCount

/-! # Rooted periodic thin coefficient patterns

See the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The quotient animal count is
uniform in the torus; no chosen lift, reference or defect decomposition
is an extra pattern label.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
noncomputable section
attribute [local instance] Classical.propDecidable
local instance mixedTorusThinTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Actual quotient footprints lie in the projected reference tiling. -/
theorem periodicFootprintPattern_subset_tiling {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (periodicFootprintPattern φ D : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
  rw [periodicFootprintPattern_coe]
  rintro _ ⟨q,_,rfl⟩
  exact ⟨surfacePlaquetteEdge φ.spin q,⟨q,rfl⟩,rfl⟩

/-- Good footprints and bad tube witnesses stay in the same tiling. -/
theorem periodicEnlargedFootprint_subset_tiling {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (B L R : ℝ) (hR : 2 ≤ R) :
    (periodicEnlargedFootprint φ D B L R hR : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
  unfold periodicEnlargedFootprint
  split_ifs
  · rw [periodicFootprintWitness,Set.Finite.coe_toFinset]
    exact periodicStackEnlargement_subset_tiling n Θ₁ Θ₂ _ _ _ L R
      (periodicFootprintPattern_subset_tiling φ D)
  · exact periodicFootprintPattern_subset_tiling φ D

/-- The exact union restriction discharges tiling membership for every
source periodic mixed summand. -/
theorem IsPeriodicMixedSummand.subset_tiling {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {B L R : ℝ} {hR : 2 ≤ R}
    {P : Finset (PeriodicTile n Θ₁ Θ₂)} {F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))}
    (h : IsPeriodicMixedSummand φ B L R hR P F) :
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin := by
  intro q hq
  rw [h.2.2.2] at hq
  obtain ⟨D,_,hD⟩ := Finset.mem_biUnion.mp hq
  exact periodicEnlargedFootprint_subset_tiling φ D B L R hR hD

/-- Rooted source thin coefficient patterns on the actual unordered
lozenge carrier, without summand multiplicity. -/
def rootedPeriodicMixedThinPatterns (β : ℝ) (hR : 2 ≤ historyRadius β)
    (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) :
    Set (Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) :=
  {Q | root ∈ TorusPatterns.lozengePatternSupport Q ∧
    ∃ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (z : Finset (TransverseTorus n Θ₁ Θ₂) → ENNReal) (P : Finset (PeriodicTile n Θ₁ Θ₂)),
      P.card = s ∧ periodicTilePattern n Θ₁ Θ₂ P = Q ∧
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected ∧
      periodicMixedThinCoefficient φ z (historyBudget β) (historyLength β)
        (historyRadius β) (historyThinThreshold β) hR P ≠ 0}

/-- Periodic thin patterns satisfy the same absolute rooted animal
bound, independently of topology and activities. -/
theorem mixedEnvelopes_torusThinCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (β : ℝ) (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      (rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
      (rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ root s).ncard ≤ C₀ ^ s := by
  obtain ⟨C₀,hC₀,hcount⟩ := TorusPatterns.rootedPatternCount_torus
  refine ⟨C₀,hC₀,?_⟩
  intro β hR n Θ₁ Θ₂ root s
  have hsub : rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ root s ⊆
      TorusPatterns.rootedLozengePatterns root s := by
    rintro Q ⟨hroot,φ,z,P,hsize,hPQ,hconn,hc⟩
    have hF : ∃ F, IsPeriodicMixedSummand φ (historyBudget β) (historyLength β) (historyRadius β) hR P F := by
      by_contra hn
      apply hc
      apply ENNReal.tsum_eq_zero.mpr
      intro F
      exact if_neg (fun h => hn ⟨F,h.1⟩)
    obtain ⟨F,hF⟩ := hF
    have hmatch := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
    rw [← hPQ]
    exact ⟨(periodicTilePattern_card n Θ₁ Θ₂ _ hmatch φ.matching φ.matching_agreement P (IsPeriodicMixedSummand.subset_tiling hF)).trans hsize,
      periodicTilePattern_matching n Θ₁ Θ₂ _ hmatch φ.matching φ.matching_agreement P (IsPeriodicMixedSummand.subset_tiling hF),
      by rwa [periodicTilePattern_support],by rwa [hPQ]⟩
  have hf : (TorusPatterns.rootedLozengePatterns root s).Finite := Set.toFinite _
  exact ⟨hf.subset hsub,(Set.ncard_le_ncard hsub hf).trans (hcount _ s root)⟩

end
end TiltedIsing.Impl.Lozenge

/-!
## Rooted thin-count portion of the torus clause

```lean
theorem mixedEnvelopes_torusThinCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ (β : ℝ) (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ),
      (rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ root s).Finite ∧
      (rootedPeriodicMixedThinPatterns β hR n Θ₁ Θ₂ root s).ncard ≤ C₀ ^ s
```

* One absolute C₀ is selected before the temperature, periods, root and size.
* Rooted coefficient patterns have the actual connected quotient-pattern carrier; references, activities and decompositions are existential witnesses.
* Finiteness and the C₀^s count follow from the torus animal count and the recovered reference-tiling membership.
* There is no restriction on contractibility, on the radius compared with the systole, or on the chosen nonnegative activities.
-/
