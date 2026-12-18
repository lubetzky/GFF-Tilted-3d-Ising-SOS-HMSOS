-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicMarkedFatPresentation

/-! # Rooted counting of actual merged-fat supports

The proof of Lemma 4.12 [`lem:marked-union-envelopes`] counts patterns after merging, rather than their chosen
decompositions. The injection below forgets all reference witnesses and
uses black-anchored decoding to preserve actual physical patterns.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Set Filter Topology
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Rooted connected partial matchings on the physical black-anchored
carrier. No coefficient, constituent or presentation labels are counted. -/
def rootedPeriodicMarkedSupports {n Θ₁ Θ₂ : ℕ+}
    (b : Finset (PeriodicTile n Θ₁ Θ₂) → ℝ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (m : ℕ) :=
  {U : Finset (PeriodicTile n Θ₁ Θ₂) // PeriodicBlackAnchored U ∧ U.card = m ∧
    TorusPatterns.IsLozengeMatching (periodicTilePattern n Θ₁ Θ₂ U) ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ U ∧ b U ≠ 0}

/-- The unrestricted source thin-support count, uniform even on wrapping
supports (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]). The arbitrary filter b can only decrease it. -/
theorem rootedPeriodicMarkedSupports_count {n Θ₁ Θ₂ : ℕ+}
    (b : Finset (PeriodicTile n Θ₁ Θ₂) → ℝ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (m : ℕ) :
    Nat.card (rootedPeriodicMarkedSupports b root m) ≤ 729 ^ m := by
  let f : rootedPeriodicMarkedSupports b root m →
      TorusPatterns.rootedLozengePatterns root m := fun U =>
    ⟨periodicTilePattern n Θ₁ Θ₂ U.val,
      (periodicTilePattern_card_black U.property.1).trans U.property.2.1,
      U.property.2.2.1,
      by rw [periodicTilePattern_support]; exact U.property.2.2.2.1,
      by simpa only [periodicTilePattern_support] using U.property.2.2.2.2.1⟩
  have hf : Function.Injective f := by
    intro U V h
    exact Subtype.ext (periodicTilePattern_injective_black U.property.1 V.property.1
      (congrArg Subtype.val h))
  haveI : Finite (TorusPatterns.rootedLozengePatterns root m) :=
    (Set.toFinite _).to_subtype
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_coe_set_eq] at hc
  exact hc.trans (TorusPatterns.rootedPatternCount_bound m root)

/-- Distinct merged-fat patterns of size m through the root, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The containing reference is existential:
patterns are counted once even if several tilings contain them. -/
def rootedPeriodicMarkedFatSupports {n Θ₁ Θ₂ : ℕ+} (K β : ℝ)
    (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
    (hR : 2 ≤ historyRadius β) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (s m : ℕ) :=
  {U : Finset (PeriodicTile n Θ₁ Θ₂) // PeriodicBlackAnchored U ∧ U.card = m ∧
    root ∈ periodicPatternSupport n Θ₁ Θ₂ U ∧
    ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ U : Set _)).Connected ∧
    (∃ φ : PeriodicFootprintReference n Θ₁ Θ₂,
      (U : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) ∧
    periodicMarkedFatCoefficient K β ρ hR root s U ≠ 0}

/-- Rooted entropy for the actual merged-fat coefficients. The rate and
the radius/systole constant precede all periods, references and roots.
No constituent decomposition is included in the counted carrier. -/
theorem periodicMarkedFatSupports_uniformEntropy (K : ℝ) (hK : 0 ≤ K) :
    ∃ (c : ℝ) (ε : ℝ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+)
        (ρ : Finset (PeriodicTile n Θ₁ Θ₂) → PeriodicFootprintReference n Θ₁ Θ₂)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) (m : ℕ+),
      historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      Finite (rootedPeriodicMarkedFatSupports K β ρ hR root s m) ∧
      (Nat.card (rootedPeriodicMarkedFatSupports K β ρ hR root s m) : ℝ) ≤
        Real.exp (ε β * (m : ℝ)) := by
  obtain ⟨K',c₁,hK',hc₁,hpres⟩ := periodicMarkedFatCoefficient_mem_markedWitnessFamily K hK
  obtain ⟨C,c₂,hC,hc₂,hent⟩ := rootedMarkedWitnesses_uniformEntropy
  refine ⟨min c₁ c₂,markedWitnessUniformRate C c₂ K',lt_min hc₁ hc₂,(hent K' hK').1,?_⟩
  filter_upwards [hpres,(hent K' hK').2] with β hp he
  obtain ⟨hR,hp⟩ := hp
  refine ⟨hR,?_⟩
  intro n Θ₁ Θ₂ ρ root s m hsys
  have hsys₁ : historyRadius β ≤ c₁ * flatTorusSystole n Θ₁ Θ₂ :=
    hsys.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (flatTorusSystole_pos _ _ _).le)
  have hsys₂ : historyRadius β ≤ c₂ * flatTorusSystole n Θ₁ Θ₂ :=
    hsys.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (flatTorusSystole_pos _ _ _).le)
  have hmem (U : rootedPeriodicMarkedFatSupports K β ρ hR root s m) :
      periodicTilePattern n Θ₁ Θ₂ U.val ∈ markedWitnessFamily K' β n Θ₁ Θ₂ := by
    obtain ⟨φ,hφ⟩ := U.property.2.2.2.2.1
    exact hp n Θ₁ Θ₂ φ ρ root s U.val hφ U.property.2.2.2.1 hsys₁ U.property.2.2.2.2.2
  let f : rootedPeriodicMarkedFatSupports K β ρ hR root s m →
      rootedMarkedWitnesses K' β n Θ₁ Θ₂ m root := fun U =>
    ⟨periodicTilePattern n Θ₁ Θ₂ U.val,hmem U,
      (periodicTilePattern_card_black U.property.1).trans U.property.2.1,
      by simpa only [periodicTilePattern_support] using U.property.2.2.1⟩
  have hf : Function.Injective f := by
    intro U V h
    exact Subtype.ext (periodicTilePattern_injective_black U.property.1 V.property.1
      (congrArg Subtype.val h))
  by_cases hsize : historyBudget β ≤ (m : ℝ)
  · obtain ⟨hfinite,hcount⟩ := he n Θ₁ Θ₂ m root hsys₂ hsize
    letI := hfinite
    exact ⟨Finite.of_injective f hf,(Nat.cast_le.mpr (Nat.card_le_card_of_injective f hf)).trans hcount⟩
  · have hempty : IsEmpty (rootedPeriodicMarkedFatSupports K β ρ hR root s m) := by
      refine ⟨fun U => hsize ?_⟩
      have hh := (hmem U).1
      rwa [periodicTilePattern_card_black U.property.1,U.property.2.1] at hh
    letI := hempty
    exact ⟨inferInstance,by simp only [Nat.card_of_isEmpty,Nat.cast_zero]; positivity⟩

end
end TiltedIsing.Impl.RG
end
