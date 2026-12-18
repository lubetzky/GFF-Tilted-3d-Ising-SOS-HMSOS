-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesEnlargedExpansion
public import TiltedIsing.Impl.Lozenge.GeometryMixedPresentation

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section
attribute [local instance] Classical.propDecidable
local instance fatGeometryTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The component footprints remain disjoint after projection to the periodic tile carrier
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). Periodically identified physical faces cannot belong to different components. -/
theorem sosComponentPeriodicTiles_disjoint
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C D : (historyOverlapGraph h).ConnectedComponent) (hne : C ≠ D) :
    Disjoint (sosStackCoverComponentPeriodicTiles h C)
      (sosStackCoverComponentPeriodicTiles h D) := by
  apply Finset.disjoint_left.mpr
  intro q hqC hqD
  obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hqC
  obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hqD
  have hxy := sosStackCoverTileToPeriodicTile_injective (hxq.trans hyq.symm)
  subst y
  obtain ⟨_, r, hr, hrx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, s, hs, hsx⟩ := Finset.mem_filter.mp hy
  obtain ⟨d, hd, hsd⟩ := Set.mem_iUnion₂.mp hs
  have hrs := hrx.trans hsx.symm
  have hrd := (sosGrouping_assignedFootprint_mem_of_orbit_eq h d r s hrs).mpr hsd
  exact Set.disjoint_left.mp (historyFootprint_disjoint h C D hne) hr
    (Set.mem_iUnion₂.mpr ⟨d, hd, hrd⟩)

/-- Each actual base footprint is contained in the prescribed enlarged union. -/
theorem sosEnlargedSummand_base_subset {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hi : sosEnlargedSummandIncluded S h P)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles h C ⊆ P := by
  intro q hq
  have hu : q ∈ sosEnlargedHistoryUnion S h :=
    Set.mem_iUnion.mpr ⟨C, sosEnlargedComponentPattern_contains S h C hq⟩
  rwa [hi.2] at hu

/-- The sum of actual base-footprint sizes is at most the enlarged union size
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]); no multiplicity factor is lost in passing to the quotient. -/
theorem sosEnlargedSummand_base_mass {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hi : sosEnlargedSummandIncluded S h P) :
    (∑ C, ((sosStackCoverComponentPeriodicTiles h C).card : ℝ)) ≤ P.card := by
  have hd : ((Finset.univ : Finset (historyOverlapGraph h).ConnectedComponent) : Set _).PairwiseDisjoint
      (sosStackCoverComponentPeriodicTiles h) := by
    intro C _ D _ hne
    exact sosComponentPeriodicTiles_disjoint h C D hne
  have hc : (∑ C, (sosStackCoverComponentPeriodicTiles h C).card) ≤ P.card := by
    rw [← Finset.card_biUnion hd]
    apply Finset.card_le_card
    intro q hq
    obtain ⟨C, _, hC⟩ := Finset.mem_biUnion.mp hq
    exact sosEnlargedSummand_base_subset S h P hi C hC
  exact_mod_cast hc

/-- Every selected pattern has the connected triangle support of either the base component
or its deterministic witness (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedComponentPattern_connected {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ (sosEnlargedComponentPattern S h C) : Set _)).Connected := by
  by_cases hh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
      sosComponentTotalExcess h C
  · have heq : sosEnlargedComponentPattern S h C = sosStackCoverComponentPeriodicTiles h C := by
      unfold sosEnlargedComponentPattern
      split_ifs
      rfl
    rw [heq]
    exact sosStackCoverComponent_honeycombConnected h C
  · exact (sosEnlargedComponentPattern_isWitness_of_lowExcess S h C (lt_of_not_ge hh)).connected

/-- Connected enlarged overlap gives a connected actual quotient pattern, including wrapping
patterns (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedSummand_pattern_connected {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hi : sosEnlargedSummandIncluded S h P) :
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
  let U : (historyOverlapGraph h).ConnectedComponent →
      Set (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := fun C => (periodicPatternSupport n Θ₁ Θ₂ (sosEnlargedComponentPattern S h C) : Set _)
  have hP : P = Finset.univ.biUnion (sosEnlargedComponentPattern S h) := by
    apply Finset.coe_injective
    simpa only [sosEnlargedHistoryUnion, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true]
      using hi.2.symm
  have hu : (periodicPatternSupport n Θ₁ Θ₂ P : Set _) = ⋃ C, U C := by
    rw [hP, periodicPatternSupport_biUnion]
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, U]
  rw [hu]
  apply carrierUnion_connected_of_edgeUnions (sosEnlargedOverlapGraph S h)
    (honeycombTorus n Θ₁ Θ₂) U hi.1.2
    (fun C => sosEnlargedComponentPattern_connected S h C)
  intro C D hCD
  obtain ⟨q, hq⟩ := hCD.2
  have hq' := Finset.mem_inter.mp hq
  exact SimpleGraph.induce_union_connected
    (sosEnlargedComponentPattern_connected S h C).preconnected
    (sosEnlargedComponentPattern_connected S h D).preconnected
    ⟨q.1, (mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mpr ⟨q, hq'.1, Or.inl rfl⟩,
      (mem_periodicPatternSupport_iff n Θ₁ Θ₂ _ _).mpr ⟨q, hq'.2, Or.inl rfl⟩⟩

/-- A complementary summand contains a low-excess component, whose footprint forces the
strict source threshold `|P| > 2√β` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedFatSummand_low_and_size {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hi : sosEnlargedSummandIncluded S h P)
    (hthin : ¬ sosEnlargedSummandIsThin β h P)
    (hd : historyThinThreshold β < 1) :
    (∃ C, sosComponentTotalExcess h C <
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β) ∧
      2 * Real.sqrt β < (P.card : ℝ) := by
  have hlow : ∃ C, sosComponentTotalExcess h C <
      ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β := by
    by_contra hn
    have hall (C : (historyOverlapGraph h).ConnectedComponent) :
        ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
          sosComponentTotalExcess h C := le_of_not_gt (fun hc => hn ⟨C, hc⟩)
    have hcover : P = Finset.univ.biUnion (sosStackCoverComponentPeriodicTiles h) := by
      apply Finset.coe_injective
      rw [← hi.2]
      ext q
      simp only [sosEnlargedHistoryUnion, sosEnlargedComponentPattern, hall, dif_pos,
        Set.mem_iUnion, Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true]
    have hc : (P.card : ℝ) ≤ sosEnlargedHighExcessFootprintSize β h := by
      have hx := Finset.card_biUnion_le (s := Finset.univ)
        (t := sosStackCoverComponentPeriodicTiles h)
      rw [← hcover] at hx
      simpa only [sosEnlargedHighExcessFootprintSize, hall, if_pos, Nat.cast_sum]
        using (Nat.cast_le (α := ℝ)).mpr hx
    apply hthin
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hd.le).trans hc
  obtain ⟨C, hC⟩ := hlow
  have htwo := sosComponentTotalExcess_ge_two h C
  have hsize := (lt_div_iff₀ (Real.sqrt_pos.mpr S.betaPositive)).mp hC
  have hsub := Finset.card_le_card (sosEnlargedSummand_base_subset S h P hi C)
  have hsub' : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) ≤ P.card := by exact_mod_cast hsub
  exact ⟨⟨C, hC⟩, lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right htwo (Real.sqrt_nonneg β)) (hsize.trans_le hsub')⟩

end
end TiltedIsing.Impl.Sos
end
