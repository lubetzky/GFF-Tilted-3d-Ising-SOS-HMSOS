-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesFatGeometry
public import TiltedIsing.Impl.Sos.SosMarkedInputFixedClassAssembly

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance fixedFatClassesTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance fixedFatClassesVertexEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

private theorem real_card_biUnion_le {α ι : Type*} [Fintype ι] [DecidableEq α]
    (E : ι → Finset α) : ((Finset.univ.biUnion E).card : ℝ) ≤ ∑ j, ((E j).card : ℝ) := by
  exact_mod_cast Finset.card_biUnion_le (s := Finset.univ) (t := E)

/-- Unite the six fixed witness classes of all low-excess history components. The high-excess
footprints enter only the remainder. Disjoint base footprints give total mass at most `|P|`,
including on the quotient (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedFatSummand_sixClasses_fixedLabels
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hi : sosEnlargedSummandIncluded S h P)
    (ht : ¬ sosEnlargedSummandIsThin β h P)
    (hsys : 2 < flatTorusSystole n Θ₁ Θ₂)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hroot : root ∈ periodicPatternSupport n Θ₁ Θ₂ P) :
    ∃ p : PeriodicSixUnionPresentation n Θ₁ Θ₂ (historyRadius β)
      (historyThinThreshold β + sosWitnessTorusRadiusConstant * historyLength β / Real.sqrt β)
      (sosWitnessTorusRadiusConstant * historyRadius β ^ 2 / historyLength β) P.card root,
      p.tiles = periodicTilePattern n Θ₁ Θ₂ P ∧
      p.orientations = (fun j => (sixTubeClassPair j).2) := by
  let T := sosStackCoverComponentPeriodicTiles h
  let Q := sosEnlargedComponentPattern S h
  let low := fun j => sosComponentTotalExcess h j < ((T j).card : ℝ) / Real.sqrt β
  have hC := sosWitnessTorusConstantProperties.1
  have hR : 0 < historyRadius β := lt_of_lt_of_le (by norm_num) S.radiusLower
  have hL : 0 < historyLength β := (mul_pos hC (sq_pos_of_pos hR)).trans_le S.lengthBound
  have hB : 0 < Real.sqrt β := Real.sqrt_pos.mpr S.betaPositive
  have hhigh j (hj : ¬ low j) : Q j = T j := by
    unfold Q sosEnlargedComponentPattern
    split_ifs <;> simp_all [low, T]
  have hTφ j : (T j : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
    intro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    rw [← sosStackCoverTileToPeriodicTile_range (hφ := hφ)]
    exact ⟨s, rfl⟩
  have hP : P = Finset.univ.biUnion Q := by
    apply Finset.coe_injective
    simpa only [Q, sosEnlargedHistoryUnion, Finset.coe_biUnion, Finset.coe_univ,
      Set.mem_univ, Set.iUnion_true] using hi.2.symm
  have hgood : (∑ j, if low j then (0 : ℝ) else ((T j).card : ℝ)) ≤
      historyThinThreshold β * P.card := by
    have hh : (∑ j, if low j then (0 : ℝ) else ((T j).card : ℝ)) =
        sosEnlargedHighExcessFootprintSize β h := by
      unfold sosEnlargedHighExcessFootprintSize
      apply Finset.sum_congr rfl
      intro j _
      change (if low j then (0 : ℝ) else ((T j).card : ℝ)) =
        (if ((T j).card : ℝ) / Real.sqrt β ≤ sosComponentTotalExcess h j then ((T j).card : ℝ) else 0)
      dsimp only [low]
      split_ifs <;> first | rfl | linarith
    rw [hh]
    exact le_of_lt (not_le.mp ht)
  let F := physicalFootprintReference φ hφ
  exact sosSixClasses_of_stackCovers_fixedLabels (surfacePlaquetteImage φ.1)
    (monotoneSurface_isPerfectMatching φ.1 F.monotone F.ends).2 F.matching F.matching_agreement
    sosWitnessTorusRadiusConstant sosWitnessTorusSystoleConstant (historyRadius β)
    (historyLength β) (Real.sqrt β) (historyThinThreshold β) hC hL hB T Q
    (sosStackCoverComponentPeriodicPieces h) low
    (fun j hj => sosEnlargedComponentPattern_isWitness_of_lowExcess S h j hj)
    hhigh hTφ P hP (sosEnlargedSummand_pattern_connected S h P hi)
    (sosEnlargedSummand_base_mass S h P hi) hgood hsys root hroot

end
end TiltedIsing.Impl.Sos
end
