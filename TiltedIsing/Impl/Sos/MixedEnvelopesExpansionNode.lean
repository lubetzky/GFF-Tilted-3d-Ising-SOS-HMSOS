-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesHistoryAtoms
public import TiltedIsing.Impl.Sos.MixedEnvelopesGasSum

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance expansionNodeTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance expansionNodeAtomEq {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} : DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Selected patterns of actual atoms are nonempty. -/
theorem sosBaseAtomPattern_nonempty {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (a : SosEnlargedBaseAtom φ hφ) : (sosBaseAtomPattern (φ := φ) (hφ := hφ) S a).Nonempty :=
  (sosBaseAtomFootprint_nonempty a).mono (sosEnlargedComponentPattern_contains S a.1 _)

/-- The actual connected summand test is preserved by the history-to-atom equivalence. -/
theorem sosEnlargedSummandIncluded_iff_atoms {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedSummandIncluded S h P ↔
      (sosHistory_baseAtomEquiv h).1.Nonempty ∧
      ((EnlargedGas.overlapGraph (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)).induce
        ((sosHistory_baseAtomEquiv h).1 : Set (SosEnlargedBaseAtom φ hφ))).Connected ∧
      EnlargedGas.mixedFamilyPattern (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) (sosHistory_baseAtomEquiv h).1 = P := by
  have hn : Nonempty (historyOverlapGraph h).ConnectedComponent ↔
      (sosHistory_baseAtomEquiv h).1.Nonempty := by
    constructor
    · rintro ⟨C⟩
      exact ⟨(sosHistory_baseAtomIndexEquiv h C).1, (sosHistory_baseAtomIndexEquiv h C).2⟩
    · rintro ⟨a, ha⟩
      exact ⟨(sosHistory_baseAtomIndexEquiv h).symm ⟨a, ha⟩⟩
  have hc := (sosHistory_baseAtomGraphIso S h).connected_iff
  have hu : sosEnlargedHistoryUnion S h = (P : Set _) ↔
      EnlargedGas.mixedFamilyPattern (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) (sosHistory_baseAtomEquiv h).1 = P := by
    rw [← sosHistory_baseAtomEquiv_union S h]
    exact Finset.coe_inj
  change (Nonempty _ ∧ _) ∧ _ ↔ _
  rw [hn, hc, hu]
  exact and_assoc

/-- The enlarged coefficient sums exactly the compatible connected atom families, with every
internal source history retained once (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosEnlargedCoefficients_eq_atomCoefficient {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      EnlargedGas.coefficient (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)
        (fun a => ENNReal.ofReal (Real.exp (-β * a.1.excess))) P := by
  rw [EnlargedGas.coefficient_eq_compatible_tsum]
  rw [← (sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)).tsum_eq]
  unfold sosEnlargedCoefficients
  apply tsum_congr
  intro h
  have hh := sosEnlargedSummandIncluded_iff_atoms S h P
  unfold sosEnlargedSummandIncluded at hh
  by_cases hi : SosEnlargedGraphConnected (sosEnlargedOverlapGraph S h) ∧
      sosEnlargedHistoryUnion S h = (P : Set _)
  · rw [if_pos hi, if_pos (hh.mp hi)]
    exact sosHistory_baseAtomEquiv_weight β h
  · rw [if_neg hi, if_neg (fun hF => hi (hh.mpr hF))]

/-- Every selected pattern consists of actual lozenges of the fixed periodic reference. -/
theorem sosEnlargedComponentPattern_subset_reference {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (C : (historyOverlapGraph h).ConnectedComponent) :
    (sosEnlargedComponentPattern S h C : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 := by
  by_cases hh : ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
      sosComponentTotalExcess h C
  · have heq : sosEnlargedComponentPattern S h C = sosStackCoverComponentPeriodicTiles h C := by
      unfold sosEnlargedComponentPattern
      split_ifs
      rfl
    intro q hq
    rw [heq] at hq
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hq
    rw [← sosStackCoverTileToPeriodicTile_range (hφ := hφ)]
    exact ⟨x, rfl⟩
  · exact (sosEnlargedComponentPattern_isWitness_of_lowExcess S h C (lt_of_not_ge hh)).in_tiling

/-- Unsupported pattern values vanish as a consequence of the actual coefficient sum,
rather than by an artificial branch in the coefficient's definition. -/
theorem sosEnlargedCoefficients_eq_zero_of_not_subset {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : ¬ (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P = 0 := by
  unfold sosEnlargedCoefficients
  apply ENNReal.tsum_eq_zero.mpr
  intro h
  apply if_neg
  intro hi
  apply hP
  intro q hq
  have hq' : q ∈ sosEnlargedHistoryUnion S h := by
    rw [hi.2]
    exact hq
  obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hq'
  exact sosEnlargedComponentPattern_subset_reference S h C hC

/-- The explicit source regrouping map: first take canonical base atoms, then their enlarged
overlap components and their actual union-pattern labels. -/
def sosHistoryEnlargedEquiv {β : ℝ} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    twoStepHistory n Θ₁ Θ₂ φ hφ ≃
      EnlargedGas.PatternDecoration (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) :=
  sosHistory_baseAtomEquiv.trans (EnlargedGas.gasEquiv (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)
    (sosBaseAtomPattern_nonempty S) (fun a => sosEnlargedComponentPattern_contains S a.1 _))

/-- Exact enlarged-history expansion, with the unique canonical decomposition and its
independent insertion inverse (`prop:sos-mixed-envelopes#enlarged-expansion`, the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_enlargedExpansion_node {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    Function.Bijective (sosHistoryEnlargedEquiv (φ := φ) (hφ := hφ) S) ∧
    (∀ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      EnlargedGas.patternDecorationBlocks (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)
        (sosHistoryEnlargedEquiv S h) =
        EnlargedGas.mixedComponents (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) (sosHistory_baseAtomEquiv h).1) ∧
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) =
      ∑' G : EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂),
        ∏ P ∈ G.1, sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P := by
  refine ⟨(sosHistoryEnlargedEquiv S).bijective, ?_, ?_⟩
  · intro h
    exact EnlargedGas.gasEquiv_blocks _ _ _ _ _
  · calc
      _ = ∑' F : {F : Finset (SosEnlargedBaseAtom φ hφ) //
            EnlargedGas.Compatible (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) F},
          ∏ a ∈ F.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) := by
        rw [← (sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)).tsum_eq]
        exact tsum_congr (sosHistory_baseAtomEquiv_weight β)
      _ = ∑' G : EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂),
          ∏ P ∈ G.1, EnlargedGas.coefficient (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)
            (fun a => ENNReal.ofReal (Real.exp (-β * a.1.excess))) P :=
        EnlargedGas.gasSum_eq_patternSum _ _ (sosBaseAtomPattern_nonempty S)
          (fun a => sosEnlargedComponentPattern_contains S a.1 _) _
      _ = _ := by simp_rw [sosEnlargedCoefficients_eq_atomCoefficient]

end
end TiltedIsing.Impl.Sos
end

/-!
## `prop:sos-mixed-envelopes#enlarged-expansion`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_enlargedExpansion_node {β : ℝ}
 (S: SosEnlargedCoefficientScales n Θ₁ Θ₂ β):
 Function.Bijective (sosHistoryEnlargedEquiv (φ := φ) (hφ := hφ) S) ∧
 (∀ h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 EnlargedGas.patternDecorationBlocks (sosBaseAtomFootprint (φ := φ) (hφ := hφ)) (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)
 (sosHistoryEnlargedEquiv S h) =
 EnlargedGas.mixedComponents (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) (sosHistory_baseAtomEquiv h).1) ∧
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) =
 ∑' G: EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂),
 ∏ P ∈ G.1, sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P
```

* Fixed source reference: the implicit `n Θ₁ Θ₂`, `φ` and `hφ` are the periodic history
 carrier and monotone reference.
* Fixed source geometry: `S` is the typed enlarged-coefficient scale regime. No ingredient
 of the proof is added as a hypothesis.
* Every base history (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the universal clause quantifies over the actual
 `twoStepHistory n Θ₁ Θ₂ φ hφ`, with its actual outer and carried inner defect states.
* Unique decomposition and converse insertion (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the first conjunct is
 bijectivity of the explicit `sosHistoryEnlargedEquiv S`. Its forward map first takes the
 canonical isolated base components, then their enlarged overlap components. Its inverse
 unions the independent atom blocks and uses the proved actual history insertion inverse.
* Source grouping rule (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the second conjunct identifies the retained blocks
 exactly with `mixedComponents` of the selected-pattern overlap graph.
 `sosHistory_baseAtomGraphIso` identifies that graph with `sosEnlargedOverlapGraph S h`.
* Preservation of Q(C) under isolation (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]):
 `sosEnlargedComponentPattern_isolation` preserves the base footprint, allocated excess,
 all normal-and-slot incidence patterns, chosen stack pieces, retained rows and remainder.
 Repeated source atoms or host histories are not extra labels in the carriers.
* Independent insertion (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `Q(C) ⊇ P_C` is proved by
 `sosEnlargedComponentPattern_contains`; disjoint selected patterns imply disjoint base
 footprints. `sosGrouping_atomEquiv` invokes the source insertion/deletion equivalence.
* Exact expansion with the actual enlarged coefficients (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the final conjunct
 is the history partition sum equal to the disjoint-pattern collection sum of products of
 `sosEnlargedCoefficients S P`. `sosEnlargedCoefficients_eq_atomCoefficient` proves that
 every coefficient already sums its actual compatible connected atom families.
* Weight factorization: `sosHistory_baseAtomEquiv_weight` and `EnlargedGas.gasEquiv_weight`
 preserve the actual `exp(-β * h.excess)` weight. No finiteness or summability assumption
 is used: ENNReal sums preserve exact identities before the a priori bound is applied.
* The pattern carrier records black-triangle/orientation tile codes. On the fixed reference,
 lozenge disjointness is the source triangle-disjointness; coefficients of patterns that do
 not occur in the reference vanish by their actual history-sum definition. The empty-pattern
 fiber is empty because its atom family must be nonempty with nonempty selected patterns.

## Grouping

This proof uses `sosPositiveGrouping_equiv`, with inverse `sosGrouping_assemble`, and the
proved identities `sosGrouping_decompose_assemble` and `sosGrouping_assemble_historySet`.
Those identities recover the exact prescribed atom states after double rebasing. It does
not infer identification of components from the weaker existential insertion conclusion
of `sosCarriedComponents`. The needed identifications were proved in the earlier owned
`PositiveGroupingNode*` modules, especially `sosGrouping_insertedRestriction_eq` and
`sosGrouping_insertedComponent_quotientFootprint`.
-/
