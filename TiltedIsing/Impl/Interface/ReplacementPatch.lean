-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier

/-! # The geometric replacement patch

See the proof of Proposition 3.25 [`prop:interface-positive-budget`]. These are the geometric parts of
`prop:interface-positive-budget#replacement-patch-bound`; the activity
and lower-history summation are separate obligations.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos

/-- The replacement patch on physical oriented plaquette orbits,
`W^S = (W ∩ S) ∪ (S \ φ)` (the proof of Proposition 3.25 [`prop:interface-positive-budget`]). -/
def interfaceReplacementPatch (n Θ₁ Θ₂ : ℕ+) (S φ : Cube → Bool)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) :=
  (W ∩ interfaceQuotientFaces n Θ₁ Θ₂ S) ∪
    (interfaceQuotientFaces n Θ₁ Θ₂ S \ interfaceQuotientFaces n Θ₁ Θ₂ φ)

/-- The finite-set identity underlying the proof of Proposition 3.25 [`prop:interface-positive-budget`]. The additive
form avoids truncated natural-number subtraction. -/
theorem replacementPatch_ncard_add {α : Type*} (A B W : Set α)
    (hA : A.Finite) (hB : B.Finite) (hW : W ⊆ A) (hr : A \ B ⊆ W) :
    ((W ∩ B) ∪ (B \ A)).ncard + A.ncard = W.ncard + B.ncard := by
  have hWf := hA.subset hW
  have he : W \ B = A \ B := by
    ext x
    exact ⟨fun h => ⟨hW h.1, h.2⟩, fun h => ⟨hr h, h.2⟩⟩
  have hdis : Disjoint (W ∩ B) (B \ A) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy.2 (hW hx.1)
  rw [Set.ncard_union_eq hdis (hWf.inter_of_left B) hB.sdiff]
  have hpW := Set.ncard_inter_add_ncard_sdiff_eq_ncard W B hWf
  have hpA := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  have hpB := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  rw [he] at hpW
  rw [Set.inter_comm B A] at hpB
  omega

/-- Lower-history removed-face containment descends to physical orbits;
no choice of a lift changes membership in the intermediate surface. -/
theorem history_removed_orbits_subset
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : ∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ W) :
    interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ h.finalSurface ⊆ W := by
  rintro q ⟨⟨r, hr, rfl⟩, hnot⟩
  have hrnot : r ∉ orientedReferenceFaces h.finalSurface := by
    intro hs
    exact hnot ⟨r, hs, rfl⟩
  obtain ⟨d, hd⟩ := history_removed_face_mem_assigned h r ⟨hr, hrnot⟩
  apply hW ((historyOverlapGraph h).connectedComponentMk d)
  refine ⟨r, Set.mem_iUnion₂.mpr ⟨d, ?_, hd⟩, rfl⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

/-- For an actual lower history the finite replacement patch has exactly
`|W| + E₁ + E₂` plaquettes, as in the proof of Proposition 3.25 [`prop:interface-positive-budget`]. This is the geometric
clause, not the full replacement-patch budget node. -/
theorem interfaceHistoryReplacementPatch_finite_card
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : ∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ W) :
    (interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).Finite ∧
      ((interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).ncard : ℝ) =
        W.ncard + h.excess := by
  obtain ⟨M, hM⟩ := φ.2
  obtain ⟨N, hN⟩ := h.finalPeriodic
  obtain ⟨hA, hAc⟩ := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ M φ.1 hM
  obtain ⟨hB, hBc⟩ := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ N h.finalSurface hN
  refine ⟨hB.subset (by
    intro x hx
    rcases hx with hx | hx
    · exact hx.2
    · exact hx.1), ?_⟩
  have hc := replacementPatch_ncard_add _ _ W hA hB hWφ
    (history_removed_orbits_subset h W hW)
  change (interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).ncard +
    (interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard =
    W.ncard + (interfaceQuotientFaces n Θ₁ Θ₂ h.finalSurface).ncard at hc
  rw [hAc, hBc] at hc
  have hcR : ((interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).ncard : ℝ) +
      TiltedIsing.isingEnergy n φ.1 =
        W.ncard + TiltedIsing.isingEnergy n h.finalSurface := by exact_mod_cast hc
  dsimp [twoStepHistory.excess]
  linarith

/-- The source's one-way footprint restriction on the final reference
implies containment in the replacement patch, on actual physical orbits
(the proof of Proposition 3.25 [`prop:interface-positive-budget`]). Periodicity makes common-face membership independent
of the representative of the orbit. -/
theorem thirdStage_orbitFootprint_subset_replacementPatch
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (S φ : Cube → Bool)
    (hφ : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Set (TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      thirdStageFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂) φ D ⊆ W) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      thirdStageFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂) S D ⊆
        interfaceReplacementPatch n Θ₁ Θ₂ S φ W := by
  rintro q ⟨r, hr, rfl⟩
  have hS : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r ∈
      interfaceQuotientFaces n Θ₁ Θ₂ S := ⟨r, hr.1, rfl⟩
  by_cases hp : r ∈ orientedReferenceFaces φ
  · exact Or.inl ⟨hW ⟨r, ⟨hp, hr.2⟩, rfl⟩, hS⟩
  · exact Or.inr ⟨hS, fun he => hp
      ((mem_interfaceQuotientFaces_iff n Θ₁ Θ₂ M φ hφ r).mp he)⟩

end TiltedIsing.Impl.Interface

/-!
## Statements for the geometric clauses

These helpers complete geometric clauses of
`prop:interface-positive-budget#replacement-patch-bound`. Neither is
claimed as the full graph node, which also includes activity summation.

### interfaceHistoryReplacementPatch_finite_card

```lean
theorem interfaceHistoryReplacementPatch_finite_card
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : W ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : ∀ C : (historyOverlapGraph h).ConnectedComponent,
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
        historyFootprint h C ⊆ W) :
    (interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).Finite ∧
      ((interfaceReplacementPatch n Θ₁ Θ₂ h.finalSurface φ.1 W).ncard : ℝ) =
        W.ncard + h.excess
```

* Source lower history: `h`, with implicit `n Θ₁ Θ₂ φ hφ`.
* Finite reference-plaquette patch: `W hWφ`. Its finiteness follows from
  reference containment, so no finiteness proof ingredient is assumed.
* All lower footprints lie in `W`: exactly `hW`, on physical orbits.
* Replacement patch: `interfaceReplacementPatch`, with the exact union
  from the proof of Proposition 3.25 [`prop:interface-positive-budget`]; occupied-side labels are retained.
* Its size is `|W| + E₁₂`: the second conclusion, with the `twoStepHistory.excess`; finiteness is the first conclusion.
* No constants or extra activity/area hypotheses occur.

### thirdStage_orbitFootprint_subset_replacementPatch

```lean
theorem thirdStage_orbitFootprint_subset_replacementPatch
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (S φ : Cube → Bool)
    (hφ : φ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Set (TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      thirdStageFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂) φ D ⊆ W) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      thirdStageFootprint (tiltedTorusQuotientCarrier n Θ₁ Θ₂) S D ⊆
        interfaceReplacementPatch n Θ₁ Θ₂ S φ W
```

* Source references and periods: `n Θ₁ Θ₂ M S φ hφ`.
* Third-stage support: `D`; the assertion holds for every support,
  including wrapped and whole-torus supports.
* Assigned footprint on the final reference lies in `W`: exactly `hW`.
* Natural footprint on `S` lies in the replacement patch: the conclusion.
* `M hφ` records periodicity with the source prescribed ends. It is not
  a condition on the defect's vertical transition range. The proof uses
  periodicity only to identify membership of common face orbits.
* No activity or connectedness proof premise is added.
-/
