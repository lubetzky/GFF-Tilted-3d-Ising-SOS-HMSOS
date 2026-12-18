-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.CompleteHistory

/-! # Symmetric difference of a complete interface history

`prop:interface-perturbed-history-budget#symmetric-difference-bound`,
the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]. All face counts are physical orbit counts. Forgetting
the occupied-side label gives the unoriented version of the same estimate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped symmDiff

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- A complete history removes only reference faces in its old footprints
(the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]). This includes orientation reversals. -/
theorem CompleteInterfaceHistory.removedFaces_subset
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : X.FootprintsIn W) :
    interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ X.interface ⊆ W := by
  rintro q ⟨⟨r, hr, rfl⟩, hn⟩
  have hnr : r ∉ orientedReferenceFaces X.interface := fun hi => hn ⟨r, hi, rfl⟩
  by_cases hS : r ∈ orientedReferenceFaces X.lower.finalSurface
  · have hremove : r ∈ orientedReferenceFaces X.lower.finalSurface \
        orientedReferenceFaces (combineAxisDefectFamily n Θ₁ Θ₂ 2
          X.lower.finalSurface X.verticalDefects X.verticalSeparated) := by
      rw [← X.interfaceIsPatch]
      exact ⟨hS, hnr⟩
    obtain ⟨d, hd, hdr⟩ := combineAxisDefectFamily_removed_face
      X.verticalDefects X.verticalSeparated r hremove
    have hf := axisDefectRemovedFaces_subset d hdr
    apply X.assignedFootprint_subset W hW (Sum.inr ⟨d, hd⟩)
    exact ⟨r, ⟨hr, hf.2⟩, rfl⟩
  · obtain ⟨d, hd⟩ := history_removed_face_mem_assigned X.lower r ⟨hr, hS⟩
    apply X.assignedFootprint_subset W hW
      (Sum.inl ((historyOverlapGraph X.lower).connectedComponentMk d))
    exact ⟨r, Set.mem_iUnion₂.mpr ⟨d,
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, hd⟩, rfl⟩

/-- Finite-set counting identity used in the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]. The additive
form is valid even when the area difference is negative. -/
theorem symmetricDifference_ncard_bound {α : Type*} (A B W : Set α)
    (hA : A.Finite) (hB : B.Finite) (hW : W.Finite) (hr : A \ B ⊆ W) :
    (B ∆ A).ncard + A.ncard ≤ 2 * W.ncard + B.ncard := by
  have hc := Set.ncard_le_ncard hr hW
  have hpA := Set.ncard_inter_add_ncard_sdiff_eq_ncard A B hA
  have hpB := Set.ncard_inter_add_ncard_sdiff_eq_ncard B A hB
  rw [Set.inter_comm B A] at hpB
  have hd : Disjoint (B \ A) (A \ B) := by
    exact Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.1)
  rw [Set.symmDiff_def, Set.ncard_union_eq hd hB.sdiff hA.sdiff]
  omega

/-- Forgetting labels cannot increase the symmetric difference. -/
theorem image_symmetricDifference_subset {α β : Type*} (f : α → β) (A B : Set α) :
    (f '' A) ∆ (f '' B) ⊆ f '' (A ∆ B) := by
  rintro y (hy | hy)
  · obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, Or.inl ⟨hx, fun hb => hy.2 ⟨x, hb, rfl⟩⟩, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hy.1
    exact ⟨x, Or.inr ⟨hx, fun ha => hy.2 ⟨x, ha, rfl⟩⟩, rfl⟩

/-- `prop:interface-perturbed-history-budget#symmetric-difference-bound`,
the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]. The only hypothesis is that the old footprints of the
actual three-stage history lie in the finite reference patch. The last
two clauses forget the occupied-side label on physical face orbits. -/
theorem interfaceHistory_symmetricDifferenceBound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : X.FootprintsIn (W : Set _)) :
    interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ X.interface ⊆ (W : Set _) ∧
    ((interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) ≤ 2 * W.card + X.excess ∧
    Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ X.interface ⊆
        Prod.fst '' (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) ∧
    (((Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ X.interface) ∆
      (Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ φ.1)).ncard : ℝ) ≤
        2 * W.card + X.excess := by
  obtain ⟨M, hM⟩ := φ.property
  obtain ⟨N, hN, _⟩ := X.interfaceAdmissible
  obtain ⟨hA, hAc⟩ := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ M φ.1 hM
  obtain ⟨hB, hBc⟩ := interfaceQuotientFaces_finite_area n Θ₁ Θ₂ N X.interface hN
  have hr := X.removedFaces_subset (W : Set _) hW
  have hc := symmetricDifference_ncard_bound _ _ (W : Set _) hA hB (hA.subset hWφ) hr
  rw [hAc, hBc] at hc
  simp only [Set.ncard_coe_finset] at hc
  have hcR : ((interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) +
      TiltedIsing.isingEnergy n φ.1 ≤ 2 * W.card +
        TiltedIsing.isingEnergy n X.interface := by exact_mod_cast hc
  have hb : ((interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) ≤ 2 * W.card + X.excess := by
    unfold CompleteInterfaceHistory.excess
    linarith
  refine ⟨hr, hb, ?_, ?_⟩
  · rintro q ⟨⟨r, hrA, rfl⟩, hnB⟩
    exact ⟨r, hr ⟨hrA, fun hrB => hnB ⟨r, hrB, rfl⟩⟩, rfl⟩
  · have hfin : (interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
        interfaceQuotientFaces n Θ₁ Θ₂ φ.1).Finite := hB.union hA |>.subset (by
      intro q hq
      rcases hq with hq | hq
      · exact Or.inl hq.1
      · exact Or.inr hq.1)
    have hsub := image_symmetricDifference_subset Prod.fst
      (interfaceQuotientFaces n Θ₁ Θ₂ X.interface)
      (interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    have hn := (Set.ncard_le_ncard hsub (hfin.image Prod.fst)).trans
      (Set.ncard_image_le hfin)
    exact (show (((Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ X.interface) ∆
      (Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ φ.1)).ncard : ℝ) ≤
      (interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
        interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard by exact_mod_cast hn).trans hb

end TiltedIsing.Impl.Interface

/-!
## `prop:interface-perturbed-history-budget#symmetric-difference-bound`

```lean
theorem interfaceHistory_symmetricDifferenceBound
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWφ : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hW : X.FootprintsIn (W : Set _)) :
    interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      interfaceQuotientFaces n Θ₁ Θ₂ X.interface ⊆ (W : Set _) ∧
    ((interfaceQuotientFaces n Θ₁ Θ₂ X.interface ∆
      interfaceQuotientFaces n Θ₁ Θ₂ φ.1).ncard : ℝ) ≤ 2 * W.card + X.excess ∧
    Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ φ.1 \
      Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ X.interface ⊆
        Prod.fst '' (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) ∧
    (((Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ X.interface) ∆
      (Prod.fst '' interfaceQuotientFaces n Θ₁ Θ₂ φ.1)).ncard : ℝ) ≤
        2 * W.card + X.excess
```

* Prescribed physical periods and monotone reference: implicit `n Θ₁ Θ₂ φ hφ`.
* For every actual complete three-stage history: `X`; its lower and vertical states use the unordered defect carriers, and its reconstructed interface retains the actual no-bubble and inverse-step conditions.
* Finite reference-plaquette patch: `W hWφ`; reference membership is the source typing condition, not an activity or geometric estimate.
* Old footprints in W: exactly `hW`; `FootprintsIn` tests the physical-orbit image of each base-component union footprint. No activity, locality or area estimate is assumed.
* Removed reference faces lie in W: the first conjunct.
* Oriented symmetric difference at most 2|W|+E(X): the second conjunct. `X.excess` is the actual area difference, equal to the sum of the three stage excesses by `CompleteInterfaceHistory.excess_eq_stages`.
* Unoriented removed-face containment: the third conjunct, with `Prod.fst` forgetting only the occupied-side label.
* Unoriented symmetric-difference bound with the same right side: the fourth conjunct. Forgetting labels can reduce the symmetric difference; equality is not asserted.
* Constant scope: no existential constants; the source coefficient 2 is literal. Supports may wrap and transitions have no imposed finite vertical range.

```text
'TiltedIsing.Impl.Interface.interfaceHistory_symmetricDifferenceBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
```
-/
