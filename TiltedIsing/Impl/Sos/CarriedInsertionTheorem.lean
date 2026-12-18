-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CarriedInsertionFamily

/-! # Insertion of independent carried components

This module constructs the common two-step history from a finite family of independently
admissible components and proves exact additivity of its total excess
(§3.2.1 [`sec:sos-histories`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Every rebased inner defect remains an SOS input over the combined intermediate. -/
theorem sosIndependentRebasedInnerDefect_isSosInput
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj))
    (g : SosIndependentInnerIndex I X) :
    IsSosInputSurface
      (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos g).configuration := by
  change AntitoneIn 2
    (rebaseAxisDefectPatch {g.2.val}
      (by
        intro a ha b hb hab q hq r hr
        have ha' : a = g.2.val := Finset.mem_singleton.mp ha
        have hb' : b = g.2.val := Finset.mem_singleton.mp hb
        subst a
        subst b
        exact (hab rfl).elim)
      (sosIndependentIntermediate I X hdisj))
  exact sosRebasedInner_antitoneIn2 g.2.val
    ((twoStepHistory_perDefectAdmissible
      (sosIndependentHistoryComponentHistory (X g.1.val))).2 g.2.val g.2.property)
    hHmsos
    (sosIndependentIntermediate_eq_on_componentInnerNeighborhood I X hdisj
      g.1.val g.1.property g.2)

/-- The combined outer and rebased inner patches form an admissible history. -/
noncomputable def sosIndependentInsertedHistory
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    twoStepHistory n Θ₁ Θ₂ φ hφ := by
  classical
  let F := sosIndependentOuterFamily I X
  let hF := sosIndependentOuterFamily_separated I X hdisj
  let H := sosIndependentIntermediate I X hdisj
  have houter := sosIndependentOuterFamily_intermediate I X hdisj
  dsimp only at houter
  let hHperiodic := Classical.choose houter
  have houterSpec := Classical.choose_spec houter
  let hHmsos := houterSpec.1
  let hHTetris := houterSpec.2.1
  let K := sosIndependentRebasedInnerFamily I X hdisj hHperiodic hHmsos
  let hK := sosIndependentRebasedInnerFamily_separated I X hdisj hHperiodic hHmsos
  let S := combineAxisDefectFamily n Θ₁ Θ₂ 1 H K hK
  have hSperiodic : ∃ M : ℕ, S ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
    let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨H, hHperiodic⟩
    have hperiodic := rebaseAxisDefectPatch_periodic K hK τ
    have hpatch : rebaseAxisDefectPatch K hK H = S := by
      funext c
      exact rebaseAxisDefectPatch_eq_of_reference_eq K hK H c rfl
    rw [← hpatch]
    exact hperiodic
  have houter : ∀ d ∈ F, IsHMSOSSurface d.configuration := by
    intro d hd
    exact sosIndependentOuterFamily_localHmsos I X d hd
  have hinner : ∀ d ∈ K, IsSosInputSurface d.configuration := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
    exact sosIndependentRebasedInnerDefect_isSosInput I X hdisj hHperiodic hHmsos g
  have hiff := twoStepHistory_perDefectAdmissibility_iff φ hφ F hF H hHperiodic
    (by rfl) K hK S (by rfl)
  have hSos : IsSosInputSurface S := (hiff.2 ⟨houter, hinner⟩).2
  have hinnerNonempty : ∀ d ∈ K, d.support.Nonempty := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
    exact (sosIndependentHistoryComponentHistory (X g.1.val)).innerSupportsNonempty
      g.2.val g.2.property
  have hHfix : tetris 1 H = H := by
    exact tetris_eq_self_of_antitone 1 H
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ hHperiodic.choose H
        hHperiodic.choose_spec 1)
      (carriedHmsos_antitoneIn1 H hHmsos)
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨H, hHperiodic⟩
  have hSTetris : tetris 1 S = H := by
    have h := combineAxisDefectFamily_tetrisImage 1 τ K hK hHfix (by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
      exact (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos g).tetrisImage)
    simpa [S, τ, H] using h
  refine
    { outerDefects := F
      outerSupportsNonempty := ?_
      outerSeparated := hF
      intermediate := H
      intermediatePeriodic := ?_
      intermediateHmsos := ?_
      intermediateIsPatch := ?_
      outerTetris := ?_
      innerDefects := K
      innerSupportsNonempty := hinnerNonempty
      innerSeparated := hK
      finalSurface := S
      finalPeriodic := hSperiodic
      finalSos := hSos
      finalIsPatch := rfl
      innerTetris := hSTetris }
  · intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨i, hi, hdi⟩
    exact (sosIndependentHistoryComponentHistory (X i)).outerSupportsNonempty d hdi
  · simpa [H, sosIndependentIntermediate, F, hF] using hHperiodic
  · simpa [H, sosIndependentIntermediate, F, hF] using hHmsos
  · rfl
  · simpa [H, sosIndependentIntermediate] using hHTetris

/-- **Statement — the proof of Lemma 3.16 [`lem:sos-carried-components`]** (§3.2.1 [`sec:sos-histories`]).

Lean statement:

```lean
theorem sosCarriedInsertion
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      h = sosIndependentInsertedHistory I X hdisj ∧
      h.outerDefects = sosIndependentOuterFamily I X ∧
      h.intermediate = sosIndependentIntermediate I X hdisj ∧
      HEq h.innerDefects
        (sosIndependentRebasedInnerFamily I X hdisj
          (sosIndependentInsertedHistory I X hdisj).intermediatePeriodic
          (sosIndependentInsertedHistory I X hdisj).intermediateHmsos) ∧
      h.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1
        h.intermediate h.innerDefects h.innerSeparated ∧
      twoStepHistory.excess h = ∑ i ∈ I,
        (sosIndependentHistoryComponentHistory (X i)).excess
```

* Source hypothesis, independently admissible components: `X` has type `ι → SosIndependentHistoryComponent ...`.
* Source quantifier, every finite such collection: `I : Finset ι` indexes the components.
* Source hypothesis, pairwise disjoint reference footprints: `hdisj`.
* Source conclusion, an admissible combined two-step history: `h`, identified with the canonical
  construction `sosIndependentInsertedHistory I X hdisj`.
* Source conclusion, the outer family is the union of component outer families:
  `h.outerDefects = sosIndependentOuterFamily I X`.
* Source conclusion, the intermediate is the joint outer insertion:
  `h.intermediate = sosIndependentIntermediate I X hdisj`.
* Source conclusion, the inner family is the rebased union: the HEq identifies it with
  `sosIndependentRebasedInnerFamily` over the intermediate periodicity and HMSOS witnesses stored
  by `sosIndependentInsertedHistory`.
* Source conclusion, the final surface is the combined rebased inner family:
  `h.finalSurface = combineAxisDefectFamily ...`.
* Source conclusion, total excess additivity: the equality between `h.excess` and the displayed
  component sum.
- Constants and extra premises: none.
-/
theorem sosCarriedInsertion
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    ∃ h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      h = sosIndependentInsertedHistory I X hdisj ∧
      h.outerDefects = sosIndependentOuterFamily I X ∧
      h.intermediate = sosIndependentIntermediate I X hdisj ∧
      HEq h.innerDefects
        (sosIndependentRebasedInnerFamily I X hdisj
          (sosIndependentInsertedHistory I X hdisj).intermediatePeriodic
          (sosIndependentInsertedHistory I X hdisj).intermediateHmsos) ∧
      h.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1
        h.intermediate h.innerDefects h.innerSeparated ∧
      twoStepHistory.excess h = ∑ i ∈ I,
        (sosIndependentHistoryComponentHistory (X i)).excess := by
  classical
  let h := sosIndependentInsertedHistory I X hdisj
  let F := sosIndependentOuterFamily I X
  let hF := sosIndependentOuterFamily_separated I X hdisj
  let H := sosIndependentIntermediate I X hdisj
  have houter := sosIndependentOuterFamily_intermediate I X hdisj
  dsimp only at houter
  let hHperiodic := Classical.choose houter
  have houterSpec := Classical.choose_spec houter
  let hHmsos := houterSpec.1
  let K := sosIndependentRebasedInnerFamily I X hdisj hHperiodic hHmsos
  let hK := sosIndependentRebasedInnerFamily_separated I X hdisj hHperiodic hHmsos
  let S := combineAxisDefectFamily n Θ₁ Θ₂ 1 H K hK
  have hOuterEnergy :
      (TiltedIsing.isingEnergy n H : ℝ) - TiltedIsing.isingEnergy n φ.1 =
        ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1) := by
    simpa [H, sosIndependentIntermediate] using
      houterSpec.2.2
  have hInnerEnergyFamily :
      (TiltedIsing.isingEnergy n S : ℝ) - TiltedIsing.isingEnergy n H =
        ∑ d ∈ K,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n H) := by
    have hEnergyInt := combineAxisDefectFamily_energy
      (⟨H, hHperiodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂) K hK
    have hEnergyReal := congrArg (fun z : ℤ => (z : ℝ)) hEnergyInt
    simpa [S, H, K, hK] using hEnergyReal
  have hReindexed :
      (∑ d ∈ K,
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n H)) =
        ∑ g : SosIndependentInnerIndex I X,
          ((TiltedIsing.isingEnergy n
              (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos g).configuration : ℝ) -
            TiltedIsing.isingEnergy n H) := by
    change
      (∑ d ∈ Finset.univ.image
          (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos),
          ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
            TiltedIsing.isingEnergy n H)) = _
    rw [Finset.sum_image (by
      intro a ha b hb hab
      exact sosIndependentRebasedInnerDefect_injective I X hdisj hHperiodic hHmsos hab)]
  have hSigmaEnergy :
      (∑ g : SosIndependentInnerIndex I X,
          ((TiltedIsing.isingEnergy n
              (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos g).configuration : ℝ) -
            TiltedIsing.isingEnergy n H)) =
        ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).finalSurface : ℝ) -
            TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate) := by
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
    change
      (∑ a : {i // i ∈ I},
          ∑ g : HistoryInnerDefect
              (sosIndependentHistoryComponentHistory (X a.val)),
            ((TiltedIsing.isingEnergy n
                (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos ⟨a, g⟩).configuration : ℝ) -
              TiltedIsing.isingEnergy n H)) = _
    calc
      _ = ∑ i ∈ I,
          ∑ g : HistoryInnerDefect (sosIndependentHistoryComponentHistory (X i)),
            ((TiltedIsing.isingEnergy n g.val.configuration : ℝ) -
              TiltedIsing.isingEnergy n
                (sosIndependentHistoryComponentHistory (X i)).intermediate) := by
        rw [← Finset.sum_attach I]
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro g hg
        have htransport := sosIndependentRebasedInnerDefect_excess
          I X hdisj hHperiodic hHmsos ⟨i, g⟩
        exact_mod_cast htransport
      _ = ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).finalSurface : ℝ) -
            TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate) := by
        apply Finset.sum_congr rfl
        intro i hi
        let hᵢ := sosIndependentHistoryComponentHistory (X i)
        have hcomponent :
            ((TiltedIsing.isingEnergy n hᵢ.finalSurface : ℤ) -
              TiltedIsing.isingEnergy n hᵢ.intermediate) =
              ∑ d ∈ hᵢ.innerDefects,
                ((TiltedIsing.isingEnergy n d.configuration : ℤ) -
                  TiltedIsing.isingEnergy n hᵢ.intermediate) := by
          rw [hᵢ.finalIsPatch]
          exact combineAxisDefectFamily_energy
            (⟨hᵢ.intermediate, hᵢ.intermediatePeriodic⟩ : PeriodicTorusSurface n Θ₁ Θ₂)
            hᵢ.innerDefects hᵢ.innerSeparated
        have hcomponentR :
            (TiltedIsing.isingEnergy n hᵢ.finalSurface : ℝ) -
                TiltedIsing.isingEnergy n hᵢ.intermediate =
              ∑ d ∈ hᵢ.innerDefects,
                ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
                  TiltedIsing.isingEnergy n hᵢ.intermediate) := by
          exact_mod_cast hcomponent
        calc
          ∑ g : HistoryInnerDefect hᵢ,
              ((TiltedIsing.isingEnergy n g.val.configuration : ℝ) -
                TiltedIsing.isingEnergy n hᵢ.intermediate) =
              ∑ d ∈ hᵢ.innerDefects,
                ((TiltedIsing.isingEnergy n d.configuration : ℝ) -
                  TiltedIsing.isingEnergy n hᵢ.intermediate) := by
            have huniv :
                (Finset.univ : Finset (HistoryInnerDefect hᵢ)) = hᵢ.innerDefects.attach := by
              ext g
              simp
            rw [huniv]
            exact Finset.sum_attach hᵢ.innerDefects
              (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 hᵢ.intermediate =>
                (TiltedIsing.isingEnergy n d.configuration : ℝ) -
                  TiltedIsing.isingEnergy n hᵢ.intermediate)
          _ = (TiltedIsing.isingEnergy n hᵢ.finalSurface : ℝ) -
              TiltedIsing.isingEnergy n hᵢ.intermediate := hcomponentR.symm
  have hInnerEnergy :
      (TiltedIsing.isingEnergy n S : ℝ) - TiltedIsing.isingEnergy n H =
        ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).finalSurface : ℝ) -
            TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate) :=
    hInnerEnergyFamily.trans (hReindexed.trans hSigmaEnergy)
  refine ⟨h, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact HEq.rfl
  · exact h.finalIsPatch
  change
    ((TiltedIsing.isingEnergy n h.intermediate : ℝ) -
        TiltedIsing.isingEnergy n φ.1) +
      ((TiltedIsing.isingEnergy n h.finalSurface : ℝ) -
        TiltedIsing.isingEnergy n h.intermediate) = _
  rw [show h.intermediate = H by rfl, show h.finalSurface = S by rfl,
    hOuterEnergy, hInnerEnergy]
  calc
    (∑ i ∈ I,
        ((TiltedIsing.isingEnergy n
            (sosIndependentHistoryComponentHistory (X i)).intermediate : ℝ) -
          TiltedIsing.isingEnergy n φ.1)) +
      ∑ i ∈ I,
        ((TiltedIsing.isingEnergy n
            (sosIndependentHistoryComponentHistory (X i)).finalSurface : ℝ) -
          TiltedIsing.isingEnergy n
            (sosIndependentHistoryComponentHistory (X i)).intermediate) =
        ∑ i ∈ I,
          (((TiltedIsing.isingEnergy n
                (sosIndependentHistoryComponentHistory (X i)).intermediate : ℝ) -
              TiltedIsing.isingEnergy n φ.1) +
            ((TiltedIsing.isingEnergy n
                (sosIndependentHistoryComponentHistory (X i)).finalSurface : ℝ) -
              TiltedIsing.isingEnergy n
                (sosIndependentHistoryComponentHistory (X i)).intermediate)) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ i ∈ I, (sosIndependentHistoryComponentHistory (X i)).excess := by
      apply Finset.sum_congr rfl
      intro i hi
      rfl

end
end TiltedIsing.Impl.Sos

end
