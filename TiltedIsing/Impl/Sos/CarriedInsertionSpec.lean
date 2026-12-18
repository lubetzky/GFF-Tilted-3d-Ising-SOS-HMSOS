-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CarriedInsertionTheorem

/-! # Explicit specification of the inserted SOS history

This records the actual union history constructed in `CarriedInsertionTheorem`, including its
stage data and additive excess (§3.2.1 [`sec:sos-histories`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- The explicit inserted history has the union of the component outer families, the combined
intermediate, the union of rebased inner defects, and the stated additive excess
(§3.2.1 [`sec:sos-histories`]). -/
theorem sosIndependentInsertedHistory_spec
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    let h := sosIndependentInsertedHistory I X hdisj
    let H := sosIndependentIntermediate I X hdisj
    let hout := sosIndependentOuterFamily I X
    let houter := sosIndependentOuterFamily_intermediate I X hdisj
    let hHperiodic := Classical.choose houter
    let houterSpec := Classical.choose_spec houter
    let hHmsos := houterSpec.1
    (h.outerDefects = hout) ∧
      h.intermediate = H ∧
      HEq h.innerDefects
        (sosIndependentRebasedInnerFamily I X hdisj hHperiodic hHmsos) ∧
      h.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1 H
        (sosIndependentRebasedInnerFamily I X hdisj hHperiodic hHmsos)
        (sosIndependentRebasedInnerFamily_separated I X hdisj
          hHperiodic hHmsos) ∧
      twoStepHistory.excess h = ∑ i ∈ I,
        (sosIndependentHistoryComponentHistory (X i)).excess := by
  classical
  dsimp only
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
  refine ⟨rfl, rfl, HEq.rfl, rfl, ?_⟩
  have hOuterEnergy :
      (TiltedIsing.isingEnergy n H : ℝ) - TiltedIsing.isingEnergy n φ.1 =
        ∑ i ∈ I,
          ((TiltedIsing.isingEnergy n
              (sosIndependentHistoryComponentHistory (X i)).intermediate : ℝ) -
            TiltedIsing.isingEnergy n φ.1) := by
    simpa [H, sosIndependentIntermediate] using houterSpec.2.2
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

/-!
## Explicit SOS inserted history

```lean
theorem sosIndependentInsertedHistory_spec
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j))) :
    let h := sosIndependentInsertedHistory I X hdisj
    let H := sosIndependentIntermediate I X hdisj
    let hout := sosIndependentOuterFamily I X
    let houter := sosIndependentOuterFamily_intermediate I X hdisj
    let hHperiodic := Classical.choose houter
    let houterSpec := Classical.choose_spec houter
    let hHmsos := houterSpec.1
    (h.outerDefects = hout) ∧
      h.intermediate = H ∧
      HEq h.innerDefects
        (sosIndependentRebasedInnerFamily I X hdisj hHperiodic hHmsos) ∧
      h.finalSurface = combineAxisDefectFamily n Θ₁ Θ₂ 1 H
        (sosIndependentRebasedInnerFamily I X hdisj hHperiodic hHmsos)
        (sosIndependentRebasedInnerFamily_separated I X hdisj
          hHperiodic hHmsos) ∧
      twoStepHistory.excess h = ∑ i ∈ I,
        (sosIndependentHistoryComponentHistory (X i)).excess
```

* `I`, `X`, and `hdisj` are the finite index family of independent SOS histories and their
  disjoint carried footprints, as in §3.2.1 [`sec:sos-histories`].
* `h.outerDefects = hout` identifies the actual union of the component outer families.
* `h.intermediate = H` identifies the common intermediate from that outer union.
* The `HEq` clause identifies the rebased union of component inner defects; dependent equality is
  used because their reference surface is `H`.
* `h.finalSurface` is the simultaneous inner patch over `H`.
* The last equality is the exact additive lower excess from §3.2.1 [`sec:sos-histories`].

-/
