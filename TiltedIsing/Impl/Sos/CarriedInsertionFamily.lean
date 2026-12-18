-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CarriedInsertion

/-! # Finite family of inserted inner defects

This module indexes the transported inner states and proves their support separation. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Finite index of all inner defects in a finite family of one-component histories. -/
abbrev SosIndependentInnerIndex {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ) :=
  Σ i : {i // i ∈ I},
    HistoryInnerDefect (sosIndependentHistoryComponentHistory (X i.val))

/-- Transport an independently admissible inner defect to the combined intermediate. -/
noncomputable def sosIndependentRebasedInnerDefect
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj))
    (g : SosIndependentInnerIndex I X) :
    AxisTorusDefect n Θ₁ Θ₂ 1 (sosIndependentIntermediate I X hdisj) := by
  let i := g.1.val
  let gᵢ := g.2
  have hlocal := sosIndependentIntermediate_eq_on_componentInnerNeighborhood
    I X hdisj i g.1.property gᵢ
  exact sosRebasedInnerDefect gᵢ.val
    ((twoStepHistory_perDefectAdmissible
      (sosIndependentHistoryComponentHistory (X i))).2 gᵢ.val gᵢ.property)
    hHperiodic hHmsos hlocal

/-- The finite family of all rebased inner defects, with their supports retained verbatim. -/
noncomputable def sosIndependentRebasedInnerFamily
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj)) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 1 (sosIndependentIntermediate I X hdisj)) := by
  classical
  exact Finset.univ.image (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos)

@[simp] theorem sosIndependentRebasedInnerDefect_support
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj))
    (g : SosIndependentInnerIndex I X) :
    (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos g).support =
      g.2.val.support := by
  rfl

/-- The rebased inner states are pairwise support-separated. -/
theorem sosIndependentRebasedInnerFamily_separated
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj)) :
    AxisDefectFamilySeparated (sosIndependentRebasedInnerFamily I X hdisj hHperiodic hHmsos) := by
  classical
  intro d hd e he hne q hq r hr
  by_contra htouch
  rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
  rcases Finset.mem_image.mp he with ⟨b, -, rfl⟩
  rcases a with ⟨⟨i, hi⟩, g⟩
  rcases b with ⟨⟨j, hj⟩, k⟩
  have hqOld : q ∈ g.val.support := by
    simpa using hq
  have hrOld : r ∈ k.val.support := by
    simpa using hr
  by_cases hij : i = j
  · subst j
    have hgk : g ≠ k := by
      intro hEq
      apply hne
      subst k
      rfl
    have hlocalSep :=
      (sosIndependentHistoryComponentHistory (X i)).innerSeparated
        g.val g.property k.val k.property (by
          intro hEq
          exact hgk (Subtype.ext hEq)) q hqOld r hrOld
    exact hlocalSep htouch
  · exact sosIndependentInnerSupportTouch_false I X hdisj hHperiodic hHmsos
      i j hi hj hij g k hqOld hrOld htouch

/-- Distinct inner-state indices remain distinct after rebasing. -/
theorem sosIndependentRebasedInnerDefect_injective
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj)) :
    Function.Injective (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos) := by
  classical
  intro a b hab
  rcases a with ⟨⟨i, hi⟩, g⟩
  rcases b with ⟨⟨j, hj⟩, k⟩
  have hsupport : g.val.support = k.val.support := by
    have h := congrArg
      (fun d : AxisTorusDefect n Θ₁ Θ₂ 1 (sosIndependentIntermediate I X hdisj) => d.support)
      hab
    simpa using h
  by_cases hindex : i = j
  · subst j
    have hidx : (⟨i, hi⟩ : {i // i ∈ I}) = ⟨i, hj⟩ := Subtype.ext rfl
    cases hidx
    have hval : g.val = k.val := by
      by_contra hne
      obtain ⟨q, hq⟩ :=
        (sosIndependentHistoryComponentHistory (X i)).innerSupportsNonempty
          g.val g.property
      have hq' : q ∈ k.val.support := by rw [← hsupport]; exact hq
      exact (sosIndependentHistoryComponentHistory (X i)).innerSeparated
        g.val g.property k.val k.property hne q hq q hq' (Or.inl rfl)
    have hgk : g = k := Subtype.ext hval
    subst k
    rfl
  · obtain ⟨q, hq⟩ :=
      (sosIndependentHistoryComponentHistory (X i)).innerSupportsNonempty
        g.val g.property
    have hq' : q ∈ k.val.support := by rw [← hsupport]; exact hq
    exact False.elim (sosIndependentInnerSupportTouch_false I X hdisj hHperiodic hHmsos
      i j hi hj hindex g k hq hq' (Or.inl rfl))

/-- Rebasing preserves the isolated excess of each inner state because the two references agree
on every bond incident to its support. -/
theorem sosIndependentRebasedInnerDefect_excess
    {ι : Type*} (I : Finset ι)
    (X : ι → SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      Disjoint (sosIndependentHistoryComponentFootprint (X i))
        (sosIndependentHistoryComponentFootprint (X j)))
    (hHperiodic : ∃ M : ℕ,
      sosIndependentIntermediate I X hdisj ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hHmsos : IsHMSOSSurface (sosIndependentIntermediate I X hdisj))
    (g : SosIndependentInnerIndex I X) :
    (TiltedIsing.isingEnergy n
      (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos g).configuration : ℤ) -
        TiltedIsing.isingEnergy n (sosIndependentIntermediate I X hdisj) =
      (TiltedIsing.isingEnergy n g.2.val.configuration : ℤ) -
        TiltedIsing.isingEnergy n
          (sosIndependentHistoryComponentHistory (X g.1.val)).intermediate := by
  classical
  let hᵢ := sosIndependentHistoryComponentHistory (X g.1.val)
  let d := g.2.val
  let H := sosIndependentIntermediate I X hdisj
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 hᵢ.intermediate) := {d}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d := Finset.mem_singleton.mp ha
    have hb' : b = d := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨hᵢ.intermediate, hᵢ.intermediatePeriodic⟩
  let τ' : PeriodicTorusSurface n Θ₁ Θ₂ := ⟨H, hHperiodic⟩
  have href : ∀ e ∈ F, ∀ b : Bond,
      (axisPlanePoint 1 b.1 ∈ axisSupportLift 1 e.support ∨
        axisPlanePoint 1 (b.1 + TiltedIsing.unitVec b.2) ∈ axisSupportLift 1 e.support) →
      τ'.1 b.1 = τ.1 b.1 ∧
        τ'.1 (b.1 + TiltedIsing.unitVec b.2) = τ.1 (b.1 + TiltedIsing.unitVec b.2) := by
    intro e he b hb
    have heq : e = d := by simpa [F] using he
    subst e
    have hnb := axisBondColumns_mem_nbhd2 1 (axisSupportLift 1 d.support) b hb
    have hlocal := sosIndependentIntermediate_eq_on_componentInnerNeighborhood
      I X hdisj g.1.val g.1.property g.2
    exact ⟨hlocal b.1 hnb.1, hlocal _ hnb.2⟩
  have henergy := rebaseAxisDefectPatch_energy_of_reference_eq τ τ' F hsep href
  have hcfg :
      (sosIndependentRebasedInnerDefect I X hdisj hHperiodic hHmsos g).configuration =
        rebaseAxisDefectPatch F hsep H := rfl
  rw [hcfg]
  simpa [F, τ, τ', H, hᵢ, d] using henergy

end
end TiltedIsing.Impl.Sos

end
