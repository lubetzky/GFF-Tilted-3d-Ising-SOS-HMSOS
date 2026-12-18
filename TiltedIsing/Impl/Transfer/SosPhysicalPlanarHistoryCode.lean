-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryContributingReference
import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
import TiltedIsing.Impl.Sos.PlanarHistoryReferenceChanges
import TiltedIsing.Impl.Sos.PlanarHistoryTranslationEquiv

/-! # Period-free SOS history observations

A mark stores finite spin
modifications on the physical lift. Together with the reference, these
specify the whole history and its derived footprints and energies.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The complete finite modification of one planar component in a common
lift. Each outer modification is relative to the reference and each inner
modification is relative to the intermediate. -/
structure SosPlanarHistoryCode where
  pattern : Finset (HexVertex × HexVertex)
  intermediate : Finset Cube
  finalState : Finset Cube
  outer : Finset (Finset Cube)
  inner : Finset (Finset Cube)

instance : TopologicalSpace SosPlanarHistoryCode := ⊥
instance : DiscreteTopology SosPlanarHistoryCode := ⟨rfl⟩
instance : MeasurableSpace SosPlanarHistoryCode := ⊤
instance : DiscreteMeasurableSpace SosPlanarHistoryCode := ⟨fun _ => trivial⟩

instance : Countable SosPlanarHistoryCode := by
  let f : (Finset (HexVertex × HexVertex) × Finset Cube × Finset Cube ×
      Finset (Finset Cube) × Finset (Finset Cube)) → SosPlanarHistoryCode :=
    fun (P, H, S, outer, inner) => ⟨P, H, S, outer, inner⟩
  exact Function.Surjective.countable (f := f) (fun ⟨P, H, S, outer, inner⟩ =>
    ⟨(P, H, S, outer, inner), rfl⟩)

/-- Encode both configurations and both unordered families by their finite
symmetric differences with their actual reference configurations. -/
def sosPlanarHistoryCode {φ : PlanarFootprintReference}
    (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ) :
    SosPlanarHistoryCode :=
  ⟨P, SosFinitePlanarHistory.changes h.intermediate, SosFinitePlanarHistory.changes h.finalState,
    h.outerDefects.image (fun d => SosFinitePlanarHistory.changes d.1),
    h.innerDefects.image (fun d => SosFinitePlanarHistory.changes d.1)⟩

private theorem state_eq_of_changes_eq {τ : Cube → Bool}
    {σ₁ σ₂ : SosFinitePlanarState τ}
    (h : SosFinitePlanarHistory.changes σ₁ = SosFinitePlanarHistory.changes σ₂) :
    σ₁ = σ₂ := by
  apply Subtype.ext
  funext c
  have hc := Finset.ext_iff.mp h c
  simp only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hc
  cases h₁ : σ₁.val c <;> cases h₂ : σ₂.val c <;> cases ht : τ c <;> simp_all

/-- At a common reference, the finite code determines the entire history. -/
theorem sosPlanarHistoryCode_injective (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) :
    Function.Injective (sosPlanarHistoryCode (φ := φ) P) := by
  intro h₁ h₂ he
  apply planarHistory_eq_of_states
  · exact congrArg Subtype.val (state_eq_of_changes_eq (congrArg SosPlanarHistoryCode.intermediate he))
  · exact congrArg Subtype.val (state_eq_of_changes_eq (congrArg SosPlanarHistoryCode.finalState he))

/-- Reroot in physical coordinates with the orientation of the reference
shift. The enlarged pattern moves by the corresponding diagonal vector. -/
def SosPlanarHistoryCode.shift (v : Cube) (d : SosPlanarHistoryCode) : SosPlanarHistoryCode :=
  ⟨translatedPattern (-diagProj v) d.pattern,
    d.intermediate.image (fun c => c - v), d.finalState.image (fun c => c - v),
    d.outer.image (fun F => F.image (fun c => c - v)),
    d.inner.image (fun F => F.image (fun c => c - v))⟩

private theorem changes_stateShift (v : Cube) {τ : Cube → Bool}
    (σ : SosFinitePlanarState τ) :
    SosFinitePlanarHistory.changes (planarHistory_stateShift v σ) =
      (SosFinitePlanarHistory.changes σ).image (fun c => c - v) := by
  ext c
  simp only [SosFinitePlanarHistory.changes, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Finset.mem_image]
  change (σ.val (c+v) ≠ τ (c+v)) ↔ ∃ d, σ.val d ≠ τ d ∧ d-v = c
  constructor
  · exact fun h => ⟨c+v, h, by simp⟩
  · rintro ⟨d, hd, rfl⟩
    simpa only [sub_add_cancel] using hd

private theorem changes_familyShift (v : Cube) (i : Fin 3) (τ : Cube → Bool)
    (hτ : HasFiberEnds i τ) (F : Finset (SosFinitePlanarDefect i τ)) :
    (planarHistory_familyShift v i τ hτ F).image (fun d => SosFinitePlanarHistory.changes d.1) =
      (F.image (fun d => SosFinitePlanarHistory.changes d.1)).image
        (fun T => T.image (fun c => c - v)) := by
  simp only [planarHistory_familyShift, Finset.image_image]
  apply Finset.image_congr
  intro d _
  exact changes_stateShift v d.1

/-- Translation of the finite code agrees with translation of the actual
planar history, including the inner family at the shifted intermediate. -/
theorem sosPlanarHistoryCode_shift {φ : PlanarFootprintReference}
    (v : Cube) (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ) :
    sosPlanarHistoryCode (translatedPattern (-diagProj v) P) (h.shift v) =
      (sosPlanarHistoryCode P h).shift v := by
  unfold sosPlanarHistoryCode SosPlanarHistoryCode.shift
  congr 1
  · exact changes_stateShift v h.intermediate
  · exact changes_stateShift v h.finalState
  · exact changes_familyShift v 0 φ.spin (φ.ends 0) h.outerDefects
  · exact changes_familyShift v 1 h.intermediate.val
      (planarHistory_state_ends h.intermediate 1 (φ.ends 1)) h.innerDefects

private theorem changes_eq_of_set_eq {τ ρ : Cube → Bool}
    (a : SosFinitePlanarState τ) (b : SosFinitePlanarState ρ)
    (h : {c | a.val c ≠ τ c} = {c | b.val c ≠ ρ c}) :
    SosFinitePlanarHistory.changes a = SosFinitePlanarHistory.changes b := by
  exact Finset.ext fun c => by simpa only [SosFinitePlanarHistory.changes,
    Set.Finite.mem_toFinset] using Set.ext_iff.mp h c

private theorem image_eq_of_subtypeEquiv {α γ δ : Type}
    [DecidableEq δ] (F : Finset α) (G : Finset γ) (f : α → δ) (g : γ → δ)
    (e : ↥F ≃ ↥G) (he : ∀ a : ↥F, g (e a).val = f a.val) :
    G.image g = F.image f := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := e.surjective ⟨b, hb⟩
    exact ⟨a.val, a.property, (he a).symm.trans (congrArg (fun x : ↥G => g x.val) ha)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(e ⟨a, ha⟩).val, (e ⟨a, ha⟩).property, he ⟨a, ha⟩⟩

/-- Copying a history to another reference in the same physical chart
preserves the entire finite code. The common carried footprint gives
the agreement of both stage references at each modified cube. -/
theorem sosPlanarHistoryCode_rebase {φ : PlanarFootprintReference}
    (h : SosFinitePlanarHistory φ) (ψ : PlanarFootprintReference)
    (P : Set OrientedReferenceFace)
    (hP : ∀ d, h.assignedFootprint d ⊆ P) (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (Q : Finset (HexVertex × HexVertex)) :
    sosPlanarHistoryCode Q (h.rebase ψ P hP hψP) = sosPlanarHistoryCode Q h := by
  let g := h.rebase ψ P hP hψP
  have hOuter : g.outerDefects.image (fun d => SosFinitePlanarHistory.changes d.1) =
      h.outerDefects.image (fun d => SosFinitePlanarHistory.changes d.1) :=
    image_eq_of_subtypeEquiv h.outerDefects g.outerDefects _ _
      (h.rebaseOuterEquiv ψ P hP hψP) fun a =>
        changes_eq_of_set_eq _ _ (h.rebaseOuterEquiv_changes ψ P hP hψP a)
  have hInner : g.innerDefects.image (fun d => SosFinitePlanarHistory.changes d.1) =
      h.innerDefects.image (fun d => SosFinitePlanarHistory.changes d.1) :=
    image_eq_of_subtypeEquiv h.innerDefects g.innerDefects _ _
      (h.rebaseInnerEquiv ψ P hP hψP) fun a =>
        changes_eq_of_set_eq _ _ (h.rebaseInnerEquiv_changes ψ P hP hψP a)
  change sosPlanarHistoryCode Q g = sosPlanarHistoryCode Q h
  unfold sosPlanarHistoryCode
  rw [hOuter, hInner, changes_eq_of_set_eq _ _ (h.rebase_intermediate_changes ψ P hP hψP),
    changes_eq_of_set_eq _ _ (h.rebase_final_changes ψ P hP hψP)]

/-- Restriction retains each complete component meeting the smaller
triangle window. -/
def sosRestrictPlanarHistoryCodes (A : Finset HexVertex)
    (L : Finset SosPlanarHistoryCode) : Finset SosPlanarHistoryCode :=
  L.filter (fun d => ¬ Disjoint A (triangleSupport d.pattern))

/-- Restriction in two nested windows is the direct smaller-window query. -/
theorem sosRestrictPlanarHistoryCodes_nested {A W : Finset HexVertex}
    (hAW : A ⊆ W) (L : Finset SosPlanarHistoryCode) :
    sosRestrictPlanarHistoryCodes A (sosRestrictPlanarHistoryCodes W L) =
      sosRestrictPlanarHistoryCodes A L := by
  ext d
  simp only [sosRestrictPlanarHistoryCodes, Finset.mem_filter]
  constructor
  · exact fun ⟨⟨hd, _⟩, ha⟩ => ⟨hd, ha⟩
  · exact fun ⟨hd, ha⟩ => ⟨⟨hd, fun hw => ha (hw.mono_left hAW)⟩, ha⟩

end
end TiltedIsing.Impl.Transfer
end
