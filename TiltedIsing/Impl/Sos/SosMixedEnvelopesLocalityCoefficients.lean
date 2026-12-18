-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityNode
public import TiltedIsing.Impl.Sos.MixedEnvelopesExpansionNode

import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosMixedLocalityCoefficientsTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance sosMixedLocalityCoefficientsAtomDecidableEq
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    DecidableEq (SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) := Classical.decEq _

/-- The local component equivalence preserves the quotient stack-cover tiles. -/
theorem sosMixedEnvelopes_localComponentHistoryEquiv_tiles
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedLocalComponentHistoryCarrier S P F (φ := φ) (hφ := hφ)) :
    sosStackCoverComponentPeriodicTiles X.1.1.history X.1.1.component =
      sosStackCoverComponentPeriodicTiles
        (sosMixedEnvelopes_localComponentHistoryEquiv
          (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X).1.1.history
        (sosMixedEnvelopes_localComponentHistoryEquiv
          (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X).1.1.component := by
  let e := sosMixedEnvelopes_componentHistoryEquiv
    (hφ := hφ) (hψ := hψ) F hFφ hFψ
  have hAφ : sosSingleComponentFootprint X.1.1 ⊆ orientedReferenceFaces φ.1 :=
    X.1.2.trans hFφ
  have hAψ : sosSingleComponentFootprint X.1.1 ⊆ orientedReferenceFaces ψ.1 :=
    X.1.2.trans hFψ
  have hdata := sosMixedComponentTransport_localData
    (hφ := hφ) (hψ := hψ) X.1.1 (sosSingleComponentFootprint X.1.1) rfl hAφ hAψ
  have hequiv := sosMixedEnvelopes_componentHistoryEquiv_apply
    (hφ := hφ) (hψ := hψ) (P := F) hFφ hFψ X.1
  have hequiv' : (e X.1).1 =
      sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X.1.1
        (sosSingleComponentFootprint X.1.1) rfl hAψ := by
    simpa [sosMixedEnvelopes_transportComponentHistory] using hequiv
  have htarget := congrArg
    (fun Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ =>
      sosStackCoverComponentPeriodicTiles Y.history Y.component) hequiv'
  change sosStackCoverComponentPeriodicTiles X.1.1.history X.1.1.component =
    sosStackCoverComponentPeriodicTiles (e X.1).1.history (e X.1).1.component
  calc
    _ = sosStackCoverComponentPeriodicTiles
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X.1.1
          (sosSingleComponentFootprint X.1.1) rfl hAψ).history
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X.1.1
          (sosSingleComponentFootprint X.1.1) rfl hAψ).component := hdata.1
    _ = sosStackCoverComponentPeriodicTiles (e X.1).1.history (e X.1).1.component := htarget.symm

/-- The local component equivalence preserves the two-stage excess. -/
theorem sosMixedEnvelopes_localComponentHistoryEquiv_excess
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedLocalComponentHistoryCarrier S P F (φ := φ) (hφ := hφ)) :
    X.1.1.history.excess =
      (sosMixedEnvelopes_localComponentHistoryEquiv
        (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X).1.1.history.excess := by
  let e := sosMixedEnvelopes_componentHistoryEquiv
    (hφ := hφ) (hψ := hψ) F hFφ hFψ
  have hAφ : sosSingleComponentFootprint X.1.1 ⊆ orientedReferenceFaces φ.1 :=
    X.1.2.trans hFφ
  have hAψ : sosSingleComponentFootprint X.1.1 ⊆ orientedReferenceFaces ψ.1 :=
    X.1.2.trans hFψ
  have hdata := sosMixedComponentTransport_localData
    (hφ := hφ) (hψ := hψ) X.1.1 (sosSingleComponentFootprint X.1.1) rfl hAφ hAψ
  have hequiv := sosMixedEnvelopes_componentHistoryEquiv_apply
    (hφ := hφ) (hψ := hψ) (P := F) hFφ hFψ X.1
  have hequiv' : (e X.1).1 =
      sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X.1.1
        (sosSingleComponentFootprint X.1.1) rfl hAψ := by
    simpa [sosMixedEnvelopes_transportComponentHistory] using hequiv
  have htarget := congrArg
    (fun Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ => Y.history.excess) hequiv'
  calc
    _ = sosComponentTotalExcess X.1.1.history X.1.1.component :=
      sosSingleComponentHistory_excess_eq_component X.1.1
    _ = sosComponentTotalExcess
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X.1.1
          (sosSingleComponentFootprint X.1.1) rfl hAψ).history
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X.1.1
          (sosSingleComponentFootprint X.1.1) rfl hAψ).component := hdata.2.2
    _ = (e X.1).1.history.excess := by
      rw [htarget]
      exact (sosSingleComponentHistory_excess_eq_component _).symm

/-- A local atom and its one-component history carrier have the same tile footprint. -/
theorem sosMixedEnvelopes_localAtomComponentHistoryEquiv_footprint
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Set OrientedReferenceFace)
    (hface : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
    sosBaseAtomFootprint a.1 =
      sosStackCoverComponentPeriodicTiles
        (sosMixedEnvelopes_localAtomComponentHistoryEquiv
          (φ := φ) (hφ := hφ) S P F hface a).1.1.history
        (sosMixedEnvelopes_localAtomComponentHistoryEquiv
          (φ := φ) (hφ := hφ) S P F hface a).1.1.component := by
  let e := sosMixedEnvelopes_singleComponentAtomEquiv
    (φ := φ) (hφ := hφ)
  change sosBaseAtomFootprint a.1 =
    sosStackCoverComponentPeriodicTiles (e.symm a.1).history (e.symm a.1).component
  calc
    _ = sosBaseAtomFootprint (e (e.symm a.1)) := by rw [e.apply_symm_apply]
    _ = sosStackCoverComponentPeriodicTiles (e.symm a.1).history (e.symm a.1).component :=
      sosMixedEnvelopes_singleComponentAtomEquiv_footprint (e.symm a.1)

/-- The isolated history represented by a local atom retains its atom excess. -/
theorem sosMixedEnvelopes_localAtomComponentHistoryEquiv_excess
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Set OrientedReferenceFace)
    (hface : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
    a.1.1.excess =
      (sosMixedEnvelopes_localAtomComponentHistoryEquiv
        (φ := φ) (hφ := hφ) S P F hface a).1.1.history.excess := by
  let e := sosMixedEnvelopes_singleComponentAtomEquiv
    (φ := φ) (hφ := hφ)
  change a.1.1.excess = (e.symm a.1).history.excess
  exact (congrArg (fun h : twoStepHistory n Θ₁ Θ₂ φ hφ => h.excess)
    (sosMixedEnvelopes_connectedAtom_isolation a.1)).symm

/-- The local atom equivalence preserves the quotient base footprint. -/
theorem sosMixedEnvelopes_localAtomTransportEquiv_footprint
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
    sosBaseAtomFootprint
        (sosMixedEnvelopes_localAtomTransportEquiv S P hPφ hPψ F
          hfaceφ hfaceψ hFφ hFψ a).1 = sosBaseAtomFootprint a.1 := by
  let eφ := sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := φ) (hφ := hφ) S P F hfaceφ
  let eH := sosMixedEnvelopes_localComponentHistoryEquiv
    (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ
  let eψ := sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := ψ) (hφ := hψ) S P F hfaceψ
  let X := eφ a
  let Y := eH X
  let b := eψ.symm Y
  have hsource := sosMixedEnvelopes_localAtomComponentHistoryEquiv_footprint
    (φ := φ) (hφ := hφ) S P F hfaceφ a
  have hmiddle := sosMixedEnvelopes_localComponentHistoryEquiv_tiles
    (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X
  have htarget := sosMixedEnvelopes_localAtomComponentHistoryEquiv_footprint
    (φ := ψ) (hφ := hψ) S P F hfaceψ b
  have hinv : eψ b = Y := eψ.apply_symm_apply Y
  change sosBaseAtomFootprint b.1 = sosBaseAtomFootprint a.1
  calc
    _ = sosStackCoverComponentPeriodicTiles (eψ b).1.1.history
        (eψ b).1.1.component := htarget
    _ = sosStackCoverComponentPeriodicTiles Y.1.1.history Y.1.1.component := by rw [hinv]
    _ = sosStackCoverComponentPeriodicTiles X.1.1.history X.1.1.component := hmiddle.symm
    _ = sosBaseAtomFootprint a.1 := hsource.symm

/-- The local atom equivalence preserves the atom energy. -/
theorem sosMixedEnvelopes_localAtomTransportEquiv_excess
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
    (sosMixedEnvelopes_localAtomTransportEquiv S P hPφ hPψ F
      hfaceφ hfaceψ hFφ hFψ a).1.1.excess = a.1.1.excess := by
  let eφ := sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := φ) (hφ := hφ) S P F hfaceφ
  let eH := sosMixedEnvelopes_localComponentHistoryEquiv
    (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ
  let eψ := sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := ψ) (hφ := hψ) S P F hfaceψ
  let X := eφ a
  let Y := eH X
  let b := eψ.symm Y
  have hsource := sosMixedEnvelopes_localAtomComponentHistoryEquiv_excess
    (φ := φ) (hφ := hφ) S P F hfaceφ a
  have hmiddle := sosMixedEnvelopes_localComponentHistoryEquiv_excess
    (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X
  have htarget := sosMixedEnvelopes_localAtomComponentHistoryEquiv_excess
    (φ := ψ) (hφ := hψ) S P F hfaceψ b
  have hinv : eψ b = Y := eψ.apply_symm_apply Y
  change b.1.1.excess = a.1.1.excess
  calc
    _ = (eψ b).1.1.history.excess := htarget
    _ = Y.1.1.history.excess := by rw [hinv]
    _ = X.1.1.history.excess := hmiddle.symm
    _ = a.1.1.excess := hsource.symm

/-- Local transport reindexes the actual connected enlarged atom summands over `P`. -/
noncomputable def sosMixedEnvelopes_localSummandEquiv
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1) :
    EnlargedGas.SummandFiber
      (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
        sosBaseAtomFootprint a.1)
      (fun a => sosBaseAtomPattern S a.1) P ≃
    EnlargedGas.SummandFiber
      (fun a : SosMixedLocalBaseAtom S P (φ := ψ) (hφ := hψ) =>
        sosBaseAtomFootprint a.1)
      (fun a => sosBaseAtomPattern S a.1) P := by
  classical
  let e := sosMixedEnvelopes_localAtomTransportEquiv S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ
  let eF := Equiv.finsetCongr e
  let bφ := fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
    sosBaseAtomFootprint a.1
  let bψ := fun a : SosMixedLocalBaseAtom S P (φ := ψ) (hφ := hψ) =>
    sosBaseAtomFootprint a.1
  let qφ := fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
    sosBaseAtomPattern S a.1
  let qψ := fun a : SosMixedLocalBaseAtom S P (φ := ψ) (hφ := hψ) =>
    sosBaseAtomPattern S a.1
  have hQ (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
      qψ (e a) = qφ a :=
    sosMixedEnvelopes_localAtomTransportEquiv_pattern S P hPφ hPψ F
      hfaceφ hfaceψ hFφ hFψ a
  have hBase (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
      bψ (e a) = bφ a :=
    sosMixedEnvelopes_localAtomTransportEquiv_footprint S P hPφ hPψ F
      hfaceφ hfaceψ hFφ hFψ a
  have hCompatible (B : Finset (SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ))) :
      EnlargedGas.Compatible bφ B ↔ EnlargedGas.Compatible bψ (eF B) := by
    unfold EnlargedGas.Compatible
    constructor
    · intro h a ha b hb hab
      rcases Finset.mem_map.mp ha with ⟨a₀, ha₀, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b₀, hb₀, rfl⟩
      have hab₀ : a₀ ≠ b₀ := by
        intro heq
        apply hab
        subst b₀
        rfl
      have hφdisj := h ha₀ hb₀ hab₀
      change Disjoint (bψ (e a₀)) (bψ (e b₀))
      rw [hBase a₀, hBase b₀]
      exact hφdisj
    · intro h a ha b hb hab
      have hae : e a ∈ eF B := Finset.mem_map.mpr ⟨a, ha, rfl⟩
      have hbe : e b ∈ eF B := Finset.mem_map.mpr ⟨b, hb, rfl⟩
      have hab' : e a ≠ e b := by
        intro heq
        apply hab
        exact e.injective heq
      have hdisj := h (x := e a) hae (y := e b) hbe hab'
      simpa only [hBase a, hBase b] using hdisj
  have hGraphIso :
      EnlargedGas.overlapGraph qφ ≃g EnlargedGas.overlapGraph qψ := by
    refine { toEquiv := e, map_rel_iff' := ?_ }
    intro a b
    change (e a ≠ e b ∧ ¬ Disjoint (qψ (e a)) (qψ (e b))) ↔
      (a ≠ b ∧ ¬ Disjoint (qφ a) (qφ b))
    rw [hQ a, hQ b]
    constructor
    · rintro ⟨hne, hnot⟩
      exact ⟨fun heq => hne (congrArg e heq), hnot⟩
    · rintro ⟨hne, hnot⟩
      exact ⟨fun heq => hne (e.injective heq), hnot⟩
  have hConnected (B : Finset (SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ))) :
      ((EnlargedGas.overlapGraph qφ).induce (B : Set _)).Connected ↔
        ((EnlargedGas.overlapGraph qψ).induce (eF B : Set _)).Connected := by
    have hmem (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
        a ∈ B ↔ e a ∈ eF B := by
      simp [eF]
    let eSub := e.subtypeEquiv hmem
    let gSub :
        (EnlargedGas.overlapGraph qφ).induce (B : Set _) ≃g
          (EnlargedGas.overlapGraph qψ).induce (eF B : Set _) :=
      { toEquiv := eSub
        map_rel_iff' := by
          intro a b
          simp only [SimpleGraph.induce_adj]
          change (e a.1 ≠ e b.1 ∧ ¬ Disjoint (qψ (e a.1)) (qψ (e b.1))) ↔
            (a.1 ≠ b.1 ∧ ¬ Disjoint (qφ a.1) (qφ b.1))
          rw [hQ a.1, hQ b.1]
          constructor
          · rintro ⟨hne, hnot⟩
            exact ⟨fun heq => hne (congrArg e heq), hnot⟩
          · rintro ⟨hne, hnot⟩
            exact ⟨fun heq => hne (e.injective heq), hnot⟩ }
    exact gSub.connected_iff
  have hUnion (B : Finset (SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ))) :
      EnlargedGas.mixedFamilyPattern qψ (eF B) =
        EnlargedGas.mixedFamilyPattern qφ B := by
    ext t
    simp only [EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨b, hb, ht⟩
      rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
      exact ⟨a, ha, (hQ a) ▸ ht⟩
    · rintro ⟨a, ha, ht⟩
      exact ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, (hQ a).symm ▸ ht⟩
  have hSummand (B : Finset (SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ))) :
      (EnlargedGas.IsSummand bφ qφ B ∧
          EnlargedGas.mixedFamilyPattern qφ B = P) ↔
        (EnlargedGas.IsSummand bψ qψ (eF B) ∧
          EnlargedGas.mixedFamilyPattern qψ (eF B) = P) := by
    unfold EnlargedGas.IsSummand
    constructor
    · rintro ⟨⟨hne, hcompat, hconn⟩, hpat⟩
      refine ⟨⟨?_, (hCompatible B).mp hcompat, (hConnected B).mp hconn⟩, ?_⟩
      · rcases hne with ⟨a, ha⟩
        exact ⟨e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩⟩
      · exact (hUnion B).trans hpat
    · rintro ⟨⟨hne, hcompat, hconn⟩, hpat⟩
      refine ⟨⟨?_, (hCompatible B).mpr hcompat, (hConnected B).mpr hconn⟩, ?_⟩
      · rcases hne with ⟨b, hb⟩
        rcases Finset.mem_map.mp hb with ⟨a, ha, rfl⟩
        exact ⟨a, ha⟩
      · exact (hUnion B).symm.trans hpat
  exact eF.subtypeEquiv hSummand

/-- The finite product weight is unchanged by local atom reindexing. -/
theorem sosMixedEnvelopes_localSummandEquiv_weight
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (B : EnlargedGas.SummandFiber
      (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
        sosBaseAtomFootprint a.1)
      (fun a => sosBaseAtomPattern S a.1) P) :
    (∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess))) =
      ∏ a ∈ (sosMixedEnvelopes_localSummandEquiv S P hPφ hPψ F
          hfaceφ hfaceψ hFφ hFψ B).1,
        ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := by
  let e := sosMixedEnvelopes_localAtomTransportEquiv S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ
  let eF := Equiv.finsetCongr e
  change (B.1.prod (fun a => ENNReal.ofReal (Real.exp (-β * a.1.1.excess)))) =
    (eF B.1).prod (fun a => ENNReal.ofReal (Real.exp (-β * a.1.1.excess)))
  rw [Equiv.finsetCongr_apply, ← Finset.prod_comp_equiv e]
  apply Finset.prod_congr rfl
  intro a ha
  have he := sosMixedEnvelopes_localAtomTransportEquiv_excess S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ a
  change ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) =
    ENNReal.ofReal (Real.exp (-β * (e a).1.1.excess))
  rw [← he]

/-- The high-excess footprint score of a connected summand is preserved by local transport. -/
theorem sosMixedEnvelopes_localSummandEquiv_highExcessScore
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (B : EnlargedGas.SummandFiber
      (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
        sosBaseAtomFootprint a.1)
      (fun a => sosBaseAtomPattern S a.1) P) :
    (∑ a ∈ B.1,
      if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
        (sosBaseAtomFootprint a.1).card else 0) =
    ∑ a ∈ (sosMixedEnvelopes_localSummandEquiv S P hPφ hPψ F
        hfaceφ hfaceψ hFφ hFψ B).1,
      if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
        (sosBaseAtomFootprint a.1).card else 0 := by
  classical
  let e := sosMixedEnvelopes_localAtomTransportEquiv S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ
  calc
    _ = ∑ a ∈ B.1,
        if ((sosBaseAtomFootprint (e a).1).card : ℝ) / Real.sqrt β ≤
            (e a).1.1.excess then (sosBaseAtomFootprint (e a).1).card else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      have hfoot := sosMixedEnvelopes_localAtomTransportEquiv_footprint
        S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ a
      have hex := sosMixedEnvelopes_localAtomTransportEquiv_excess
        S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ a
      rw [hfoot, hex]
    _ = ∑ a ∈ (sosMixedEnvelopes_localSummandEquiv S P hPφ hPψ F
          hfaceφ hfaceψ hFφ hFψ B).1,
        if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
          (sosBaseAtomFootprint a.1).card else 0 := by
      change (∑ a ∈ B.1,
          if ((sosBaseAtomFootprint (e a).1).card : ℝ) / Real.sqrt β ≤
              (e a).1.1.excess then (sosBaseAtomFootprint (e a).1).card else 0) =
        ∑ a ∈ B.1.map e.toEmbedding,
          if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
            (sosBaseAtomFootprint a.1).card else 0
      simp only [Finset.sum_map, Equiv.toEmbedding_apply]

/-- Restricting a finite family of atoms to the subtype whose selected patterns lie in `P`
preserves its actual connected-summand test. -/
theorem sosMixedEnvelopes_localizeSummandPattern_eq
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (SosEnlargedBaseAtom φ hφ))
    (hF : ∀ a ∈ F, ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P) :
    EnlargedGas.mixedFamilyPattern
        (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
          sosBaseAtomPattern S a.1)
        (F.subtype fun a => ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P) =
      EnlargedGas.mixedFamilyPattern (sosBaseAtomPattern S) F := by
  classical
  ext t
  simp only [EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, ht⟩
    exact ⟨a.1, Finset.mem_subtype.mp ha, ht⟩
  · rintro ⟨a, ha, ht⟩
    exact ⟨⟨a, hF a ha⟩, Finset.mem_subtype.mpr ha, ht⟩

theorem sosMixedEnvelopes_localizeIsSummand_iff
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (SosEnlargedBaseAtom φ hφ))
    (hF : ∀ a ∈ F, ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P) :
    EnlargedGas.IsSummand sosBaseAtomFootprint (sosBaseAtomPattern S) F ↔
      EnlargedGas.IsSummand
        (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
          sosBaseAtomFootprint a.1)
        (fun a => sosBaseAtomPattern S a.1) (F.subtype fun a =>
          ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P) := by
  classical
  let p : SosEnlargedBaseAtom φ hφ → Prop := fun a =>
    ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P
  let F' := F.subtype p
  let e : (↥F) ≃ ↥F' :=
    { toFun := fun a => ⟨⟨a.1, hF a.1 a.2⟩, Finset.mem_subtype.mpr a.2⟩
      invFun := fun a => ⟨a.1.1, Finset.mem_subtype.mp a.2⟩
      left_inv := by intro a; apply Subtype.ext; rfl
      right_inv := by
        intro a
        apply Subtype.ext
        apply Subtype.ext
        rfl }
  have hcompat :
      EnlargedGas.Compatible sosBaseAtomFootprint F ↔
        EnlargedGas.Compatible
          (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
            sosBaseAtomFootprint a.1) F' := by
    unfold EnlargedGas.Compatible
    constructor
    · intro h a ha b hb hab
      have hdisj : Disjoint (sosBaseAtomFootprint a.1) (sosBaseAtomFootprint b.1) :=
        h (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)
          (fun heq => hab (Subtype.ext heq))
      exact hdisj
    · intro h a ha b hb hab
      let a' : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) := ⟨a, hF a ha⟩
      let b' : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) := ⟨b, hF b hb⟩
      have ha' : a' ∈ F' := Finset.mem_subtype.mpr ha
      have hb' : b' ∈ F' := Finset.mem_subtype.mpr hb
      have hab' : a' ≠ b' := by
        intro heq
        apply hab
        exact congrArg Subtype.val heq
      have hdisj' := h ha' hb' hab'
      have hdisj : Disjoint (sosBaseAtomFootprint a) (sosBaseAtomFootprint b) := by
        simpa [a', b'] using hdisj'
      exact hdisj
  have hgraph :
      (EnlargedGas.overlapGraph
        (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)).induce
          (F : Set (SosEnlargedBaseAtom φ hφ)) ≃g
        (EnlargedGas.overlapGraph
          (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
            sosBaseAtomPattern S a.1)).induce
              (F' : Set (SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ))) := by
    refine { toEquiv := e, map_rel_iff' := ?_ }
    intro a b
    simp only [SimpleGraph.induce_adj]
    simp only [EnlargedGas.overlapGraph]
    change ((e a).1 ≠ (e b).1 ∧
        ¬ Disjoint (sosBaseAtomPattern S (e a).1.1)
          (sosBaseAtomPattern S (e b).1.1)) ↔
      (a.1 ≠ b.1 ∧ ¬ Disjoint (sosBaseAtomPattern S a.1) (sosBaseAtomPattern S b.1))
    constructor
    · rintro ⟨hne, hdisj⟩
      exact ⟨fun heq => hne (congrArg Subtype.val (congrArg e (Subtype.ext heq))), hdisj⟩
    · rintro ⟨hne, hdisj⟩
      exact ⟨fun heq => hne
        (congrArg Subtype.val (e.injective (Subtype.ext heq))), hdisj⟩
  have hpattern := sosMixedEnvelopes_localizeSummandPattern_eq S P F hF
  unfold EnlargedGas.IsSummand
  constructor
  · rintro ⟨⟨a, ha⟩, hc, hconn⟩
    refine ⟨⟨⟨a, hF a ha⟩, Finset.mem_subtype.mpr ha⟩, hcompat.mp hc, ?_⟩
    exact hgraph.connected_iff.mp hconn
  · rintro ⟨⟨a, ha⟩, hc, hconn⟩
    have haF : a.1 ∈ F := Finset.mem_subtype.mp ha
    refine ⟨⟨a.1, haF⟩, hcompat.mpr hc, ?_⟩
    exact hgraph.connected_iff.mpr hconn

/-- Every summand over `P` consists of atoms in the local carrier. -/
theorem sosMixedEnvelopes_summandAtomPattern_subset
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber sosBaseAtomFootprint (sosBaseAtomPattern S) P)
    (a : SosEnlargedBaseAtom φ hφ) (ha : a ∈ B.1) :
    ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P := by
  intro t ht
  have hmem : t ∈ EnlargedGas.mixedFamilyPattern (sosBaseAtomPattern S) B.1 :=
    Finset.mem_biUnion.mpr ⟨a, ha, ht⟩
  rw [B.2.2] at hmem
  exact hmem

/-- The coefficient's global atom summands and the finite local summands are equivalent.
The reverse map is inclusion of the local atom subtype, so this is an exact carrier
identification rather than a truncation of the source coefficient. -/
noncomputable def sosMixedEnvelopes_localizeSummandEquiv
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P ≃
      EnlargedGas.SummandFiber
        (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
          sosBaseAtomFootprint a.1)
        (fun a => sosBaseAtomPattern S a.1) P := by
  classical
  let p : SosEnlargedBaseAtom φ hφ → Prop := fun a =>
    ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P
  refine
    { toFun := fun B => ⟨B.1.subtype p, ?_⟩
      invFun := fun B => ⟨B.1.map (Function.Embedding.subtype p), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have hF := fun a ha => sosMixedEnvelopes_summandAtomPattern_subset S P B a ha
    have hsum := sosMixedEnvelopes_localizeIsSummand_iff S P B.1 hF
    refine ⟨hsum.mp B.2.1, ?_⟩
    rw [sosMixedEnvelopes_localizeSummandPattern_eq S P B.1 hF]
    exact B.2.2
  · let F := B.1.map (Function.Embedding.subtype p)
    have hF : ∀ a ∈ F, p a := by
      intro a ha
      exact Finset.property_of_mem_map_subtype B.1 ha
    have hsum := sosMixedEnvelopes_localizeIsSummand_iff S P F hF
    have hback : F.subtype p = B.1 := by
      apply Finset.map_injective (Function.Embedding.subtype p)
      simpa [F] using
        Finset.subtype_map_of_mem (p := p) (s := F) hF
    have hsumLocal :
        EnlargedGas.IsSummand
          (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
            sosBaseAtomFootprint a.1)
          (fun a => sosBaseAtomPattern S a.1) (F.subtype p) := by
      rw [hback]
      exact B.2.1
    refine ⟨hsum.mpr hsumLocal, ?_⟩
    have hlocal := sosMixedEnvelopes_localizeSummandPattern_eq S P F hF
    calc
      EnlargedGas.mixedFamilyPattern (sosBaseAtomPattern S) F =
          EnlargedGas.mixedFamilyPattern
            (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
              sosBaseAtomPattern S a.1) B.1 := by rw [← hlocal, hback]
      _ = P := B.2.2
  · intro B
    apply Subtype.ext
    dsimp [p]
    exact Finset.subtype_map_of_mem (p := p) (s := B.1)
      (fun a ha => sosMixedEnvelopes_summandAtomPattern_subset S P B a ha)
  · intro B
    apply Subtype.ext
    apply Finset.map_injective (Function.Embedding.subtype p)
    have hF : ∀ a ∈ B.1.map (Function.Embedding.subtype p), p a := by
      intro a ha
      exact Finset.property_of_mem_map_subtype B.1 ha
    simpa using Finset.subtype_map_of_mem (p := p)
      (s := B.1.map (Function.Embedding.subtype p)) hF

/-- The finite product of base-atom weights is unchanged by localizing its summand. -/
theorem sosMixedEnvelopes_localizeSummandEquiv_weight
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    (∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess))) =
      ∏ a ∈ (sosMixedEnvelopes_localizeSummandEquiv S P B).1,
        ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := by
  classical
  let p : SosEnlargedBaseAtom φ hφ → Prop := fun a =>
    ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P
  let w : SosEnlargedBaseAtom φ hφ → ENNReal := fun a =>
    ENNReal.ofReal (Real.exp (-β * a.1.excess))
  change B.1.prod w = (B.1.subtype p).prod (fun a => w a.1)
  symm
  apply Finset.prod_subtype_of_mem
  intro a ha
  exact sosMixedEnvelopes_summandAtomPattern_subset S P B a ha

/-- Reindex the full enlarged coefficient between references with a shared lifted pattern
slice. -/
theorem sosMixedEnvelopes_localCoefficient_eq
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P := by
  classical
  let Aφ := EnlargedGas.SummandFiber
    (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
    (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P
  let Aψ := EnlargedGas.SummandFiber
    (sosBaseAtomFootprint (φ := ψ) (hφ := hψ))
    (sosBaseAtomPattern (φ := ψ) (hφ := hψ) S) P
  let Lφ := EnlargedGas.SummandFiber
    (fun a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) =>
      sosBaseAtomFootprint a.1)
    (fun a => sosBaseAtomPattern S a.1) P
  let Lψ := EnlargedGas.SummandFiber
    (fun a : SosMixedLocalBaseAtom S P (φ := ψ) (hφ := hψ) =>
      sosBaseAtomFootprint a.1)
    (fun a => sosBaseAtomPattern S a.1) P
  let eφ := sosMixedEnvelopes_localizeSummandEquiv
    (φ := φ) (hφ := hφ) S P
  let eψ := sosMixedEnvelopes_localizeSummandEquiv (φ := ψ) (hφ := hψ) S P
  let eLocal := sosMixedEnvelopes_localSummandEquiv S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ
  calc
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
        EnlargedGas.coefficient
          (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
          (sosBaseAtomPattern (φ := φ) (hφ := hφ) S)
          (fun a => ENNReal.ofReal (Real.exp (-β * a.1.excess))) P :=
      sosEnlargedCoefficients_eq_atomCoefficient (φ := φ) (hφ := hφ) S P
    _ = EnlargedGas.coefficient
          (sosBaseAtomFootprint (φ := ψ) (hφ := hψ))
          (sosBaseAtomPattern (φ := ψ) (hφ := hψ) S)
          (fun a => ENNReal.ofReal (Real.exp (-β * a.1.excess))) P := by
      change (∑' B : Aφ,
          ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess))) =
        (∑' B : Aψ,
          ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)))
      calc
        _ = ∑' B : Lφ, ∏ a ∈ B.1,
            ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := by
          calc
            _ = ∑' B : Aφ, ∏ a ∈ (eφ B).1,
                ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := by
              apply tsum_congr
              intro B
              exact sosMixedEnvelopes_localizeSummandEquiv_weight S P B
            _ = _ := eφ.tsum_eq (fun B : Lφ =>
              ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess)))
        _ = ∑' B : Lφ, ∏ a ∈ (eLocal B).1,
            ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := by
          apply tsum_congr
          intro B
          exact sosMixedEnvelopes_localSummandEquiv_weight S P hPφ hPψ F
            hfaceφ hfaceψ hFφ hFψ B
        _ = ∑' B : Lψ, ∏ a ∈ B.1,
            ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) :=
          eLocal.tsum_eq (fun B : Lψ =>
            ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess)))
        _ = ∑' B : Aψ, ∏ a ∈ B.1,
            ENNReal.ofReal (Real.exp (-β * a.1.excess)) := by
          symm
          calc
        _ = ∑' B : Aψ, ∏ a ∈ (eψ B).1,
                ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := by
              apply tsum_congr
              intro B
              exact sosMixedEnvelopes_localizeSummandEquiv_weight
                (φ := ψ) (hφ := hψ) S P B
            _ = _ := eψ.tsum_eq (fun B : Lψ =>
              ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess)))
    _ = sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P :=
      (sosEnlargedCoefficients_eq_atomCoefficient (φ := ψ) (hφ := hψ) S P).symm

/-- Each canonical atom records exactly one connected history component. -/
theorem sosMixedEnvelopes_componentAtom_footprint_excess
    {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosBaseAtomFootprint (sosEnlargedComponentAtom h C) =
        sosStackCoverComponentPeriodicTiles h C ∧
      (sosEnlargedComponentAtom h C).1.excess = sosComponentTotalExcess h C := by
  let a := sosEnlargedComponentAtom h C
  have hconn := sosGrouping_singleComponent_connected h C
  letI : Subsingleton (historyOverlapGraph a.1).ConnectedComponent :=
    hconn.preconnected.subsingleton_connectedComponent
  have hcomponent : sosBaseAtomComponent a = sosEnlargedIsolatedComponent h C :=
    Subsingleton.elim _ _
  constructor
  · change sosStackCoverComponentPeriodicTiles a.1 (sosBaseAtomComponent a) = _
    rw [hcomponent]
    exact sosEnlargedIsolatedComponent_tiles h C
  · change (sosGrouping_componentHistory h C).1.excess = _
    exact sosGrouping_componentHistory_excess h C

/-- The high-excess footprint score of a finite family of canonical base atoms. -/
noncomputable def sosMixedEnvelopesAtomHighExcessScore
    {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (β : ℝ) (F : Finset (SosEnlargedBaseAtom φ hφ)) : ℝ :=
  (∑ a ∈ F,
    if ((sosBaseAtomFootprint a).card : ℝ) / Real.sqrt β ≤ a.1.excess then
      (sosBaseAtomFootprint a).card else 0 : ℕ)

/-- The high-excess footprint sum is the corresponding sum over the canonical atoms of a
history. -/
theorem sosMixedEnvelopes_highExcessFootprintSize_eq_atoms
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosEnlargedHighExcessFootprintSize β h =
      sosMixedEnvelopesAtomHighExcessScore β (sosHistory_baseAtomEquiv h).1 := by
  classical
  let F := (sosHistory_baseAtomEquiv h).1
  let e := sosHistory_baseAtomIndexEquiv h
  let score : F → ℕ := fun a =>
    if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
      sosBaseAtomFootprint a.1 |>.card else 0
  have hsum :
      (∑ C : (historyOverlapGraph h).ConnectedComponent,
        if ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
            sosComponentTotalExcess h C then
          (sosStackCoverComponentPeriodicTiles h C).card else 0) =
      ∑ a ∈ F,
        if ((sosBaseAtomFootprint a).card : ℝ) / Real.sqrt β ≤ a.1.excess then
          (sosBaseAtomFootprint a).card else 0 := by
    calc
      _ = ∑ C : (historyOverlapGraph h).ConnectedComponent, score (e C) := by
        apply Finset.sum_congr rfl
        intro C hC
        have hdata := sosMixedEnvelopes_componentAtom_footprint_excess h C
        have hval : (e C).1 = sosEnlargedComponentAtom h C := rfl
        simp only [score, hval, hdata.1, hdata.2]
      _ = ∑ a : F, score a := e.sum_comp score
      _ = ∑ a ∈ F,
            if ((sosBaseAtomFootprint a).card : ℝ) / Real.sqrt β ≤ a.1.excess then
              (sosBaseAtomFootprint a).card else 0 :=
        Finset.sum_coe_sort F
          (fun a => if ((sosBaseAtomFootprint a).card : ℝ) / Real.sqrt β ≤ a.1.excess then
            (sosBaseAtomFootprint a).card else 0)
  unfold sosEnlargedHighExcessFootprintSize sosMixedEnvelopesAtomHighExcessScore
  exact_mod_cast hsum

/-- The corresponding high-excess count for a finite family in the localized atom carrier. -/
noncomputable def sosMixedEnvelopesLocalAtomHighExcessScore
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (F : Finset (SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ))) : ℝ :=
  (∑ a ∈ F,
    if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
      (sosBaseAtomFootprint a.1).card else 0 : ℕ)

/-- Localization only adds the proof that an atom's selected tiles lie in `P`, so it does not
change the high-excess score. -/
theorem sosMixedEnvelopes_localizeSummandEquiv_highExcessScore
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    sosMixedEnvelopesAtomHighExcessScore β B.1 =
      sosMixedEnvelopesLocalAtomHighExcessScore S P
        (sosMixedEnvelopes_localizeSummandEquiv S P B).1 := by
  classical
  let p : SosEnlargedBaseAtom φ hφ → Prop := fun a =>
    ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P
  unfold sosMixedEnvelopesAtomHighExcessScore sosMixedEnvelopesLocalAtomHighExcessScore
  apply congrArg (fun x : ℕ => (x : ℝ))
  change (∑ a ∈ B.1,
      if ((sosBaseAtomFootprint a).card : ℝ) / Real.sqrt β ≤ a.1.excess then
        (sosBaseAtomFootprint a).card else 0) =
    ∑ a ∈ B.1.subtype p,
      if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
        (sosBaseAtomFootprint a.1).card else 0
  symm
  refine Finset.sum_subtype_of_mem
    (f := fun a : SosEnlargedBaseAtom φ hφ =>
      if ((sosBaseAtomFootprint a).card : ℝ) / Real.sqrt β ≤ a.1.excess then
        (sosBaseAtomFootprint a).card else 0) ?_
  intro a ha
  exact sosMixedEnvelopes_summandAtomPattern_subset S P B a ha

/-- The actual history represented by a compatible base-atom summand. -/
noncomputable def sosMixedEnvelopes_historyOfSummand
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    twoStepHistory n Θ₁ Θ₂ φ hφ :=
  (sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)).symm
    ⟨B.1, B.2.1.2.1⟩

/-- Its canonical atom family is exactly the summand's finite atom set. -/
theorem sosMixedEnvelopes_historyOfSummand_atoms
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    (sosHistory_baseAtomEquiv
      (sosMixedEnvelopes_historyOfSummand S P B)).1 = B.1 := by
  let e := sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨B.1, B.2.1.2.1⟩)

/-- A summand's reconstructed history passes the original connectedness and union test. -/
theorem sosMixedEnvelopes_historyOfSummand_included
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    sosEnlargedSummandIncluded S (sosMixedEnvelopes_historyOfSummand S P B) P := by
  apply (sosEnlargedSummandIncluded_iff_atoms S
    (sosMixedEnvelopes_historyOfSummand S P B) P).2
  rw [sosMixedEnvelopes_historyOfSummand_atoms]
  exact ⟨B.2.1.1, ⟨B.2.1.2.2, B.2.2⟩⟩

/-- The thin test of the reconstructed history is its finite atom high-excess score. -/
theorem sosMixedEnvelopes_historyOfSummand_isThin_iff
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    sosEnlargedSummandIsThin β (sosMixedEnvelopes_historyOfSummand S P B) P ↔
      historyThinThreshold β * (P.card : ℝ) ≤
        sosMixedEnvelopesAtomHighExcessScore β B.1 := by
  unfold sosEnlargedSummandIsThin
  rw [sosMixedEnvelopes_highExcessFootprintSize_eq_atoms,
    sosMixedEnvelopes_historyOfSummand_atoms]

/-- The histories contributing to a coefficient and its compatible connected atom summands
are in bijection. -/
noncomputable def sosMixedEnvelopes_historySummandEquiv
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ // sosEnlargedSummandIncluded S h P} ≃
      EnlargedGas.SummandFiber
        (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
        (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P where
  toFun h := by
    let e := sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)
    have hi := (sosEnlargedSummandIncluded_iff_atoms S h.1 P).mp h.2
    refine ⟨(e h.1).1, ?_⟩
    exact ⟨⟨hi.1, ⟨(e h.1).2, hi.2.1⟩⟩, hi.2.2⟩
  invFun B :=
    ⟨sosMixedEnvelopes_historyOfSummand S P B,
      sosMixedEnvelopes_historyOfSummand_included S P B⟩
  left_inv h := by
    apply Subtype.ext
    exact (sosHistory_baseAtomEquiv (φ := φ) (hφ := hφ)).symm_apply_apply h.1
  right_inv B := by
    apply Subtype.ext
    exact sosMixedEnvelopes_historyOfSummand_atoms S P B

/-- The thin predicate read from a finite atom summand. -/
def sosMixedEnvelopesAtomSummandIsThin
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) : Prop :=
  historyThinThreshold β * (P.card : ℝ) ≤
    sosMixedEnvelopesAtomHighExcessScore β B.1

/-- Reindex the thin history sum by the actual compatible connected base-atom summands. -/
theorem sosMixedEnvelopes_thinCoefficient_summandTsum
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      ∑' B : EnlargedGas.SummandFiber
          (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
          (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
        if sosMixedEnvelopesAtomSummandIsThin S P B then
          ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0 := by
  classical
  let A : Set (twoStepHistory n Θ₁ Θ₂ φ hφ) :=
    {h | sosEnlargedSummandIncluded S h P}
  let e := sosMixedEnvelopes_historySummandEquiv
    (φ := φ) (hφ := hφ) S P
  unfold sosEnlargedThinCoefficient
  calc
    _ = ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosEnlargedSummandIncluded S h P then
          if sosEnlargedSummandIsThin β h P then
            sosEnlargedCoefficientWeight β h else 0 else 0 := by
      apply tsum_congr
      intro h
      by_cases hi : sosEnlargedSummandIncluded S h P <;> simp [hi]
    _ = ∑' h : A,
        if sosEnlargedSummandIsThin β h.1 P then
          sosEnlargedCoefficientWeight β h.1 else 0 := by
      simpa only [A, Set.indicator, Set.mem_setOf_eq] using
        (tsum_subtype A (fun h => if sosEnlargedSummandIsThin β h P then
          sosEnlargedCoefficientWeight β h else 0)).symm
    _ = ∑' B : EnlargedGas.SummandFiber
          (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
          (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
        if sosMixedEnvelopesAtomSummandIsThin S P B then
          ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0 := by
      calc
        _ = ∑' B : EnlargedGas.SummandFiber
              (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
              (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
            if sosEnlargedSummandIsThin β
                (sosMixedEnvelopes_historyOfSummand S P B) P then
              sosEnlargedCoefficientWeight β
                (sosMixedEnvelopes_historyOfSummand S P B) else 0 :=
          (e.symm.tsum_eq _).symm
        _ = _ := by
          apply tsum_congr
          intro B
          have hthin := sosMixedEnvelopes_historyOfSummand_isThin_iff S P B
          have hweight := sosHistory_baseAtomEquiv_weight β
            (sosMixedEnvelopes_historyOfSummand S P B)
          rw [sosMixedEnvelopes_historyOfSummand_atoms] at hweight
          simp only [sosEnlargedCoefficientWeight]
          rw [hweight]
          simp [sosMixedEnvelopesAtomSummandIsThin, hthin]

/-- Reindex the complementary fat history sum by the same actual atom summands. -/
theorem sosMixedEnvelopes_fatCoefficient_summandTsum
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      ∑' B : EnlargedGas.SummandFiber
          (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
          (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
        if ¬ sosMixedEnvelopesAtomSummandIsThin S P B then
          ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0 := by
  classical
  let A : Set (twoStepHistory n Θ₁ Θ₂ φ hφ) :=
    {h | sosEnlargedSummandIncluded S h P}
  let e := sosMixedEnvelopes_historySummandEquiv
    (φ := φ) (hφ := hφ) S P
  unfold sosEnlargedFatCoefficient
  calc
    _ = ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosEnlargedSummandIncluded S h P then
          if ¬ sosEnlargedSummandIsThin β h P then
            sosEnlargedCoefficientWeight β h else 0 else 0 := by
      apply tsum_congr
      intro h
      by_cases hi : sosEnlargedSummandIncluded S h P <;> simp [hi]
    _ = ∑' h : A,
        if ¬ sosEnlargedSummandIsThin β h.1 P then
          sosEnlargedCoefficientWeight β h.1 else 0 := by
      simpa only [A, Set.indicator, Set.mem_setOf_eq] using
        (tsum_subtype A (fun h => if ¬ sosEnlargedSummandIsThin β h P then
          sosEnlargedCoefficientWeight β h else 0)).symm
    _ = ∑' B : EnlargedGas.SummandFiber
          (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
          (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
        if ¬ sosMixedEnvelopesAtomSummandIsThin S P B then
          ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0 := by
      calc
        _ = ∑' B : EnlargedGas.SummandFiber
              (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
              (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
            if ¬ sosEnlargedSummandIsThin β
                (sosMixedEnvelopes_historyOfSummand S P B) P then
              sosEnlargedCoefficientWeight β
                (sosMixedEnvelopes_historyOfSummand S P B) else 0 :=
          (e.symm.tsum_eq _).symm
        _ = _ := by
          apply tsum_congr
          intro B
          have hthin := sosMixedEnvelopes_historyOfSummand_isThin_iff S P B
          have hweight := sosHistory_baseAtomEquiv_weight β
            (sosMixedEnvelopes_historyOfSummand S P B)
          rw [sosMixedEnvelopes_historyOfSummand_atoms] at hweight
          simp only [sosEnlargedCoefficientWeight]
          rw [hweight]
          simp [sosMixedEnvelopesAtomSummandIsThin, hthin]

/-- Reindex global summands through localization, the shared face slice, and its inverse. -/
noncomputable def sosMixedEnvelopes_sharedPatternSummandEquiv
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1) :
    EnlargedGas.SummandFiber
        (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
        (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P ≃
      EnlargedGas.SummandFiber
        (sosBaseAtomFootprint (φ := ψ) (hφ := hψ))
        (sosBaseAtomPattern (φ := ψ) (hφ := hψ) S) P := by
  exact (sosMixedEnvelopes_localizeSummandEquiv
      (φ := φ) (hφ := hφ) S P).trans
    ((sosMixedEnvelopes_localSummandEquiv S P hPφ hPψ F
      hfaceφ hfaceψ hFφ hFψ).trans
      (sosMixedEnvelopes_localizeSummandEquiv
        (φ := ψ) (hφ := hψ) S P).symm)

/-- The composite summand equivalence preserves the complete high-excess footprint score. -/
theorem sosMixedEnvelopes_sharedPatternSummandEquiv_highExcessScore
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    sosMixedEnvelopesAtomHighExcessScore β B.1 =
      sosMixedEnvelopesAtomHighExcessScore β
        (sosMixedEnvelopes_sharedPatternSummandEquiv S P hPφ hPψ F
          hfaceφ hfaceψ hFφ hFψ B).1 := by
  let eφ := sosMixedEnvelopes_localizeSummandEquiv
    (φ := φ) (hφ := hφ) S P
  let eL := sosMixedEnvelopes_localSummandEquiv S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ
  let eψ := sosMixedEnvelopes_localizeSummandEquiv
    (φ := ψ) (hφ := hψ) S P
  let Bmid := eL (eφ B)
  let Bψ := eψ.symm Bmid
  have hφScore := sosMixedEnvelopes_localizeSummandEquiv_highExcessScore S P B
  have hLocalScore := sosMixedEnvelopes_localSummandEquiv_highExcessScore
    S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ (eφ B)
  have hψScore := sosMixedEnvelopes_localizeSummandEquiv_highExcessScore
    (φ := ψ) (hφ := hψ) S P Bψ
  have hψInv : eψ Bψ = Bmid := eψ.apply_symm_apply Bmid
  have hLocalScoreNat :
      (∑ a ∈ (eφ B).1,
        if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
          (sosBaseAtomFootprint a.1).card else 0) =
      ∑ a ∈ Bmid.1,
        if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
          (sosBaseAtomFootprint a.1).card else 0 := by
    simpa only [Bmid, eL] using hLocalScore
  have hLocalScore' :
      sosMixedEnvelopesLocalAtomHighExcessScore S P (eφ B).1 =
        sosMixedEnvelopesLocalAtomHighExcessScore S P Bmid.1 := by
    change (↑(∑ a ∈ (eφ B).1,
        if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
          (sosBaseAtomFootprint a.1).card else 0 : ℕ) : ℝ) =
      ↑(∑ a ∈ Bmid.1,
        if ((sosBaseAtomFootprint a.1).card : ℝ) / Real.sqrt β ≤ a.1.1.excess then
          (sosBaseAtomFootprint a.1).card else 0 : ℕ)
    exact congrArg (fun m : ℕ => (m : ℝ)) hLocalScoreNat
  have hψScore' :
      sosMixedEnvelopesLocalAtomHighExcessScore S P Bmid.1 =
        sosMixedEnvelopesAtomHighExcessScore β Bψ.1 := by
    simpa only [eψ, hψInv] using hψScore.symm
  calc
    _ = sosMixedEnvelopesLocalAtomHighExcessScore S P (eφ B).1 := hφScore
    _ = sosMixedEnvelopesLocalAtomHighExcessScore S P Bmid.1 := hLocalScore'
    _ = sosMixedEnvelopesAtomHighExcessScore β Bψ.1 := hψScore'

/-- The composite summand equivalence preserves the Boltzmann product weight. -/
theorem sosMixedEnvelopes_sharedPatternSummandEquiv_weight
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (B : EnlargedGas.SummandFiber
      (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
      (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P) :
    (∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess))) =
      ∏ a ∈ (sosMixedEnvelopes_sharedPatternSummandEquiv S P hPφ hPψ F
        hfaceφ hfaceψ hFφ hFψ B).1,
        ENNReal.ofReal (Real.exp (-β * a.1.excess)) := by
  let eφ := sosMixedEnvelopes_localizeSummandEquiv
    (φ := φ) (hφ := hφ) S P
  let eL := sosMixedEnvelopes_localSummandEquiv S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ
  let eψ := sosMixedEnvelopes_localizeSummandEquiv
    (φ := ψ) (hφ := hψ) S P
  let Bmid := eL (eφ B)
  let Bψ := eψ.symm Bmid
  have hφWeight := sosMixedEnvelopes_localizeSummandEquiv_weight S P B
  have hLocalWeight := sosMixedEnvelopes_localSummandEquiv_weight
    S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ (eφ B)
  have hψWeight := sosMixedEnvelopes_localizeSummandEquiv_weight
    (φ := ψ) (hφ := hψ) S P Bψ
  have hψInv : eψ Bψ = Bmid := eψ.apply_symm_apply Bmid
  have hLocalWeight' :
      (∏ a ∈ (eφ B).1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess))) =
        ∏ a ∈ Bmid.1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := by
    simpa only [Bmid, eL] using hLocalWeight
  have hψWeight' :
      (∏ a ∈ Bmid.1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess))) =
        ∏ a ∈ Bψ.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) := by
    simpa only [eψ, hψInv] using hψWeight.symm
  calc
    _ = ∏ a ∈ (eφ B).1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := hφWeight
    _ = ∏ a ∈ Bmid.1, ENNReal.ofReal (Real.exp (-β * a.1.1.excess)) := hLocalWeight'
    _ = ∏ a ∈ Bψ.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) := hψWeight'

/-- Full local transport preserves the actual thin and fat coefficient sums. -/
theorem sosMixedEnvelopes_localThinFatCoefficient_eq
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1) :
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S P := by
  classical
  let e := sosMixedEnvelopes_sharedPatternSummandEquiv S P hPφ hPψ F
    hfaceφ hfaceψ hFφ hFψ
  constructor
  · rw [sosMixedEnvelopes_thinCoefficient_summandTsum
      (φ := φ) (hφ := hφ) S P,
    sosMixedEnvelopes_thinCoefficient_summandTsum
      (φ := ψ) (hφ := hψ) S P]
    calc
      _ = ∑' B : EnlargedGas.SummandFiber
            (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
            (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
          if sosMixedEnvelopesAtomSummandIsThin S P (e B) then
            ∏ a ∈ (e B).1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0 := by
        apply tsum_congr
        intro B
        have hscore := sosMixedEnvelopes_sharedPatternSummandEquiv_highExcessScore
          S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ B
        have hweight := sosMixedEnvelopes_sharedPatternSummandEquiv_weight
          S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ B
        have hthin : sosMixedEnvelopesAtomSummandIsThin S P B ↔
            sosMixedEnvelopesAtomSummandIsThin S P (e B) := by
          unfold sosMixedEnvelopesAtomSummandIsThin
          rw [hscore]
        by_cases ht : sosMixedEnvelopesAtomSummandIsThin S P B
        · have ht' := hthin.mp ht
          simp only [if_pos ht, if_pos ht']
          exact hweight
        · have ht' : ¬ sosMixedEnvelopesAtomSummandIsThin S P (e B) := by
            intro ht'
            exact ht (hthin.mpr ht')
          simp only [if_neg ht, if_neg ht']
      _ = _ := e.tsum_eq (fun B : EnlargedGas.SummandFiber
            (sosBaseAtomFootprint (φ := ψ) (hφ := hψ))
            (sosBaseAtomPattern (φ := ψ) (hφ := hψ) S) P =>
          if sosMixedEnvelopesAtomSummandIsThin S P B then
            ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0)
  · rw [sosMixedEnvelopes_fatCoefficient_summandTsum
      (φ := φ) (hφ := hφ) S P,
    sosMixedEnvelopes_fatCoefficient_summandTsum
      (φ := ψ) (hφ := hψ) S P]
    calc
      _ = ∑' B : EnlargedGas.SummandFiber
            (sosBaseAtomFootprint (φ := φ) (hφ := hφ))
            (sosBaseAtomPattern (φ := φ) (hφ := hφ) S) P,
          if ¬ sosMixedEnvelopesAtomSummandIsThin S P (e B) then
            ∏ a ∈ (e B).1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0 := by
        apply tsum_congr
        intro B
        have hscore := sosMixedEnvelopes_sharedPatternSummandEquiv_highExcessScore
          S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ B
        have hweight := sosMixedEnvelopes_sharedPatternSummandEquiv_weight
          S P hPφ hPψ F hfaceφ hfaceψ hFφ hFψ B
        have hthin : sosMixedEnvelopesAtomSummandIsThin S P B ↔
            sosMixedEnvelopesAtomSummandIsThin S P (e B) := by
          unfold sosMixedEnvelopesAtomSummandIsThin
          rw [hscore]
        by_cases ht : sosMixedEnvelopesAtomSummandIsThin S P B
        · have ht' : sosMixedEnvelopesAtomSummandIsThin S P (e B) := hthin.mp ht
          have hsnot : ¬¬ sosMixedEnvelopesAtomSummandIsThin S P B :=
            fun hnot => hnot ht
          have ht'not : ¬¬ sosMixedEnvelopesAtomSummandIsThin S P (e B) :=
            fun hnot => hnot ht'
          simp only [if_neg hsnot, if_neg ht'not]
        · have ht' : ¬ sosMixedEnvelopesAtomSummandIsThin S P (e B) := by
            intro ht'
            exact ht (hthin.mpr ht')
          simp only [if_pos ht, if_pos ht']
          exact hweight
      _ = _ := e.tsum_eq (fun B : EnlargedGas.SummandFiber
            (sosBaseAtomFootprint (φ := ψ) (hφ := hψ))
            (sosBaseAtomPattern (φ := ψ) (hφ := hψ) S) P =>
          if ¬ sosMixedEnvelopesAtomSummandIsThin S P B then
            ∏ a ∈ B.1, ENNReal.ofReal (Real.exp (-β * a.1.excess)) else 0)

end
end TiltedIsing.Impl.Sos
end
