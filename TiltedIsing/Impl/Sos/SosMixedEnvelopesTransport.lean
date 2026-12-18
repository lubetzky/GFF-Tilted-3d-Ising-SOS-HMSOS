-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocality
public import TiltedIsing.Impl.Sos.SosPositiveLocalityEquiv
public import TiltedIsing.Impl.Lozenge.GeometryTilingClosureTest
public import TiltedIsing.Impl.Lozenge.GeometryStackReindex

import TiltedIsing.Impl.Sos.PositiveGroupingNodeStateExt

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

local instance sosMixedTransportTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Rebasing an already rebased inner state is determined by its values on the defect support.
The first reference disappears from the resulting singleton patch: on the support both defect
states supply the same configuration, and off the support both patches use the final reference
(§3.2.1 [`sec:sos-histories`]). -/
private theorem sosMixed_rebaseInnerDefect_eq_of_support_data
    {n Θ₁ Θ₂ : ℕ+} {H₀ H₁ H₂ : Cube → Bool}
    (hbase : H₀ = H₂)
    (d₀ : AxisTorusDefect n Θ₁ Θ₂ 1 H₂)
    (d₁ : AxisTorusDefect n Θ₁ Θ₂ 1 H₁)
    (hD₁ : IsSosInputSurface d₁.configuration)
    (hH₀periodic : ∃ M : ℕ, H₀ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (hH₀ : IsHMSOSSurface H₀)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d₁.support) → H₀ c = H₁ c)
    (hsupport : d₁.support = d₀.support)
    (hvalues : ∀ c : Cube,
      axisPlanePoint 1 c ∈ axisSupportLift 1 d₀.support →
        d₁.configuration c = d₀.configuration c) :
    HEq (sosRebasedInnerDefect d₁ hD₁ hH₀periodic hH₀ hlocal) d₀ := by
  classical
  let F : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₁) := {d₁}
  have hsep : AxisDefectFamilySeparated F := by
    intro a ha b hb hab q hq r hr
    have ha' : a = d₁ := Finset.mem_singleton.mp ha
    have hb' : b = d₁ := Finset.mem_singleton.mp hb
    subst a
    subst b
    exact (hab rfl).elim
  have hconfig :
      (sosRebasedInnerDefect d₁ hD₁ hH₀periodic hH₀ hlocal).configuration =
        d₀.configuration := by
    change rebaseAxisDefectPatch F hsep H₀ = d₀.configuration
    funext c
    by_cases hc : axisPlanePoint 1 c ∈ axisSupportLift 1 d₀.support
    · rw [carried_rebase_singleton_eq_on_support d₁ hsep c (by simpa [hsupport] using hc)]
      exact hvalues c hc
    · have hc' : (QuotientAddGroup.mk (axisPlanePoint 1 c) :
        AxisSquareTorus n Θ₁ Θ₂ 1) ∉ d₁.support := by
          simpa [axisSupportLift, hsupport] using hc
      rw [carried_rebase_singleton_eq_of_outside_support d₁ hsep c hc']
      calc
        H₀ c = H₂ c := congrFun hbase c
        _ = d₀.configuration c := (axisTorusDefect_eq_off_support d₀ c hc).symm
  apply sosGrouping_innerDefect_heq_of_supported_values hbase
    (sosRebasedInnerDefect d₁ hD₁ hH₀periodic hH₀ hlocal) d₀ ?_ ?_
  · exact hsupport
  · exact fun c hc => congrFun hconfig c

/-- The carrier of one connected history component whose carried faces lie in a prescribed
common pattern. The face labels retain the period offsets on the common lift
(the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
abbrev SosMixedComponentHistoryCarrier
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (P : Set OrientedReferenceFace) :=
  {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
    sosSingleComponentFootprint X ⊆ P}

/-- Split a footprint-contained component history into its exact footprint and the fiber of
component histories carrying that footprint. -/
noncomputable def sosMixedComponentHistory_sigmaEquiv
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (P : Set OrientedReferenceFace) :
    SosMixedComponentHistoryCarrier φ hφ P ≃
      Σ Q : {Q : Set OrientedReferenceFace // Q ⊆ P},
        {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
          sosSingleComponentFootprint X = Q.1} where
  toFun X := ⟨⟨sosSingleComponentFootprint X.1, X.2⟩, ⟨X.1, rfl⟩⟩
  invFun X := ⟨X.2.1, by
    rw [X.2.2]
    exact X.1.2⟩
  left_inv X := by
    apply Subtype.ext
    rfl
  right_inv X := by
    rcases X with ⟨⟨Q, hQP⟩, ⟨Y, hYQ⟩⟩
    cases hYQ
    rfl

/-- Transport the exact-footprint fiber between two references by the proved SOS locality
equivalence. -/
noncomputable def sosMixedComponentHistory_fiberEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {P : Set OrientedReferenceFace}
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (Q : {Q : Set OrientedReferenceFace // Q ⊆ P}) :
    {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
      sosSingleComponentFootprint X = Q.1} ≃
    {Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ //
      sosSingleComponentFootprint Y = Q.1} :=
  sosPositiveLocality_footprintHistoryEquiv Q.1
    (fun q hq => hφP (Q.2 hq))
    (fun q hq => hψP (Q.2 hq))

/-- All footprint-contained one-component histories over the two references are equivalent.
The proof first records each component's actual footprint, then applies the existing inverse
transport on the fiber over that footprint (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosMixedEnvelopes_componentHistoryEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    SosMixedComponentHistoryCarrier φ hφ P ≃
      SosMixedComponentHistoryCarrier ψ hψ P :=
  (sosMixedComponentHistory_sigmaEquiv φ hφ P).trans
    ((Equiv.sigmaCongrRight
      (sosMixedComponentHistory_fiberEquiv
        (hφ := hφ) (hψ := hψ) (P := P) hφP hψP)).trans
      (sosMixedComponentHistory_sigmaEquiv ψ hψ P).symm)

/-- Rebase a single connected history component through its actual carried footprint. Its
component footprint is contained in the common pattern, so every local column used by the
transport lies in both reference surfaces (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosMixedEnvelopes_transportComponentHistory
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {P : Set OrientedReferenceFace}
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedComponentHistoryCarrier φ hφ P) :
    SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ := by
  let Q := sosSingleComponentFootprint X.1
  have hψQ : Q ⊆ orientedReferenceFaces ψ.1 := fun q hq => hψP (X.2 hq)
  exact sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X.1 Q rfl hψQ

/-- The fiberwise equivalence has the same component-history transport as its forward map. -/
theorem sosMixedEnvelopes_componentHistoryEquiv_apply
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {P : Set OrientedReferenceFace}
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedComponentHistoryCarrier φ hφ P) :
    (sosMixedEnvelopes_componentHistoryEquiv
      (hφ := hφ) (hψ := hψ) P hφP hψP X).1 =
      sosMixedEnvelopes_transportComponentHistory hψP X := by
  let Q : {Q : Set OrientedReferenceFace // Q ⊆ P} :=
    ⟨sosSingleComponentFootprint X.1, X.2⟩
  let e := sosMixedComponentHistory_sigmaEquiv φ hφ P
  change ((Equiv.sigmaCongrRight
      (sosMixedComponentHistory_fiberEquiv
        (hφ := hφ) (hψ := hψ) (P := P) hφP hψP)) (e X)).2.1 = _
  change (sosMixedComponentHistory_fiberEquiv
      (hφ := hφ) (hψ := hψ) (P := P) hφP hψP Q
      ⟨X.1, rfl⟩).1 = _
  rfl

/-- The component transport keeps its carried face set exactly. -/
theorem sosMixedEnvelopes_transportComponentHistory_footprint
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {P : Set OrientedReferenceFace}
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedComponentHistoryCarrier φ hφ P) :
    sosSingleComponentFootprint
        (sosMixedEnvelopes_transportComponentHistory
          (hφ := hφ) (hψ := hψ) hψP X) =
      sosSingleComponentFootprint X.1 := by
  exact sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X.1 _ rfl
      (fun q hq => hψP (X.2 hq))

/-- The component transport preserves the two-step excess allocated to that component. -/
theorem sosMixedEnvelopes_transportComponentHistory_excess
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {P : Set OrientedReferenceFace}
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedComponentHistoryCarrier φ hφ P) :
    (sosMixedEnvelopes_transportComponentHistory
      (hφ := hφ) (hψ := hψ) hψP X).history.excess =
      X.1.history.excess := by
  exact sosPositiveLocality_componentHistoryTransport_excess
    (hφ := hφ) (hψ := hψ) X.1 _ rfl
      (fun q hq => hψP (X.2 hq))

/-- The finite collection carrier for connected histories whose footprints lie in `P`. -/
abbrev SosMixedComponentHistoryCollection
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (P : Set OrientedReferenceFace) :=
  Finset (SosMixedComponentHistoryCarrier φ hφ P)

/-- Transport a finite collection of footprint-contained connected components term by term.
This is the component-family part of the whole-history transport; it does not assert that
inserting the family recovers an arbitrary `twoStepHistory` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
noncomputable def sosMixedEnvelopes_componentCollectionEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    SosMixedComponentHistoryCollection φ hφ P ≃
      SosMixedComponentHistoryCollection ψ hψ P :=
  Equiv.finsetCongr
    (sosMixedEnvelopes_componentHistoryEquiv
      (hφ := hφ) (hψ := hψ) P hφP hψP)

/-- Membership in the transported finite collection is equivalent to membership after applying
the component transport. -/
theorem sosMixedEnvelopes_componentCollectionEquiv_mem
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (F : SosMixedComponentHistoryCollection φ hφ P)
    (X : SosMixedComponentHistoryCarrier φ hφ P) :
    X ∈ F ↔
      sosMixedEnvelopes_componentHistoryEquiv
          (hφ := hφ) (hψ := hψ) P hφP hψP X ∈
        sosMixedEnvelopes_componentCollectionEquiv
          (hφ := hφ) (hψ := hψ) P hφP hψP F := by
  simp [sosMixedEnvelopes_componentCollectionEquiv]

/-- The component-family equivalence preserves the footprint and excess of every member. -/
theorem sosMixedEnvelopes_componentCollectionEquiv_memberData
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedComponentHistoryCarrier φ hφ P) :
    sosSingleComponentFootprint
        (sosMixedEnvelopes_componentHistoryEquiv
          (hφ := hφ) (hψ := hψ) P hφP hψP X).1 =
          sosSingleComponentFootprint X.1 ∧
      (sosMixedEnvelopes_componentHistoryEquiv
        (hφ := hφ) (hψ := hψ) P hφP hψP X).1.history.excess =
          X.1.history.excess := by
  constructor
  · rw [sosMixedEnvelopes_componentHistoryEquiv_apply
      (hφ := hφ) (hψ := hψ) hφP hψP X]
    exact sosMixedEnvelopes_transportComponentHistory_footprint hψP X
  · rw [sosMixedEnvelopes_componentHistoryEquiv_apply
      (hφ := hφ) (hψ := hψ) hφP hψP X]
    exact sosMixedEnvelopes_transportComponentHistory_excess hψP X

/-- Component energy sums agree under the finite collection transport. -/
theorem sosMixedEnvelopes_componentCollectionEquiv_excessSum
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (F : SosMixedComponentHistoryCollection φ hφ P) :
    (∑ X ∈ F,
      (sosMixedEnvelopes_componentHistoryEquiv
        (hφ := hφ) (hψ := hψ) P hφP hψP X).1.history.excess) =
    ∑ X ∈ F, X.1.history.excess := by
  apply Finset.sum_congr rfl
  intro X hX
  exact (sosMixedEnvelopes_componentCollectionEquiv_memberData
    (hφ := hφ) (hψ := hψ) P hφP hψP X).2

/-- The already-established positive-collection estimate controls both enlarged sums. This is
the numerical bound clause of `prop:sos-mixed-envelopes#locality-and-bound`; the cross-reference
locality clause is not asserted here (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_totalAndFat_positiveBudgetBound :
    ∃ C β₀ : ℝ, 0 < C ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) ∧
          sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) :=
  sosEnlargedCoefficients_and_fat_le_positiveBudget

/-! ## Decomposition into all carried components -/

/-- The finite index set of the actual overlap components of a history. The vertex type is
finite because the outer and inner defect carriers are finite (Definition 3.14 [`def:history-footprint`]). -/
noncomputable def sosMixedEnvelopesAllComponentIndices
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    Finset (Interface.historyOverlapGraph h).ConnectedComponent := by
  classical
  letI : Fintype (Interface.historyOverlapGraph h).ConnectedComponent :=
    Fintype.ofFinite _
  exact Finset.univ

/-- Each component index carries its original history and the specified actual overlap
component. -/
noncomputable def sosMixedEnvelopesAllComponentData
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (C : (Interface.historyOverlapGraph h).ConnectedComponent) →
      SosIndependentHistoryComponent n Θ₁ Θ₂ φ hφ :=
  fun C => ⟨h, C⟩

/-- Distinct actual components have disjoint carried reference footprints, so the full component
family meets the insertion compatibility condition. -/
theorem sosMixedEnvelopesAllComponentData_footprintsDisjoint
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ∀ C ∈ sosMixedEnvelopesAllComponentIndices h,
      ∀ D ∈ sosMixedEnvelopesAllComponentIndices h, C ≠ D →
        Disjoint
          (sosIndependentHistoryComponentFootprint
            (sosMixedEnvelopesAllComponentData h C))
          (sosIndependentHistoryComponentFootprint
            (sosMixedEnvelopesAllComponentData h D)) := by
  intro C _ D _ hCD
  exact Interface.historyFootprint_disjoint h C D hCD

/-- The union of the outer families of the one-component restrictions is exactly the original
outer family. -/
theorem sosMixedEnvelopesAllComponentData_outerFamily
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosIndependentOuterFamily (sosMixedEnvelopesAllComponentIndices h)
      (sosMixedEnvelopesAllComponentData h) = h.outerDefects := by
  classical
  ext d
  constructor
  · intro hd
    rcases Finset.mem_biUnion.mp hd with ⟨C, hC, hdC⟩
    change d ∈ sosSelectedOuterSubfamily h (fun C' => C' = C) at hdC
    exact (Finset.mem_filter.mp hdC).1
  · intro hd
    let a : Interface.HistoryOuterDefect h := ⟨d, hd⟩
    let C := (Interface.historyOverlapGraph h).connectedComponentMk (Sum.inl a)
    have hC : C ∈ sosMixedEnvelopesAllComponentIndices h := by
      simp [sosMixedEnvelopesAllComponentIndices]
    refine Finset.mem_biUnion.mpr ⟨C, hC, ?_⟩
    change d ∈ sosSelectedOuterSubfamily h (fun C' => C' = C)
    apply Finset.mem_filter.mpr
    refine ⟨hd, ⟨hd, ?_⟩⟩
    rfl

/-- The intermediate reconstructed from all component outer families is the original
intermediate. This is the first configuration identity in the finite component decomposition
(the proof of Lemma 3.16 [`lem:sos-carried-components`]). -/
theorem sosMixedEnvelopesAllComponentData_intermediate
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosIndependentIntermediate (sosMixedEnvelopesAllComponentIndices h)
      (sosMixedEnvelopesAllComponentData h)
      (sosMixedEnvelopesAllComponentData_footprintsDisjoint h) = h.intermediate := by
  classical
  change combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
      (sosIndependentOuterFamily (sosMixedEnvelopesAllComponentIndices h)
        (sosMixedEnvelopesAllComponentData h))
      (sosIndependentOuterFamily_separated (sosMixedEnvelopesAllComponentIndices h)
        (sosMixedEnvelopesAllComponentData h)
        (sosMixedEnvelopesAllComponentData_footprintsDisjoint h)) = h.intermediate
  calc
    _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 h.outerDefects h.outerSeparated :=
      sosPositiveLocality_combineAxisDefectFamily_eq_of_familyEq _ _ _ _
        (sosMixedEnvelopesAllComponentData_outerFamily h)
    _ = h.intermediate := h.intermediateIsPatch.symm

/-- The canonical insertion of all one-component restrictions of a history. -/
noncomputable def sosMixedEnvelopesAllComponentInsertedHistory
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) : twoStepHistory n Θ₁ Θ₂ φ hφ :=
  sosIndependentInsertedHistory (sosMixedEnvelopesAllComponentIndices h)
    (sosMixedEnvelopesAllComponentData h)
    (sosMixedEnvelopesAllComponentData_footprintsDisjoint h)

/-! The outer family and intermediate patch are reconstructed exactly above. The following
inner-family theorem discharges the last dependent reconstruction field: each component
restriction rebases its inner states to its local intermediate, and insertion rebases those
states again to the full intermediate. Equality on the defect support identifies the resulting
state with the original one. -/

/-- Equality of the four data fields determines a two-step history; all intervening certificates
are propositions and hence proof-irrelevant. This is the dependent record extensionality step for
component reconstruction (the proof of Lemma 3.16 [`lem:sos-carried-components`]). -/
theorem twoStepHistory_eq_of_data_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (a b : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hOuter : a.outerDefects = b.outerDefects)
    (hIntermediate : a.intermediate = b.intermediate)
    (hInner : HEq a.innerDefects b.innerDefects)
    (hFinal : a.finalSurface = b.finalSurface) : a = b := by
  cases a with
  | mk aOuter _ _ aIntermediate _ _ _ _ aInner _ _ aFinal _ _ _ _ =>
    cases b with
    | mk bOuter _ _ bIntermediate _ _ _ _ bInner _ _ bFinal _ _ _ _ =>
      dsimp at hOuter hIntermediate hInner hFinal
      cases hOuter
      cases hIntermediate
      cases hInner
      cases hFinal
      rfl

/-- The canonical insertion of all components has the original outer patch data and
intermediate. The remaining dependent inner-family equality is intentionally not assumed by
this helper (the proof of Lemma 3.16 [`lem:sos-carried-components`]). -/
theorem sosMixedEnvelopesAllComponentInsertedHistory_outerIntermediate
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosMixedEnvelopesAllComponentInsertedHistory h).outerDefects = h.outerDefects ∧
      (sosMixedEnvelopesAllComponentInsertedHistory h).intermediate = h.intermediate := by
  constructor
  · exact sosMixedEnvelopesAllComponentData_outerFamily h
  · exact sosMixedEnvelopesAllComponentData_intermediate h

/-- The inner defects of the insertion of all carried components reconstruct the original inner
family. Each component restriction rebases an original defect to its local intermediate; the
second rebase to the full intermediate has the same singleton patch, since both stages preserve
the defect configuration on its support (§3.2.1 [`sec:sos-histories`]). -/
theorem sosMixedEnvelopesAllComponentInsertedHistory_innerFamily
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HEq (sosMixedEnvelopesAllComponentInsertedHistory h).innerDefects h.innerDefects := by
  classical
  let I := sosMixedEnvelopesAllComponentIndices h
  let X := sosMixedEnvelopesAllComponentData h
  let hd := sosMixedEnvelopesAllComponentData_footprintsDisjoint h
  let hout := sosIndependentOuterFamily_intermediate I X hd
  let hp := Classical.choose hout
  let hm := (Classical.choose_spec hout).1
  have hmid : sosIndependentIntermediate I X hd = h.intermediate :=
    sosMixedEnvelopesAllComponentData_intermediate h
  apply sosGrouping_innerFamily_heq_of_stateMatches hmid
    (sosIndependentRebasedInnerFamily I X hd hp hm) h.innerDefects
  · intro d hdK
    rcases Finset.mem_image.mp hdK with ⟨g, -, rfl⟩
    rcases g with ⟨⟨C, hC⟩, g⟩
    have hgsel : g.1 ∈ sosSelectedRebasedInnerFamily (X C).history
        (fun (C₁ : (Interface.historyOverlapGraph (X C).history).ConnectedComponent) =>
          C₁ = (X C).component) := by
      have hgraw := g.2
      change g.1 ∈ sosSelectedRebasedInnerFamily (X C).history
        (fun (C₁ : (Interface.historyOverlapGraph (X C).history).ConnectedComponent) =>
          C₁ = (X C).component) at hgraw
      exact hgraw
    rcases Finset.mem_image.mp hgsel with ⟨j, -, hj⟩
    let d₀ : HistoryInnerDefect h := j.1
    have hstate : g.1 = sosSelectedInnerRebaseIndex (X C).history
        (fun D => D = (X C).component) j := hj.symm
    have hlocal := sosIndependentIntermediate_eq_on_componentInnerNeighborhood
      I X hd C hC g
    have hD : IsSosInputSurface g.1.configuration :=
      (twoStepHistory_perDefectAdmissible
        (sosIndependentHistoryComponentHistory (X C))).2 g.1 g.2
    have hrebased : HEq (sosIndependentRebasedInnerDefect I X hd hp hm
        ⟨⟨C, hC⟩, g⟩) d₀.val := by
      change HEq (sosRebasedInnerDefect g.1 hD hp hm hlocal) d₀.val
      apply sosMixed_rebaseInnerDefect_eq_of_support_data hmid d₀.val g.1 hD hp hm hlocal
      · rw [hstate]
        exact sosSelectedInnerRebaseIndex_support (X C).history
          (fun D => D = (X C).component) j
      · intro c hc
        rw [hstate]
        exact sosSelectedInnerRebaseIndex_eq_on_support (X C).history
          (fun D => D = (X C).component) j c hc
    exact ⟨d₀.val, d₀.property, hrebased⟩
  · intro d hd₀
    let d₀ : HistoryInnerDefect h := ⟨d, hd₀⟩
    let C := (Interface.historyOverlapGraph h).connectedComponentMk (Sum.inr d₀)
    have hC : C ∈ I := by simp [I, sosMixedEnvelopesAllComponentIndices]
    let keep : (Interface.historyOverlapGraph h).ConnectedComponent → Prop :=
      fun D => D = C
    let j : SosSelectedInnerIndex h keep := ⟨d₀, rfl⟩
    let d₁ := sosSelectedInnerRebaseIndex h keep j
    have hd₁ : d₁ ∈
        (sosIndependentHistoryComponentHistory (X C)).innerDefects := by
      change d₁ ∈ sosSelectedRebasedInnerFamily h keep
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    let g : SosIndependentInnerIndex I X := ⟨⟨C, hC⟩, ⟨d₁, hd₁⟩⟩
    have hlocal := sosIndependentIntermediate_eq_on_componentInnerNeighborhood
      I X hd C hC g.2
    have hD : IsSosInputSurface d₁.configuration :=
      (twoStepHistory_perDefectAdmissible
        (sosIndependentHistoryComponentHistory (X C))).2 d₁ hd₁
    have hrebased : HEq (sosIndependentRebasedInnerDefect I X hd hp hm g) d₀.val := by
      change HEq (sosRebasedInnerDefect d₁ hD hp hm hlocal) d₀.val
      apply sosMixed_rebaseInnerDefect_eq_of_support_data hmid d₀.val d₁ hD hp hm hlocal
      · exact sosSelectedInnerRebaseIndex_support h keep j
      · intro c hc
        exact sosSelectedInnerRebaseIndex_eq_on_support h keep j c hc
    refine ⟨sosIndependentRebasedInnerDefect I X hd hp hm g, ?_, hrebased⟩
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩

/-- Inserting the one-component restrictions of a history reconstructs the whole two-step
history. Outer defects and the intermediate reconstruct by component insertion; the inner-family
equality above identifies the second-stage data, and the patch equations determine the final
surface (the proof of Lemma 3.16 [`lem:sos-carried-components`]). -/
theorem sosMixedEnvelopesAllComponentInsertedHistory_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosMixedEnvelopesAllComponentInsertedHistory h = h := by
  apply sosGrouping_history_ext
  · exact (sosMixedEnvelopesAllComponentInsertedHistory_outerIntermediate h).1
  · exact (sosMixedEnvelopesAllComponentInsertedHistory_outerIntermediate h).2
  · exact sosMixedEnvelopesAllComponentInsertedHistory_innerFamily h

/-! ## Passing planar enlargement locality through the quotient -/

/-- A lifted straight tube is determined by its row and any common reference pattern that
contains the tube on one side. This is the planar closure step used to identify each retained row
once a component's periodic data have been placed in a common lift (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem straightTube_eq_of_subset_commonPattern
    {φ ψ : Set (HexVertex × HexVertex)}
    {J J' : StraightRow} {R : ℝ}
    (hrow : J = J')
    (P : Finset (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hψ : IsPerfectHoneycombMatching ψ)
    (hPφ : (P : Set _) ⊆ φ) (hPψ : (P : Set _) ⊆ ψ)
    (hcl : straightTube φ J R ⊆ P) :
    straightTube ψ J' R = straightTube φ J R := by
  subst J'
  simpa [straightTube] using
    tilingClosure_eq_of_subset_commonPattern φ ψ hφ hψ P hPφ hPψ
      (rowBallUnion J R) (rowBallUnion_isOpen J R) hcl

/-- If the lifted straight tubes agree row by row, then their quotient tubes agree. This is the
image step in the periodic version of the enlargement-locality argument (the proof of Proposition 3.10 [`prop:periodic-witness`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]; period offsets remain encoded by `projectPeriodicTile`). -/
theorem projectedTube_eq_of_straightTube_eq
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : Set (HexVertex × HexVertex)}
    {J J' : StraightRow} {R : ℝ}
    (hTube : straightTube φ J R = straightTube ψ J' R) :
    projectedTube n Θ₁ Θ₂ φ J R = projectedTube n Θ₁ Θ₂ ψ J' R := by
  rw [projectedTube, projectedTube, hTube]

/-- The periodic stack enlargement is determined by the lifted straight tubes, the original
periodic pattern, and the indexed cover pieces. The quotient remainder is unchanged, while each
retained tube is the image of its planar straight tube (the proof of Proposition 3.10 [`prop:periodic-witness`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem periodicStackEnlargement_eq_of_straightTube_eq
    {n Θ₁ Θ₂ : ℕ+} {ι : Type*} [Fintype ι]
    {φ ψ : Set (HexVertex × HexVertex)}
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece)
    (L R : ℝ)
    (hTube : ∀ j : ↥(retainedRows pieces L),
      straightTube φ (retainedRow pieces L j) R =
        straightTube ψ (retainedRow pieces L j) R) :
    periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R =
      periodicStackEnlargement n Θ₁ Θ₂ ψ T pieces L R := by
  classical
  have hProjected : ∀ j : ↥(retainedRows pieces L),
      projectedTube n Θ₁ Θ₂ φ (retainedRow pieces L j) R =
        projectedTube n Θ₁ Θ₂ ψ (retainedRow pieces L j) R := by
    intro j
    exact projectedTube_eq_of_straightTube_eq (hTube j)
  unfold periodicStackEnlargement
  apply congrArg (fun U : Set (PeriodicTile n Θ₁ Θ₂) =>
    U ∪ (periodicRowRemainder n Θ₁ Θ₂ T pieces L : Set _))
  ext q
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hq⟩
    have hqiff : q ∈ projectedTube n Θ₁ Θ₂ φ (retainedRow pieces L j) R ↔
        q ∈ projectedTube n Θ₁ Θ₂ ψ (retainedRow pieces L j) R := by
      rw [hProjected j]
    exact ⟨j, hqiff.mp hq⟩
  · rintro ⟨j, hq⟩
    have hqiff : q ∈ projectedTube n Θ₁ Θ₂ φ (retainedRow pieces L j) R ↔
        q ∈ projectedTube n Θ₁ Θ₂ ψ (retainedRow pieces L j) R := by
      rw [hProjected j]
    exact ⟨j, hqiff.mpr hq⟩

/-- Equal oriented-face orbits give equal projected lozenges on a fixed periodic reference.
This is the explicit period-offset bridge used to compare lifted incidence slices
(Proposition 3.21 [`prop:sos-witness`]). -/
private theorem sosMixed_faceProjection_eq_of_orbit_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (q r : SurfacePlaquette φ.1)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation q) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation r)) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 r) := by
  let F := physicalFootprintReference φ hφ
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun z => z.1.1) horbit
  have hnormal : q.1.2 = r.1.2 := congrArg (fun z => z.1.2) horbit
  have hperiod : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [interface_quotientPhysicalPeriods] at hmem
  have hface : ∃ γ ∈ physicalLattice n Θ₁ Θ₂,
      q.1.1 = r.1.1 + γ ∧ q.1.2 = r.1.2 := by
    refine ⟨q.1.1 - r.1.1, hperiod, ?_, hnormal⟩
    abel
  exact F.projectFace_eq_iff q r |>.2 hface

/-- A tile in a stack-cover carrier projects to the lozenge of any face in its oriented
orbit. -/
private theorem sosMixed_stackCoverTileToPeriodicTile_eq_of_face
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.1
          (⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩ :
            SurfacePlaquette φ.1)) := by
  let q' : SurfacePlaquette φ.1 :=
    ⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩
  have horientation : sosWitnessFaceOrientation q' = q := by
    apply Prod.ext
    · rfl
    · exact (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).1.symm
  have horbit' : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) t)) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation q') := by
    calc
      _ = t.1 := sosWitnessFaceLift_orbit (hφ := hφ) t
      _ = quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := horbit.symm
      _ = _ := congrArg (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
        horientation.symm
  simpa [q', sosStackCoverTileToPeriodicTile] using
    sosMixed_faceProjection_eq_of_orbit_eq (hφ := hφ)
      (sosWitnessFaceLift (hφ := hφ) t) q' horbit'

/-- The projected tile of one oriented face is reference independent when both monotone
references contain that face. Period offsets are kept in the quotient-face equality. -/
private theorem sosMixed_stackCoverTileToPeriodicTile_eq_of_common_face
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (tφ : SosStackCoverTile n Θ₁ Θ₂ φ)
    (tψ : SosStackCoverTile n Θ₁ Θ₂ ψ)
    (q : OrientedReferenceFace)
    (hqφ : q ∈ orientedReferenceFaces φ.1)
    (hqψ : q ∈ orientedReferenceFaces ψ.1)
    (horbitφ : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = tφ.1)
    (horbitψ : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = tψ.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) tφ =
      sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ) tψ := by
  let qφ : SurfacePlaquette φ.1 :=
    ⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hqφ).2⟩
  let qψ : SurfacePlaquette ψ.1 :=
    ⟨q.1, (orientedReferenceFace_positive_of_monotone ψ.1 hψ q hqψ).2⟩
  have hleft := sosMixed_stackCoverTileToPeriodicTile_eq_of_face
    (hφ := hφ) tφ q hqφ horbitφ
  have hright := sosMixed_stackCoverTileToPeriodicTile_eq_of_face
    (hφ := hψ) tψ q hqψ horbitψ
  have hedge : surfacePlaquetteEdge φ.1 qφ = surfacePlaquetteEdge ψ.1 qψ := by
    rfl
  calc
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) tφ =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qφ) := by
          simpa [qφ] using hleft
    _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.1 qψ) := by rw [hedge]
    _ = sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ) tψ := hright.symm

/-- Once the same oriented face occurs in both periodic references, every physical lift of
its periodic tile has matching membership in the two reference surfaces. The period witnessing
equality of projected faces is applied to the whole plaquette, so its lift offset is retained. -/
theorem sosMixedSurfaceImage_mem_iff_of_commonFaceTile
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (q : Interface.OrientedReferenceFace)
    (hqφ : q ∈ Interface.orientedReferenceFaces φ.1)
    (hqψ : q ∈ Interface.orientedReferenceFaces ψ.1)
    (e : HexVertex × HexVertex)
    (he : projectPeriodicTile n Θ₁ Θ₂ e =
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.1
          (⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone
            φ.1 hφ q hqφ).2⟩ : SurfacePlaquette φ.1))) :
    e ∈ surfacePlaquetteImage φ.1 ↔ e ∈ surfacePlaquetteImage ψ.1 := by
  let qφ : SurfacePlaquette φ.1 :=
    ⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone φ.1 hφ q hqφ).2⟩
  let qψ : SurfacePlaquette ψ.1 :=
    ⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone ψ.1 hψ q hqψ).2⟩
  have hqval : qφ.val = qψ.val := rfl
  constructor
  · rintro ⟨rφ, hrφ⟩
    have hproject : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 rφ) =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qφ) := by
      calc
        _ = projectPeriodicTile n Θ₁ Θ₂ e := congrArg (projectPeriodicTile n Θ₁ Θ₂) hrφ
        _ = _ := he
    obtain ⟨γ, hγ, hbase, hnormal⟩ :=
      (physicalFootprintReference φ hφ).projectFace_eq_iff rφ qφ |>.mp hproject
    let rψ : SurfacePlaquette ψ.1 :=
      (physicalFootprintReference ψ hψ).translateFace γ hγ qψ
    have hval : rψ.val = rφ.val := by
      apply Prod.ext
      · simpa [rψ, PeriodicFootprintReference.translateFace, qφ, qψ, hqval]
          using hbase.symm
      · simpa [rψ, PeriodicFootprintReference.translateFace, qφ, qψ, hqval]
          using hnormal.symm
    have hedge : surfacePlaquetteEdge ψ.1 rψ = surfacePlaquetteEdge φ.1 rφ := by
      simpa only [surfacePlaquetteEdge] using
        congrArg (fun v : Cube × Fin 3 => plaquetteEdge v.1 v.2) hval
    refine ⟨rψ, ?_⟩
    exact hedge.trans hrφ
  · rintro ⟨rψ, hrψ⟩
    have hproject : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.1 rψ) =
        projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.1 qψ) := by
      calc
        _ = projectPeriodicTile n Θ₁ Θ₂ e := congrArg (projectPeriodicTile n Θ₁ Θ₂) hrψ
      _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 qφ) := he
      _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.1 qψ) :=
          congrArg (projectPeriodicTile n Θ₁ Θ₂) (by rfl)
    have hproject :=
      (physicalFootprintReference ψ hψ).projectFace_eq_iff rψ qψ |>.mp hproject
    obtain ⟨γ, hγ, hbase, hnormal⟩ := hproject
    let rφ : SurfacePlaquette φ.1 :=
      (physicalFootprintReference φ hφ).translateFace γ hγ qφ
    have hval : rφ.val = rψ.val := by
      apply Prod.ext
      · simpa [rφ, PeriodicFootprintReference.translateFace, qφ, qψ, hqval]
          using hbase.symm
      · simpa [rφ, PeriodicFootprintReference.translateFace, qφ, qψ, hqval]
          using hnormal.symm
    have hedge : surfacePlaquetteEdge φ.1 rφ = surfacePlaquetteEdge ψ.1 rψ := by
      simpa only [surfacePlaquetteEdge] using
        congrArg (fun v : Cube × Fin 3 => plaquetteEdge v.1 v.2) hval
    refine ⟨rφ, ?_⟩
    exact hedge.trans hrψ

/-- Equality of occurrence face slices gives equality of reference membership on every periodic
tile in their shared projected slice. This discharges the ambient matching test in the chosen
stack-cover row predicate. -/
theorem sosMixedOccurrenceReferenceMembership_iff_of_faces_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ} {k : twoStepHistory n Θ₁ Θ₂ ψ hψ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    {D : (Interface.historyOverlapGraph k).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) (j : SosStackCoverPieceIndex k D)
    (hfaces : sosStackCoverOccurrenceFaces i = sosStackCoverOccurrenceFaces j)
    (hφfaces : ∀ q, q ∈ sosStackCoverOccurrenceFaces i →
      q ∈ Interface.orientedReferenceFaces φ.1)
    (hψfaces : ∀ q, q ∈ sosStackCoverOccurrenceFaces j →
      q ∈ Interface.orientedReferenceFaces ψ.1)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (hT : T = (sosStackCoverOccurrenceTiles i).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))) :
    ∀ e : HexVertex × HexVertex,
      projectPeriodicTile n Θ₁ Θ₂ e ∈ T →
        (e ∈ surfacePlaquetteImage φ.1 ↔ e ∈ surfacePlaquetteImage ψ.1) := by
  intro e he
  subst T
  obtain ⟨t, ht, htile⟩ := Finset.mem_image.mp he
  obtain ⟨q, hq, horbit⟩ := (Finset.mem_filter.mp ht).2
  have hq' : q ∈ sosStackCoverOccurrenceFaces j := hfaces ▸ hq
  have hmap := sosMixed_stackCoverTileToPeriodicTile_eq_of_face
    (hφ := hφ) t q (hφfaces q hq) horbit
  have hproject : projectPeriodicTile n Θ₁ Θ₂ e =
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.1
          (⟨q.1, (Interface.orientedReferenceFace_positive_of_monotone
            φ.1 hφ q (hφfaces q hq)).2⟩ : SurfacePlaquette φ.1)) := by
    exact htile.symm.trans hmap
  exact sosMixedSurfaceImage_mem_iff_of_commonFaceTile
    (hφ := hφ) (hψ := hψ) q (hφfaces q hq)
    (hψfaces q hq') e hproject

/-- Equal physical face slices have equal projected quotient-tile slices across two
references. This is the finite incidence-data form of stack-cover locality. -/
theorem sosMixedOccurrencePeriodicTiles_eq_of_faces_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {h : twoStepHistory n Θ₁ Θ₂ φ hφ} {k : twoStepHistory n Θ₁ Θ₂ ψ hψ}
    {C : (Interface.historyOverlapGraph h).ConnectedComponent}
    {D : (Interface.historyOverlapGraph k).ConnectedComponent}
    (i : SosStackCoverPieceIndex h C) (j : SosStackCoverPieceIndex k D)
    (hfaces : sosStackCoverOccurrenceFaces i = sosStackCoverOccurrenceFaces j)
    (hφfaces : ∀ q, q ∈ sosStackCoverOccurrenceFaces i →
      q ∈ orientedReferenceFaces φ.1)
    (hψfaces : ∀ q, q ∈ sosStackCoverOccurrenceFaces j →
      q ∈ orientedReferenceFaces ψ.1) :
    (sosStackCoverOccurrenceTiles i).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      (sosStackCoverOccurrenceTiles j).image
        (sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ)) := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨u, hu, htile⟩ := Finset.mem_image.mp ht
    obtain ⟨q, hq, horbit⟩ := (Finset.mem_filter.mp hu).2
    have hq' : q ∈ sosStackCoverOccurrenceFaces j := hfaces ▸ hq
    let v : SosStackCoverTile n Θ₁ Θ₂ ψ :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
        ⟨q, hψfaces q hq', rfl⟩⟩
    have hv : v ∈ sosStackCoverOccurrenceTiles j := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, q, hq', rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨v, hv, ?_⟩
    have hproject := sosMixed_stackCoverTileToPeriodicTile_eq_of_common_face
      (hφ := hφ) (hψ := hψ) u v q
      (hφfaces q hq) (hψfaces q hq') horbit rfl
    calc
      sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ) v =
          sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) u := hproject.symm
      _ = t := htile

  · intro ht
    obtain ⟨u, hu, htile⟩ := Finset.mem_image.mp ht
    obtain ⟨q, hq, horbit⟩ := (Finset.mem_filter.mp hu).2
    have hq' : q ∈ sosStackCoverOccurrenceFaces i := hfaces.symm ▸ hq
    let v : SosStackCoverTile n Θ₁ Θ₂ φ :=
      ⟨quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
        ⟨q, hφfaces q hq', rfl⟩⟩
    have hv : v ∈ sosStackCoverOccurrenceTiles i := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, q, hq', rfl⟩
    apply Finset.mem_image.mpr
    refine ⟨v, hv, ?_⟩
    have hproject := sosMixed_stackCoverTileToPeriodicTile_eq_of_common_face
      (hφ := hφ) (hψ := hψ) v u q
      (hφfaces q hq') (hψfaces q hq) rfl horbit
    calc
      sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) v =
          sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ) u := hproject
      _ = t := htile

/-! ## Cross-reference determination of selected stack pieces -/

/-- Existence predicate for a stack-cover piece with the prescribed projected slice and ambient
matching membership (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
def sosMixedStackCoverPieceWitness
    {n Θ₁ Θ₂ : ℕ+} (T : Finset (PeriodicTile n Θ₁ Θ₂))
    (reference : Set (HexVertex × HexVertex)) : Prop :=
  ∃ P : StackCoverPiece,
    T = projectedPieceTiles n Θ₁ Θ₂ P ∧
      ∀ J, P = .inr J →
        (J.tiles : Set (HexVertex × HexVertex)) ⊆ reference ∧
          Set.InjOn (projectPeriodicTile n Θ₁ Θ₂) (J.tiles : Set _)

/-- If two actual incidence slices have the same quotient tiles and those tile orbits have the
same reference membership, every admissible singleton or straight-row piece for one reference is
admissible for the other (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedStackCoverPieceWitness_iff_of_data_eq
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : Set (HexVertex × HexVertex)}
    (T U : Finset (PeriodicTile n Θ₁ Θ₂))
    (hTU : T = U)
    (hreference : ∀ e : HexVertex × HexVertex,
      projectPeriodicTile n Θ₁ Θ₂ e ∈ T → (e ∈ φ ↔ e ∈ ψ)) :
    sosMixedStackCoverPieceWitness T φ ↔ sosMixedStackCoverPieceWitness U ψ := by
  constructor
  · rintro ⟨P, hP, hvalid⟩
    refine ⟨P, hTU.symm ▸ hP, ?_⟩
    intro J hJ
    obtain ⟨hsubset, hinj⟩ := hvalid J hJ
    refine ⟨?_, hinj⟩
    intro e he
    have heT : projectPeriodicTile n Θ₁ Θ₂ e ∈ T := by
      rw [hP]
      have heP : projectPeriodicTile n Θ₁ Θ₂ e ∈ projectedPieceTiles n Θ₁ Θ₂ P := by
        rw [hJ]
        exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      exact heP
    exact (hreference e heT).mp (hsubset he)
  · rintro ⟨P, hP, hvalid⟩
    refine ⟨P, hTU ▸ hP, ?_⟩
    intro J hJ
    obtain ⟨hsubset, hinj⟩ := hvalid J hJ
    refine ⟨?_, hinj⟩
    intro e he
    have heU : projectPeriodicTile n Θ₁ Θ₂ e ∈ U := by
      rw [hP]
      have heP : projectPeriodicTile n Θ₁ Θ₂ e ∈ projectedPieceTiles n Θ₁ Θ₂ P := by
        rw [hJ]
        exact Finset.mem_image.mpr ⟨e, he, rfl⟩
      exact heP
    have heT : projectPeriodicTile n Θ₁ Θ₂ e ∈ T := hTU ▸ heU
    exact (hreference e heT).mpr (hsubset he)

/-- Equality of the candidate predicates makes their chosen pieces equal. The proof terms of
the existential witnesses are propositionally irrelevant once the predicates agree. This is the
choice step needed to compare retained rows across references (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
private theorem sosMixed_choose_eq_of_predicate_eq {α : Type*}
    {P Q : α → Prop} (hP : ∃ x, P x) (hQ : ∃ x, Q x) (hPQ : P = Q) :
    Classical.choose hP = Classical.choose hQ := by
  cases hPQ
  have hh : hP = hQ := Subsingleton.elim _ _
  cases hh
  rfl

/-- If two actual stack-cover incidences have the same periodic tile slice and their references
agree on every tile in that slice, then the chosen singleton or straight row is the same. The
incidence slice determines the quotient row predicate; matching membership transfers by the
given local reference data (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedStackCoverActualPieceRow_eq_of_data_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (k : twoStepHistory n Θ₁ Θ₂ ψ hψ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (D : (Interface.historyOverlapGraph k).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C)
    (j : SosStackCoverActualPieceIndex k D)
    (hT : (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
        (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) =
      (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
        (sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ)))
    (hreference : ∀ e : HexVertex × HexVertex,
      projectPeriodicTile n Θ₁ Θ₂ e ∈
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) →
        (e ∈ surfacePlaquetteImage φ.1 ↔ e ∈ surfacePlaquetteImage ψ.1)) :
    sosStackCoverComponentPeriodicPieces h C i =
      sosStackCoverComponentPeriodicPieces k D j := by
  classical
  apply sosStackCoverActualPieceRow_eq_of_projected_data h k C D i j hT
  intro J hJ
  constructor <;> rintro ⟨hsubset, hinj⟩ <;> refine ⟨?_, hinj⟩ <;> intro e he
  · have heT : projectPeriodicTile n Θ₁ Θ₂ e ∈
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) := by
      rw [hJ]
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    exact (hreference e heT).mp (hsubset he)
  · have heT : projectPeriodicTile n Θ₁ Θ₂ e ∈
        (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
          (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ)) := by
      rw [hJ]
      exact Finset.mem_image.mpr ⟨e, he, rfl⟩
    exact (hreference e heT).mpr (hsubset he)

/-- The selected row for an actual component piece is determined across references by its
common oriented-face slice and the periodic tile projections of that slice. -/
theorem sosMixedStackCoverActualPieceRow_eq_of_faces_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (k : twoStepHistory n Θ₁ Θ₂ ψ hψ)
    (C : (Interface.historyOverlapGraph h).ConnectedComponent)
    (D : (Interface.historyOverlapGraph k).ConnectedComponent)
    (i : SosStackCoverActualPieceIndex h C)
    (j : SosStackCoverActualPieceIndex k D)
    (hfaces : sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) =
      sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate j))
    (hφfaces : ∀ q,
      q ∈ sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate i) →
        q ∈ Interface.orientedReferenceFaces φ.1)
    (hψfaces : ∀ q,
      q ∈ sosStackCoverOccurrenceFaces (sosStackCoverActualPieceCandidate j) →
        q ∈ Interface.orientedReferenceFaces ψ.1) :
    sosStackCoverComponentPeriodicPieces h C i =
      sosStackCoverComponentPeriodicPieces k D j := by
  let T :=
    (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate i)).image
      (sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ))
  have hT : T =
      (sosStackCoverOccurrenceTiles (sosStackCoverActualPieceCandidate j)).image
        (sosStackCoverTileToPeriodicTile (φ := ψ) (hφ := hψ)) :=
    sosMixedOccurrencePeriodicTiles_eq_of_faces_eq
      (sosStackCoverActualPieceCandidate i) (sosStackCoverActualPieceCandidate j)
      hfaces hφfaces hψfaces
  have hreference := sosMixedOccurrenceReferenceMembership_iff_of_faces_eq
    (sosStackCoverActualPieceCandidate i) (sosStackCoverActualPieceCandidate j)
    hfaces hφfaces hψfaces T rfl
  exact sosMixedStackCoverActualPieceRow_eq_of_data_eq h k C D i j hT hreference

/-! ## `sosMixedStackCoverPieceWitness_iff_of_data_eq`

Lean statement, verbatim:

```lean
theorem sosMixedStackCoverPieceWitness_iff_of_data_eq
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : Set (HexVertex × HexVertex)}
    (T U : Finset (PeriodicTile n Θ₁ Θ₂))
    (hTU : T = U)
    (hreference : ∀ e : HexVertex × HexVertex,
      projectPeriodicTile n Θ₁ Θ₂ e ∈ T → (e ∈ φ ↔ e ∈ ψ)) :
    sosMixedStackCoverPieceWitness T φ ↔ sosMixedStackCoverPieceWitness U ψ
```

* `T` and `U` are the periodic incidence slices, and `hTU` identifies their retained tile
  orbits.
* `φ` and `ψ` are the ambient matchings for which candidate straight rows must be valid.
* `hreference` transfers each row tile's reference membership by its periodic tile code.
* The conclusion transports every existentially admissible singleton or straight-row piece.
  It does not equate the `Classical.choose` values used by the existing row definitions.

-/

/-! ## Statements for the current component and periodic-lift bridges

### `twoStepHistory_eq_of_data_eq`

Lean statement, verbatim:

```lean
theorem twoStepHistory_eq_of_data_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (a b : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (hOuter : a.outerDefects = b.outerDefects)
    (hIntermediate : a.intermediate = b.intermediate)
    (hInner : HEq a.innerDefects b.innerDefects)
    (hFinal : a.finalSurface = b.finalSurface) : a = b
```

* `a` and `b` are the two histories being compared.
* `hOuter` identifies their outer defect families.
* `hIntermediate` identifies the dependent reference for their inner defect families.
* `hInner` identifies those dependent inner families by heterogeneous equality.
* `hFinal` identifies their final surfaces; the other history fields are propositions and follow
  by proof irrelevance.
* The conclusion is equality of histories. This is only the record extensionality helper; it
  does not assume the source reconstruction fact.

### `sosMixedEnvelopesAllComponentData_footprintsDisjoint`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopesAllComponentData_footprintsDisjoint
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    ∀ C ∈ sosMixedEnvelopesAllComponentIndices h,
      ∀ D ∈ sosMixedEnvelopesAllComponentIndices h, C ≠ D →
        Disjoint
          (sosIndependentHistoryComponentFootprint
            (sosMixedEnvelopesAllComponentData h C))
          (sosIndependentHistoryComponentFootprint
            (sosMixedEnvelopesAllComponentData h D))
```

* The history `h` supplies the actual connected components of its overlap graph.
* `C`, `D`, their membership proofs, and `C ≠ D` quantify over distinct components.
* The conclusion is disjointness of their carried reference-face footprints, by the `Interface.historyFootprint_disjoint` result (Definition 3.14 [`def:history-footprint`]).

### `sosMixedEnvelopesAllComponentData_outerFamily` and
`sosMixedEnvelopesAllComponentData_intermediate`

Lean statements, verbatim:

```lean
theorem sosMixedEnvelopesAllComponentData_outerFamily
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosIndependentOuterFamily (sosMixedEnvelopesAllComponentIndices h)
      (sosMixedEnvelopesAllComponentData h) = h.outerDefects

theorem sosMixedEnvelopesAllComponentData_intermediate
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosIndependentIntermediate (sosMixedEnvelopesAllComponentIndices h)
      (sosMixedEnvelopesAllComponentData h)
      (sosMixedEnvelopesAllComponentData_footprintsDisjoint h) = h.intermediate
```

* `h` is the source two-step history; its actual connected components index the inserted
  component data.
* The first conclusion reconstructs the outer defect family exactly.
* The second conclusion reconstructs the intermediate patch exactly, using the first identity
  and the source patch equation (the proof of Lemma 3.16 [`lem:sos-carried-components`]).
* Together these leave only the dependent inner family and final surface for full history
  reconstruction.

### `projectedTube_eq_of_straightTube_eq`

Lean statement, verbatim:

```lean
theorem projectedTube_eq_of_straightTube_eq
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : Set (HexVertex × HexVertex)}
    {J J' : StraightRow} {R : ℝ}
    (hTube : straightTube φ J R = straightTube ψ J' R) :
    projectedTube n Θ₁ Θ₂ φ J R = projectedTube n Θ₁ Θ₂ ψ J' R
```

* `φ`, `ψ`, `J`, `J'`, and `R` are the two lifted patterns, straight rows, and radius.
* `hTube` is equality of the lifted planar tubes.
* The conclusion is equality after applying `projectPeriodicTile`, retaining period offsets.

### `sosMixedEnvelopesAllComponentInsertedHistory_outerIntermediate`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopesAllComponentInsertedHistory_outerIntermediate
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    (sosMixedEnvelopesAllComponentInsertedHistory h).outerDefects = h.outerDefects ∧
      (sosMixedEnvelopesAllComponentInsertedHistory h).intermediate = h.intermediate
```

* The sole history input is `h`; the index ranges over all connected components of its overlap
  graph.
* The first conjunct identifies the inserted outer family with `h.outerDefects`.
* The second conjunct identifies the inserted intermediate with `h.intermediate`.
* The following inner-family and full-history declarations complete this reconstruction.

### `sosMixedEnvelopesAllComponentInsertedHistory_innerFamily` and
`sosMixedEnvelopesAllComponentInsertedHistory_eq`

Lean statements, verbatim:

```lean
theorem sosMixedEnvelopesAllComponentInsertedHistory_innerFamily
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    HEq (sosMixedEnvelopesAllComponentInsertedHistory h).innerDefects h.innerDefects

theorem sosMixedEnvelopesAllComponentInsertedHistory_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) :
    sosMixedEnvelopesAllComponentInsertedHistory h = h
```

* The sole history input is `h`; its connected components index all inserted components.
* The inner-family conclusion compares the dependent finite families after two rebases. The proof
  uses equality of references and equality of each rebased defect on its support, then extensional
  matching of the two finite families.
* The whole-history conclusion combines that identity with the outer-family and intermediate
  equalities above. The final surface follows from the patch equations (the proof of Lemma 3.16 [`lem:sos-carried-components`]).

### `periodicStackEnlargement_eq_of_straightTube_eq`

Lean statement, verbatim:

```lean
theorem periodicStackEnlargement_eq_of_straightTube_eq
    {n Θ₁ Θ₂ : ℕ+} {ι : Type*} [Fintype ι]
    {φ ψ : Set (HexVertex × HexVertex)}
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) (pieces : ι → StackCoverPiece)
    (L R : ℝ)
    (hTube : ∀ j : ↥(retainedRows pieces L),
      straightTube φ (retainedRow pieces L j) R =
        straightTube ψ (retainedRow pieces L j) R) :
    periodicStackEnlargement n Θ₁ Θ₂ φ T pieces L R =
      periodicStackEnlargement n Θ₁ Θ₂ ψ T pieces L R
```

* `T`, `pieces`, `L`, and `R` are the common periodic base pattern, cover pieces, and scales.
* `hTube` supplies planar straight-tube equality for every retained row; it is a proof helper
  premise, not an added hypothesis to the source node.
* The conclusion transports the equality through `projectPeriodicTile`, retaining the quotient
  period offsets and the common remainder.
* The source step still needs the geometric argument that the common oriented pattern `P`
  determines these lifted row tubes and the resulting `Q(C)` tests.
-/

/-! ## `straightTube_eq_of_subset_commonPattern`

Lean statement, verbatim:

```lean
theorem straightTube_eq_of_subset_commonPattern
    {φ ψ : Set (HexVertex × HexVertex)}
    {J J' : StraightRow} {R : ℝ}
    (hrow : J = J')
    (P : Finset (HexVertex × HexVertex))
    (hφ : IsPerfectHoneycombMatching φ) (hψ : IsPerfectHoneycombMatching ψ)
    (hPφ : (P : Set _) ⊆ φ) (hPψ : (P : Set _) ⊆ ψ)
    (hcl : straightTube φ J R ⊆ P) :
    straightTube ψ J' R = straightTube φ J R
```

* `hrow` identifies the two lifted straight rows.
* `P`, `hPφ`, and `hPψ` give a common finite pattern in both perfect matchings.
* `hcl` places the first straight tube inside that pattern; the closure theorem identifies the
  second tube.
* This planar helper still needs the periodic component-to-common-lift bridge for use in the
  source locality proof (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).

-/

/-!
## Component transport

### `sosMixedEnvelopes_transportComponentHistory`

Lean statement, verbatim:

```lean
noncomputable def sosMixedEnvelopes_transportComponentHistory
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    {P : Set OrientedReferenceFace}
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedComponentHistoryCarrier φ hφ P) :
    SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ
```

* Fixed hypotheses: `φ`, `ψ`, and their monotonicity proofs are the two reference tilings.
* Common-pattern hypothesis: `P` is a set of oriented face labels, and `hψP` places it in the
  target reference. The source component's carried footprint lies in `P` by the carrier type.
* Conclusion: the component history is transported to `ψ` using
  `sosPositiveLocality_componentHistoryTransport`; the carried face labels and excess are
  proved unchanged by the following two theorems.
* Source lines: Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]. The stored face labels retain their period offsets.

### `sosMixedEnvelopes_componentCollectionEquiv`

Lean statement, verbatim:

```lean
noncomputable def sosMixedEnvelopes_componentCollectionEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    SosMixedComponentHistoryCollection φ hφ P ≃
      SosMixedComponentHistoryCollection ψ hψ P
```

* Common pattern and containment hypotheses: `P`, `hφP`, and `hψP` state that both references
  contain the same oriented pattern with its period identifications.
* Collection carrier: a finite set of connected component histories, each with carried footprint
  contained in `P`.
* Conclusion: the equivalence is the finite-set lifting of the component equivalence. Its member
  map preserves each footprint and excess by
  `sosMixedEnvelopes_componentCollectionEquiv_memberData`.
* This is a component-family transport helper. The single-reference all-component insertion and
  reconstruction are proved separately.

-/

/-!
## Collection energy and positive-budget clauses

### `sosMixedEnvelopes_componentCollectionEquiv_excessSum`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_componentCollectionEquiv_excessSum
    {n Θ₁ Θ₂ : ℕ+} {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (F : SosMixedComponentHistoryCollection φ hφ P) :
    (∑ X ∈ F,
      (sosMixedEnvelopes_componentHistoryEquiv
        (hφ := hφ) (hψ := hψ) P hφP hψP X).1.history.excess) =
    ∑ X ∈ F, X.1.history.excess
```

* The pattern containment and reference hypotheses are `P`, `hφP`, and `hψP`.
* The finite collection of footprint-contained components is `F`.
* The conclusion preserves the sum of component excesses under transport, by the memberwise
  energy equality.
* This is the additive-energy clause needed before insertion/reassembly; it is not itself an
  equivalence of whole `twoStepHistory` carriers.

### `sosMixedEnvelopes_totalAndFat_positiveBudgetBound`

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_totalAndFat_positiveBudgetBound :
    ∃ C β₀ : ℝ, 0 < C ∧
      ∀ (β : ℝ), β₀ ≤ β →
        ∀ (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
          (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
          (P : Finset (PeriodicTile n Θ₁ Θ₂)),
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ))) ∧
          sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * (P.card : ℝ)))
```

* The sufficiently-large inverse-temperature threshold and absolute constant are `β₀` and `C`.
* The period, scale, reference surface, and finite pattern are `n`, `Θ₁`, `Θ₂`, `S`, `φ`, and
  `P`.
* The conclusion gives the total and fat enlarged coefficient bounds from the positive
  collection budget, at source lines the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`].
* The separate locality equality and whole-history reassembly are not included in this
  numerical clause.

-/

/-!
## Remaining source-node obstruction (`prop:sos-mixed-envelopes#locality-and-bound`)

* The single-reference reconstruction is complete in
  `sosMixedEnvelopesAllComponentInsertedHistory_eq`. The collection equivalence above transports
  component histories only when both references contain the same actual set of oriented faces.
  The node input currently supplies containment of a connected quotient tile pattern. A common
  lifted pattern and cross-reference reindexing of `SosStackCoverActualPieceIndex` have not been
  derived from those quotient inclusions.
* `straightTube_eq_of_subset_commonPattern` proves the planar ambient-tiling step once the lifted
  row agrees and the tube lies in a common planar pattern. The `periodicStackEnlargement_eq_of_straightTube_eq` then projects rowwise equality while retaining
  the common remainder. `sosStackCoverActualPieceRow` is defined upstream by `Classical.choose`
  from an existential predicate that includes the ambient reference matching. The witness
  predicate can be transported across equal periodic incidence slices, as proved above, but the
  chosen values are not definitionally the same across references and no uniqueness or
  period-normalization theorem is available in the owned files. Thus exact lifted-row/tube
  equality does not follow from the choice API. The quotient inclusion and closure bridge
  needed for an alternative projected-tube proof has not been derived
  (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
* Until the periodic `Q(C)` bridge is proved, equality of the enlarged overlap and union tests is
  unavailable. Thus termwise reindexing of the full and thin enlarged sums, the source locality
  clause, and the unconditional `prop:sos-mixed-envelopes#locality-and-bound` declaration remain
  unfinished. The total and fat positive-budget bounds are proved separately above.
-/

end
end TiltedIsing.Impl.Sos

end
