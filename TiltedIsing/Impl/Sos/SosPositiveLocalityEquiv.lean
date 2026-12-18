-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosPositiveLocalityTransport
public import TiltedIsing.Impl.Interface.GraphSurfacePaths
public import TiltedIsing.Impl.Interface.QuotientFacePaths

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- Combining a defect family is insensitive to the proof witnessing its separation. This helper
also transports the patch when the underlying finite families are equal. -/
theorem sosPositiveLocality_combineAxisDefectFamily_eq_of_familyEq
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (D E : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hD : AxisDefectFamilySeparated D)
    (hE : AxisDefectFamilySeparated E)
    (hDE : D = E) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ D hD =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ E hE := by
  cases hDE
  have hh : hD = hE := Subsingleton.elim _ _
  cases hh
  rfl

/-- The locally rebased outer defects give a bijection of the actual outer carriers. The target
carrier is precisely the image family built by `historyTransport` (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_outerHistoryDefectEquiv
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    HistoryOuterDefect X.history ≃ HistoryOuterDefect
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) := by
  let f := sosPositiveLocality_outerHistoryDefectMap
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b hab
    exact (sosPositiveLocality_outerDefectTransport_injective
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      (congrArg Subtype.val hab)
  · intro b
    have hb : b.val ∈ sosPositiveLocality_outerDefectFamily
        (hφ := hφ) (hψ := hψ) X P hfoot hψP := by
      change b.val ∈ (sosPositiveLocality_historyTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP).outerDefects
      change b.val ∈ sosPositiveLocality_outerDefectFamily
        (hφ := hφ) (hψ := hψ) X P hfoot hψP
      exact b.property
    change b.val ∈ Finset.univ.image
      (sosPositiveLocality_outerDefectTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP) at hb
    rcases Finset.mem_image.mp hb with ⟨a, -, ha⟩
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact ha

@[simp] theorem sosPositiveLocality_outerHistoryDefectEquiv_apply
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : HistoryOuterDefect X.history) :
    sosPositiveLocality_outerHistoryDefectEquiv
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a =
      sosPositiveLocality_outerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a := rfl

/-- The locally rebased inner defects give a bijection of the actual inner carriers; their
component membership is automatic because `X` has one component (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_innerHistoryDefectEquiv
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    HistoryInnerDefect X.history ≃ HistoryInnerDefect
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) := by
  let f := sosPositiveLocality_innerHistoryDefectMap
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro g k hgk
    exact (sosPositiveLocality_innerDefectTransport_injective
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      (congrArg Subtype.val hgk)
  · intro k
    have hk : k.val ∈ sosPositiveLocality_innerDefectFamily
        (hφ := hφ) (hψ := hψ) X P hfoot hψP := by
      change k.val ∈ (sosPositiveLocality_historyTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP).innerDefects
      change k.val ∈ sosPositiveLocality_innerDefectFamily
        (hφ := hφ) (hψ := hψ) X P hfoot hψP
      exact k.property
    change k.val ∈ Finset.univ.image
      (fun g : HistoryInnerDefect X.history =>
        sosPositiveLocality_innerDefectTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP g (X.allDefectsInComponent (Sum.inr g))) at hk
    rcases Finset.mem_image.mp hk with ⟨g, -, hg⟩
    refine ⟨g, ?_⟩
    apply Subtype.ext
    exact hg

@[simp] theorem sosPositiveLocality_innerHistoryDefectEquiv_apply
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history) :
    sosPositiveLocality_innerHistoryDefectEquiv
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g =
      sosPositiveLocality_innerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP g := rfl

/-- The entire defect carrier is transported bijectively by the two stage maps
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_historyDefectEquiv
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    HistoryDefect X.history ≃ HistoryDefect
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) :=
  Equiv.sumCongr
    (sosPositiveLocality_outerHistoryDefectEquiv
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosPositiveLocality_innerHistoryDefectEquiv
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)

/-- The actual overlap graphs are isomorphic: every assigned face set is preserved by rebasing,
so both shared-face adjacency and its negation are preserved (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_historyOverlapGraphIso
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    historyOverlapGraph X.history ≃g historyOverlapGraph
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) := by
  let e := sosPositiveLocality_historyDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  refine { toEquiv := e, map_rel_iff' := ?_ }
  intro d d'
  change (e d ≠ e d' ∧
      (historyAssignedFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) (e d) ∩
        historyAssignedFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) (e d')).Nonempty) ↔
    (d ≠ d' ∧
      (historyAssignedFootprint X.history d ∩
        historyAssignedFootprint X.history d').Nonempty)
  have hfd : historyAssignedFootprint
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) (e d) = historyAssignedFootprint X.history d := by
    cases d with
    | inl a =>
        simp only [e, sosPositiveLocality_historyDefectEquiv,
          Equiv.sumCongr_apply, Sum.map_inl,
          historyAssignedFootprint, Sum.elim_inl]
        simpa only [sosPositiveLocality_outerHistoryDefectEquiv_apply] using
          (sosPositiveLocality_outerFootprint_eq
            (hφ := hφ) (hψ := hψ) X P hfoot hψP a).symm
    | inr g =>
        simp only [e, sosPositiveLocality_historyDefectEquiv,
          Equiv.sumCongr_apply, Sum.map_inr,
          historyAssignedFootprint, Sum.elim_inr]
        simpa only [sosPositiveLocality_innerHistoryDefectEquiv_apply] using
          (sosPositiveLocality_innerCarriedFootprint_eq
            (hφ := hφ) (hψ := hψ) X P hfoot hψP g
            (X.allDefectsInComponent (Sum.inr g))).symm
  have hfd' : historyAssignedFootprint
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) (e d') = historyAssignedFootprint X.history d' := by
    cases d' with
    | inl a =>
        simp only [e, sosPositiveLocality_historyDefectEquiv,
          Equiv.sumCongr_apply, Sum.map_inl,
          historyAssignedFootprint, Sum.elim_inl]
        simpa only [sosPositiveLocality_outerHistoryDefectEquiv_apply] using
          (sosPositiveLocality_outerFootprint_eq
            (hφ := hφ) (hψ := hψ) X P hfoot hψP a).symm
    | inr g =>
        simp only [e, sosPositiveLocality_historyDefectEquiv,
          Equiv.sumCongr_apply, Sum.map_inr,
          historyAssignedFootprint, Sum.elim_inr]
        simpa only [sosPositiveLocality_innerHistoryDefectEquiv_apply] using
          (sosPositiveLocality_innerCarriedFootprint_eq
            (hφ := hφ) (hψ := hψ) X P hfoot hψP g
            (X.allDefectsInComponent (Sum.inr g))).symm
  rw [e.injective.ne_iff, hfd, hfd']

/-- Every transported defect lies in the component carried by the graph isomorphism. -/
theorem sosPositiveLocality_historyDefectEquiv_mem_component
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : HistoryDefect X.history) :
    sosPositiveLocality_historyDefectEquiv
        (hφ := hφ) (hψ := hψ) X P hfoot hψP d ∈
      ((sosPositiveLocality_historyOverlapGraphIso
        (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv
        X.component).supp := by
  apply (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).2
  have hdsrc : d ∈ X.component.supp := X.allDefectsInComponent d
  have hsrcEq : (historyOverlapGraph X.history).connectedComponentMk d = X.component :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff X.component d).mp hdsrc
  let e := sosPositiveLocality_historyDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let iso := sosPositiveLocality_historyOverlapGraphIso
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hvertices : e d = iso d := rfl
  rw [hvertices]
  change (historyOverlapGraph
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP)).connectedComponentMk (iso d) =
    X.component.map iso.toHom
  exact (SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
    (φ := iso) (C := X.component) (v := d)).2 hsrcEq

/-- Rebase the whole one-component history and carry its canonical graph component along the
overlap-graph isomorphism (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_componentHistoryTransport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ := by
  let e := sosPositiveLocality_historyDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  refine ⟨sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
      X P hfoot hψP,
    (sosPositiveLocality_historyOverlapGraphIso
      (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component,
    ?_⟩
  intro d
  let dOld := e.symm d
  have hmem := sosPositiveLocality_historyDefectEquiv_mem_component
    (hφ := hφ) (hψ := hψ) X P hfoot hψP dOld
  have heq : e dOld = d := e.apply_symm_apply d
  rw [heq] at hmem
  exact hmem

/-- Assigned footprints commute with the defect-carrier equivalence. -/
theorem sosPositiveLocality_historyDefectEquiv_assignedFootprint
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : HistoryDefect X.history) :
    historyAssignedFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP)
        (sosPositiveLocality_historyDefectEquiv
          (hφ := hφ) (hψ := hψ) X P hfoot hψP d) =
      historyAssignedFootprint X.history d := by
  let e := sosPositiveLocality_historyDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  cases d with
  | inl a =>
      simp only [e, sosPositiveLocality_historyDefectEquiv,
        Equiv.sumCongr_apply, Sum.map_inl,
        historyAssignedFootprint, Sum.elim_inl]
      simpa only [sosPositiveLocality_outerHistoryDefectEquiv_apply] using
        (sosPositiveLocality_outerFootprint_eq
          (hφ := hφ) (hψ := hψ) X P hfoot hψP a).symm
  | inr g =>
      simp only [e, sosPositiveLocality_historyDefectEquiv,
        Equiv.sumCongr_apply, Sum.map_inr,
        historyAssignedFootprint, Sum.elim_inr]
      simpa only [sosPositiveLocality_innerHistoryDefectEquiv_apply] using
        (sosPositiveLocality_innerCarriedFootprint_eq
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g
          (X.allDefectsInComponent (Sum.inr g))).symm

/-- The transported history has exactly the same common-lift component footprint
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_componentHistoryTransport_footprint
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    sosSingleComponentFootprint
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP) = P := by
  let e := sosPositiveLocality_historyDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let Hnew := sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let Cnew := (sosPositiveLocality_historyOverlapGraphIso
    (hφ := hφ) (hψ := hψ) X P hfoot hψP).connectedComponentEquiv X.component
  change Interface.historyFootprint Hnew Cnew = P
  rw [← hfoot]
  ext q
  constructor
  · intro hq
    rcases Set.mem_iUnion₂.mp hq with ⟨d, hd, hqd⟩
    let dOld := e.symm d
    have hdOld : dOld ∈ X.component.supp := X.allDefectsInComponent dOld
    have heq : e dOld = d := e.apply_symm_apply d
    have hassigned := sosPositiveLocality_historyDefectEquiv_assignedFootprint
      (hφ := hφ) (hψ := hψ) X P hfoot hψP dOld
    have hqd' : q ∈ historyAssignedFootprint Hnew (e dOld) := by
      simpa [heq] using hqd
    have hqOld : q ∈ historyAssignedFootprint X.history dOld :=
      (congrArg (fun S : Set OrientedReferenceFace => q ∈ S) hassigned).mp hqd'
    exact Set.mem_iUnion₂.mpr ⟨dOld, hdOld, hqOld⟩
  · intro hq
    rcases Set.mem_iUnion₂.mp hq with ⟨d, hd, hqd⟩
    have hd' : e d ∈ Cnew.supp :=
      sosPositiveLocality_historyDefectEquiv_mem_component
        (hφ := hφ) (hψ := hψ) X P hfoot hψP d
    have hassigned := sosPositiveLocality_historyDefectEquiv_assignedFootprint
      (hφ := hφ) (hψ := hψ) X P hfoot hψP d
    exact Set.mem_iUnion₂.mpr ⟨e d, hd',
      (congrArg (fun S : Set OrientedReferenceFace => q ∈ S) hassigned).mpr hqd⟩

/-- Each outer defect map is inverted by transporting its image back across the same common
pattern. The local re-patching roundtrip recovers its original configuration and support
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_outerDefectTransport_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (a : HistoryOuterDefect X.history) :
    sosPositiveLocality_outerDefectTransport
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP
      (sosPositiveLocality_outerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a) = a.val := by
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let b : HistoryOuterDefect Y.history := by
    dsimp [Y, sosPositiveLocality_componentHistoryTransport]
    exact sosPositiveLocality_outerHistoryDefectMap
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a
  have hlocal : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 0 c) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈
        a.val.support → φ.1 c = ψ.1 c := by
    intro c hc
    have hlift : axisPlanePoint 0 c ∈ axisSupportLift 0 a.val.support := by
      simpa [axisSupportLift] using hc
    have hwindow := Interface.mem_nbhd2_of_sqStarDist_le
      (a := axisPlanePoint 0 c) (x := axisPlanePoint 0 c) hlift (by
        simp [sqStarDist_eq_supDist])
    exact sosPositiveLocality_outerReferenceEq_of_componentPattern
      (hφ := hφ) (hψ := hψ) X P hfoot hψP a c hwindow
  let hfix : tetris 0 ψ.1 = ψ.1 :=
    tetris_eq_self_of_antitone 0 ψ.1
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ ψ.property.choose ψ.1
        ψ.property.choose_spec 0) hψ.1
  have hadm : ∃ M : ℕ,
      rebaseAxisDefectPatch ({a.val} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
        (sosPositiveLocality_singletonSeparated a.val) ψ.1 ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
          (rebaseAxisDefectPatch ({a.val} : Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
            (sosPositiveLocality_singletonSeparated a.val) ψ.1) := by
    exact b.val.periodicBubbleFree
  have hbEq : b.val = sosPositiveLocality_rebaseDefect a.val ψ hfix hlocal hadm := by
    rw [AxisTorusDefect.mk.injEq]
    constructor <;> rfl
  rw [AxisTorusDefect.mk.injEq]
  constructor
  · change rebaseAxisDefectPatch ({b.val} :
      Finset (AxisTorusDefect n Θ₁ Θ₂ 0 ψ.1))
      (sosPositiveLocality_singletonSeparated b.val) φ.1 =
        a.val.configuration
    rw [hbEq]
    exact sosPositiveLocality_rebase_roundtrip a.val ψ hfix hlocal hadm
  · calc
      (sosPositiveLocality_outerDefectTransport
        (hφ := hψ) (hψ := hφ) Y P
        (sosPositiveLocality_componentHistoryTransport_footprint
          (hφ := hφ) (hψ := hψ) X P hfoot hψP) hφP b).support = b.val.support := by
            exact sosPositiveLocality_outerDefectTransport_support Y P
              (sosPositiveLocality_componentHistoryTransport_footprint
                (hφ := hφ) (hψ := hψ) X P hfoot hψP) hφP b
      _ = a.val.support := sosPositiveLocality_outerDefectTransport_support
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a

/-- Reversing the outer transport recovers the entire finite defect family. The proof lifts the
per-defect roundtrip through `Finset.image` and identifies the transported carrier with the
original attached family (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_outerDefectFamily_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    sosPositiveLocality_outerDefectFamily
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP = X.history.outerDefects := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hYfoot : sosSingleComponentFootprint Y = P :=
    sosPositiveLocality_componentHistoryTransport_footprint
      (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hmap (a : HistoryOuterDefect X.history) :
      sosPositiveLocality_outerDefectTransport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP
        (sosPositiveLocality_outerHistoryDefectMap
          (hφ := hφ) (hψ := hψ) X P hfoot hψP a) = a.val :=
    sosPositiveLocality_outerDefectTransport_roundtrip
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP a
  ext d
  constructor
  · intro hd
    change d ∈ Finset.univ.image
      (sosPositiveLocality_outerDefectTransport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP) at hd
    rcases Finset.mem_image.mp hd with ⟨b, -, rfl⟩
    have hb : b.val ∈ sosPositiveLocality_outerDefectFamily
        (hφ := hφ) (hψ := hψ) X P hfoot hψP := by
      change b.val ∈ Y.history.outerDefects
      change b.val ∈ sosPositiveLocality_outerDefectFamily
        (hφ := hφ) (hψ := hψ) X P hfoot hψP
      exact b.property
    rcases Finset.mem_image.mp hb with ⟨a, -, hba⟩
    have hbEq : b = sosPositiveLocality_outerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a := by
      exact Subtype.ext hba.symm
    change sosPositiveLocality_outerDefectTransport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP b ∈ X.history.outerDefects
    rw [hbEq, hmap a]
    exact a.property
  · intro hd
    change d ∈ Finset.univ.image
      (sosPositiveLocality_outerDefectTransport
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP)
    let a : HistoryOuterDefect X.history := ⟨d, hd⟩
    refine Finset.mem_image.mpr ⟨
      sosPositiveLocality_outerHistoryDefectMap
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a,
      Finset.mem_univ _, ?_⟩
    exact hmap a

/-- The intermediate produced after reversing the outer family is the original intermediate.
This equation is the carrier equality needed to cast the reverse inner defects
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_outerIntermediate_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    sosPositiveLocality_outerIntermediate
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP = X.history.intermediate := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let hYfoot := sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hfamily := sosPositiveLocality_outerDefectFamily_roundtrip
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  calc
    sosPositiveLocality_outerIntermediate
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP =
        combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          (sosPositiveLocality_outerDefectFamily
            (hφ := hψ) (hψ := hφ) Y P hYfoot hφP)
          (sosPositiveLocality_outerDefectFamily_separated
            (hφ := hψ) (hψ := hφ) Y P hYfoot hφP) := rfl
    _ = combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1
          X.history.outerDefects X.history.outerSeparated := by
      exact sosPositiveLocality_combineAxisDefectFamily_eq_of_familyEq
        _ _ _ _ hfamily
    _ = X.history.intermediate := X.history.intermediateIsPatch.symm

/-- The swapped-reference history transport reconstructs the complete two-stage history. -/
theorem sosPositiveLocality_outerLayer_ext
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (O O' : SosOuterHistoryLayer φ hφ)
    (hD : O.outerDefects = O'.outerDefects)
    (hH : O.intermediate = O'.intermediate) : O = O' := by
  cases O
  cases O'
  cases hD
  cases hH
  congr <;> apply Subsingleton.elim

/-- Reversing the outer transport recovers its complete outer layer. -/
theorem sosPositiveLocality_outerLayer_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    sosPositiveLocality_outerLayer (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP =
    (sosTwoStepHistoryLayerEquiv φ hφ X.history).1 := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let hYfoot := sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  apply sosPositiveLocality_outerLayer_ext
  · exact sosPositiveLocality_outerDefectFamily_roundtrip
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  · exact sosPositiveLocality_outerIntermediate_roundtrip
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP

/-- Cast an axis defect along an equality of its reference configuration. Naming this dependent
cast keeps the later two-stage transport statements compact. -/
def sosPositiveLocality_axisDefectCast
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ τ' : Cube → Bool}
    (h : τ = τ') : AxisTorusDefect n Θ₁ Θ₂ i τ ≃ AxisTorusDefect n Θ₁ Θ₂ i τ' :=
  Equiv.cast (congrArg (fun S : Cube → Bool => AxisTorusDefect n Θ₁ Θ₂ i S) h)

@[simp] theorem sosPositiveLocality_axisDefectCast_configuration
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ τ' : Cube → Bool}
    (h : τ = τ') (d : AxisTorusDefect n Θ₁ Θ₂ i τ) :
    (sosPositiveLocality_axisDefectCast h d).configuration = d.configuration := by
  cases h
  rfl

@[simp] theorem sosPositiveLocality_axisDefectCast_support
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ τ' : Cube → Bool}
    (h : τ = τ') (d : AxisTorusDefect n Θ₁ Θ₂ i τ) :
    (sosPositiveLocality_axisDefectCast h d).support = d.support := by
  cases h
  rfl

/-- A quotient support point lies in the local window around its lift. -/
theorem sosPositiveLocality_innerLocal_onSupport
    {n Θ₁ Θ₂ : ℕ+} {τ₀ τ₁ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 τ₀)
    (hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d.support) → τ₁ c = τ₀ c) :
    ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support →
        τ₀ c = τ₁ c := by
  intro c hc
  have hp : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support := by
    simpa [axisSupportLift] using hc
  have hN : axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 d.support) :=
    Interface.mem_nbhd2_of_sqStarDist_le
      (a := axisPlanePoint 1 c) (x := axisPlanePoint 1 c) hp (by
        simp [sqStarDist_eq_supDist])
  exact (hlocal c hN).symm

/-- The isolated defect record is the canonical re-based record once its configuration and
support are identified. -/
theorem sosPositiveLocality_innerRebaseDefect_eq
    {n Θ₁ Θ₂ : ℕ+} {τ₀ : Cube → Bool}
    (τ₁' : PeriodicTorusSurface n Θ₁ Θ₂)
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 τ₀)
    (d₁ : AxisTorusDefect n Θ₁ Θ₂ 1 τ₁'.1)
    (hcfg₁ : d₁.configuration =
      rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₀))
        (sosPositiveLocality_singletonSeparated d) τ₁'.1)
    (hsupp₁ : d₁.support = d.support)
    (hfix : tetris 1 τ₁'.1 = τ₁'.1)
    (hlocal' : ∀ c : Cube,
      (QuotientAddGroup.mk (axisPlanePoint 1 c) : AxisSquareTorus n Θ₁ Θ₂ 1) ∈ d.support →
        τ₀ c = τ₁'.1 c)
    (hadm : ∃ M : ℕ,
      rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₀))
        (sosPositiveLocality_singletonSeparated d) τ₁'.1 ∈
          TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
        TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M
          (rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₀))
            (sosPositiveLocality_singletonSeparated d) τ₁'.1)) :
    d₁ = sosPositiveLocality_rebaseDefect d τ₁' hfix hlocal' hadm := by
  rw [AxisTorusDefect.mk.injEq]
  constructor
  · change d₁.configuration =
      rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₀))
        (sosPositiveLocality_singletonSeparated d) τ₁'.1
    exact hcfg₁
  · change d₁.support = d.support
    exact hsupp₁

/-- Singleton patching is extensional in the defect record. -/
theorem sosPositiveLocality_rebaseSingleton_congr
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ : Cube → Bool}
    (d e : AxisTorusDefect n Θ₁ Θ₂ i τ)
    (h : d = e) (σ : Cube → Bool) :
    rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
      (sosPositiveLocality_singletonSeparated d) σ =
    rebaseAxisDefectPatch ({e} : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
      (sosPositiveLocality_singletonSeparated e) σ := by
  cases h
  rfl

/-- Repatching the locally transported inner defect back onto its original reference recovers
the original defect configuration (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerPatch_roundtrip
    {n Θ₁ Θ₂ : ℕ+} {τ₀ τ₁ : Cube → Bool}
    (d : AxisTorusDefect n Θ₁ Θ₂ 1 τ₀)
    (d₁ : AxisTorusDefect n Θ₁ Θ₂ 1 τ₁)
    (hcfg₁ : d₁.configuration =
      rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₀))
        (sosPositiveLocality_singletonSeparated d) τ₁)
    (hsupp₁ : d₁.support = d.support) :
    rebaseAxisDefectPatch ({d₁} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₁))
      (sosPositiveLocality_singletonSeparated d₁) τ₀ = d.configuration := by
  funext c
  by_cases hc : axisPlanePoint 1 c ∈ axisSupportLift 1 d.support
  · have hc₁ : axisPlanePoint 1 c ∈ axisSupportLift 1 d₁.support := by
      rw [hsupp₁]
      exact hc
    calc
      rebaseAxisDefectPatch ({d₁} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₁))
          (sosPositiveLocality_singletonSeparated d₁) τ₀ c = d₁.configuration c :=
        rebaseAxisDefectPatch_eq_on_support ({d₁} : Finset _)
          (sosPositiveLocality_singletonSeparated d₁) τ₀ d₁ (by simp) c hc₁
      _ = rebaseAxisDefectPatch ({d} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₀))
          (sosPositiveLocality_singletonSeparated d) τ₁ c := congrFun hcfg₁ c
      _ = d.configuration c := rebaseAxisDefectPatch_eq_on_support
          ({d} : Finset _) (sosPositiveLocality_singletonSeparated d) τ₁ d (by simp) c hc
  · have hc₁ : axisPlanePoint 1 c ∉ axisSupportLift 1 d₁.support := by
      rw [hsupp₁]
      exact hc
    have hno : ¬ ∃ e ∈ ({d₁} : Finset (AxisTorusDefect n Θ₁ Θ₂ 1 τ₁)),
        axisPlanePoint 1 c ∈ axisSupportLift 1 e.support := by
      rintro ⟨e, he, hes⟩
      have he' : e = d₁ := Finset.mem_singleton.mp he
      subst e
      exact hc₁ hes
    rw [rebaseAxisDefectPatch, if_neg hno]
    exact (axisTorusDefect_eq_off_support d c hc).symm

/-- The inner defect transport roundtrip is typed across the intermediate equality produced by
the outer-family roundtrip. The common-pattern window supplies the local reference equality for
the second-stage patch (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_innerRoundtripDefect
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (g : HistoryInnerDefect X.history) :
    AxisTorusDefect n Θ₁ Θ₂ 1
      (sosPositiveLocality_outerIntermediate
        (hφ := hψ) (hψ := hφ)
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP)
        P
        (sosPositiveLocality_componentHistoryTransport_footprint
          (hφ := hφ) (hψ := hψ) X P hfoot hψP)
        hφP) := by
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let hYfoot := sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let g₁ := sosPositiveLocality_innerHistoryDefectMap
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g
  exact sosPositiveLocality_innerDefectTransport
    (hφ := hψ) (hψ := hφ) Y P hYfoot hφP g₁
    (Y.allDefectsInComponent (Sum.inr g₁))

/-- The inner defect transport roundtrip is typed across the intermediate equality produced by
the outer-family roundtrip. The common-pattern window supplies the local reference equality for
the second-stage patch (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerDefectTransport_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (g : HistoryInnerDefect X.history)
    (hI : sosPositiveLocality_outerIntermediate
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP = X.history.intermediate) :
    sosPositiveLocality_axisDefectCast hI
      (sosPositiveLocality_innerRoundtripDefect
        (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP g) = g.val := by
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let hYfoot := sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let H₁ := sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let Hback := sosPositiveLocality_outerIntermediate (hφ := hψ) (hψ := hφ)
    Y P hYfoot hφP
  let g₁ := sosPositiveLocality_innerHistoryDefectMap
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g
  have hfirstLocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
        H₁ c = X.history.intermediate c :=
    sosPositiveLocality_innerIntermediateEq_of_componentPattern
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g
      (X.allDefectsInComponent (Sum.inr g))
  have hbackLocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g₁.val.support) →
        Hback c = H₁ c := by
    intro c hc
    exact sosPositiveLocality_innerIntermediateEq_of_componentPattern
      (hφ := hψ) (hψ := hφ) Y P hYfoot hφP g₁
      (Y.allDefectsInComponent (Sum.inr g₁)) c hc
  have hD : IsSosInputSurface g.val.configuration :=
    (twoStepHistory_perDefectAdmissible X.history).2 g.val g.property
  have hcfg₁ : g₁.val.configuration =
      rebaseAxisDefectPatch ({g.val} :
        Finset (AxisTorusDefect n Θ₁ Θ₂ 1 X.history.intermediate))
        (sosPositiveLocality_singletonSeparated g.val) H₁ := by
    change (sosRebasedInnerDefect g.val hD
      (sosPositiveLocality_outerIntermediate_periodic
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      (sosPositiveLocality_outerIntermediate_hmsos
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hfirstLocal).configuration = _
    rfl
  have hsupp₁ : g₁.val.support = g.val.support := rfl
  have hpatchBack : rebaseAxisDefectPatch ({g₁.val} :
      Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₁))
      (sosPositiveLocality_singletonSeparated g₁.val) Hback =
      rebaseAxisDefectPatch ({g₁.val} :
        Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₁))
        (sosPositiveLocality_singletonSeparated g₁.val) X.history.intermediate :=
    congrArg (fun S : Cube → Bool => rebaseAxisDefectPatch ({g₁.val} :
      Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₁))
      (sosPositiveLocality_singletonSeparated g₁.val) S) hI
  have hbackConfig :
      (sosPositiveLocality_innerRoundtripDefect
        (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP g).configuration =
        g.val.configuration := by
    change rebaseAxisDefectPatch ({g₁.val} :
      Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₁))
      (sosPositiveLocality_singletonSeparated g₁.val) Hback =
        g.val.configuration
    calc
      _ = rebaseAxisDefectPatch ({g₁.val} :
            Finset (AxisTorusDefect n Θ₁ Θ₂ 1 H₁))
            (sosPositiveLocality_singletonSeparated g₁.val) X.history.intermediate :=
          hpatchBack
      _ = g.val.configuration := sosPositiveLocality_innerPatch_roundtrip
        g.val g₁.val hcfg₁ hsupp₁
  rw [AxisTorusDefect.mk.injEq]
  constructor
  · simpa using hbackConfig
  · rw [sosPositiveLocality_axisDefectCast_support]
    change (sosPositiveLocality_innerDefectTransport
      (hφ := hψ) (hψ := hφ) Y P hYfoot hφP g₁
      (Y.allDefectsInComponent (Sum.inr g₁))).support = g.val.support
    exact sosPositiveLocality_innerDefectTransport_support
      (hφ := hψ) (hψ := hφ) Y P hYfoot hφP g₁
      (Y.allDefectsInComponent (Sum.inr g₁))

/-- After casting along the recovered intermediate equality, the reverse inner-family image is
the original finite family (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerDefectFamily_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hI : sosPositiveLocality_outerIntermediate
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP = X.history.intermediate) :
    Finset.univ.image (fun k : HistoryInnerDefect
        (sosPositiveLocality_historyTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP) =>
      sosPositiveLocality_axisDefectCast hI
        (sosPositiveLocality_innerDefectTransport
          (hφ := hψ) (hψ := hφ)
          (sosPositiveLocality_componentHistoryTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP)
          P
          (sosPositiveLocality_componentHistoryTransport_footprint
            (hφ := hφ) (hψ := hψ) X P hfoot hψP)
          hφP k
          ((sosPositiveLocality_componentHistoryTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP).allDefectsInComponent
              (Sum.inr k)))) = X.history.innerDefects := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let hYfoot := sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let e := sosPositiveLocality_innerHistoryDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let back := fun k : HistoryInnerDefect Y.history =>
    sosPositiveLocality_innerDefectTransport
      (hφ := hψ) (hψ := hφ) Y P hYfoot hφP k
      (Y.allDefectsInComponent (Sum.inr k))
  let f := fun k : HistoryInnerDefect Y.history =>
    sosPositiveLocality_axisDefectCast hI (back k)
  have hround (g : HistoryInnerDefect X.history) :
      f (e g) = g.val := by
    change sosPositiveLocality_axisDefectCast hI
      (sosPositiveLocality_innerRoundtripDefect
        (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP g) = g.val
    exact sosPositiveLocality_innerDefectTransport_roundtrip
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP g hI
  have hsource : Finset.univ.image
      (fun g : HistoryInnerDefect X.history => g.val) = X.history.innerDefects := by
    ext d
    simp [HistoryInnerDefect]
  change Finset.univ.image f = X.history.innerDefects
  rw [← hsource]
  apply Finset.ext
  intro d
  constructor
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨k, -, hk⟩
    let g := e.symm k
    have hEg : e g = k := e.apply_symm_apply k
    have hde : d = g.val := by
      calc
        d = f k := hk.symm
        _ = f (e g) := by rw [← hEg]
        _ = g.val := hround g
    exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, hde.symm⟩
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨g, -, hgd⟩
    exact Finset.mem_image.mpr ⟨e g, Finset.mem_univ _, (hround g).trans hgd⟩

/-- Combining defect families commutes with transporting their reference configuration. -/
theorem sosPositiveLocality_combineAxisDefectFamily_eq_of_cast_familyEq
    {n Θ₁ Θ₂ : ℕ+} {i : Fin 3} {τ τ' : Cube → Bool}
    (h : τ' = τ)
    (D : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ'))
    (E : Finset (AxisTorusDefect n Θ₁ Θ₂ i τ))
    (hD : AxisDefectFamilySeparated D) (hE : AxisDefectFamilySeparated E)
    (hDE : Finset.image (sosPositiveLocality_axisDefectCast h) D = E) :
    combineAxisDefectFamily n Θ₁ Θ₂ i τ' D hD =
      combineAxisDefectFamily n Θ₁ Θ₂ i τ E hE := by
  cases h
  have hDE' : D = E := by
    simpa [sosPositiveLocality_axisDefectCast] using hDE
  exact sosPositiveLocality_combineAxisDefectFamily_eq_of_familyEq D E hD hE hDE'

/-- The inner layer is determined by its finite defect family and final surface. -/
theorem sosPositiveLocality_innerLayer_ext
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {O : SosOuterHistoryLayer φ hφ}
    (I I' : SosInnerHistoryLayer O)
    (hD : I.innerDefects = I'.innerDefects)
    (hS : I.finalSurface = I'.finalSurface) : I = I' := by
  cases I
  cases I'
  cases hD
  cases hS
  congr <;> apply Subsingleton.elim

/-- Equality of an inner layer after transporting its outer index is controlled by its defect
family and final surface. The generic outer indices make the dependent cast explicit
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerLayer_cast_ext
    {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {O O' : SosOuterHistoryLayer φ hφ}
    (hO : O = O') (hI : O.intermediate = O'.intermediate)
    (I : SosInnerHistoryLayer O) (I' : SosInnerHistoryLayer O')
    (hD : Finset.image (sosPositiveLocality_axisDefectCast hI)
      I.innerDefects = I'.innerDefects)
    (hS : I.finalSurface = I'.finalSurface) :
    cast (congrArg (fun Q : SosOuterHistoryLayer φ hφ => SosInnerHistoryLayer Q) hO) I = I' := by
  cases hO
  apply sosPositiveLocality_innerLayer_ext
  · simpa [sosPositiveLocality_axisDefectCast] using hD
  · exact hS

/-- The final surface rebuilt from the reversed inner family is the original final patch. -/
theorem sosPositiveLocality_finalSurface_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hI : sosPositiveLocality_outerIntermediate
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP = X.history.intermediate) :
    sosPositiveLocality_finalSurface
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP = X.history.finalSurface := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let hYfoot := sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hF := sosPositiveLocality_innerDefectFamily_roundtrip
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP hI
  have hFamily : Finset.image (sosPositiveLocality_axisDefectCast hI)
      (sosPositiveLocality_innerDefectFamily
        (hφ := hψ) (hψ := hφ)
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP)
        P
        (sosPositiveLocality_componentHistoryTransport_footprint
          (hφ := hφ) (hψ := hψ) X P hfoot hψP)
        hφP) = X.history.innerDefects := by
    rw [sosPositiveLocality_innerDefectFamily, Finset.image_image]
    exact hF
  have hcomb : combineAxisDefectFamily n Θ₁ Θ₂ 1
      (sosPositiveLocality_outerIntermediate (hφ := hψ) (hψ := hφ)
        Y P hYfoot hφP)
      (sosPositiveLocality_innerDefectFamily
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP)
      (sosPositiveLocality_innerDefectFamily_separated
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP) =
    combineAxisDefectFamily n Θ₁ Θ₂ 1 X.history.intermediate
      X.history.innerDefects X.history.innerSeparated := by
    exact sosPositiveLocality_combineAxisDefectFamily_eq_of_cast_familyEq
      hI _ _
      (sosPositiveLocality_innerDefectFamily_separated
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP)
      X.history.innerSeparated hFamily
  calc
    sosPositiveLocality_finalSurface (hφ := hψ) (hψ := hφ) Y P hYfoot hφP =
        combineAxisDefectFamily n Θ₁ Θ₂ 1
          (sosPositiveLocality_outerIntermediate (hφ := hψ) (hψ := hφ)
            Y P hYfoot hφP)
          (sosPositiveLocality_innerDefectFamily
            (hφ := hψ) (hψ := hφ) Y P hYfoot hφP)
          (sosPositiveLocality_innerDefectFamily_separated
            (hφ := hψ) (hψ := hφ) Y P hYfoot hφP) := rfl
    _ = combineAxisDefectFamily n Θ₁ Θ₂ 1 X.history.intermediate
        X.history.innerDefects X.history.innerSeparated := hcomb
    _ = X.history.finalSurface := X.history.finalIsPatch.symm

/-- The original outer layer represented by a one-component history. -/
def sosPositiveLocality_originalOuterLayer
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) : SosOuterHistoryLayer φ hφ :=
  ⟨X.history.outerDefects, X.history.outerSupportsNonempty,
    X.history.outerSeparated, X.history.intermediate,
    X.history.intermediatePeriodic, X.history.intermediateHmsos,
    X.history.intermediateIsPatch, X.history.outerTetris⟩

/-- The original inner layer represented by a one-component history. -/
def sosPositiveLocality_originalInnerLayer
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    SosInnerHistoryLayer (sosPositiveLocality_originalOuterLayer X) :=
  ⟨X.history.innerDefects, X.history.innerSupportsNonempty,
    X.history.innerSeparated, X.history.finalSurface,
    X.history.finalPeriodic, X.history.finalSos,
    X.history.finalIsPatch, X.history.innerTetris⟩

@[simp] theorem sosPositiveLocality_originalOuterLayer_intermediate
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    (sosPositiveLocality_originalOuterLayer X).intermediate = X.history.intermediate := rfl

@[simp] theorem sosPositiveLocality_originalInnerLayer_defects
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    (sosPositiveLocality_originalInnerLayer X).innerDefects = X.history.innerDefects := rfl

@[simp] theorem sosPositiveLocality_originalInnerLayer_finalSurface
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    (sosPositiveLocality_originalInnerLayer X).finalSurface = X.history.finalSurface := rfl

/-- Transport a component history back from the second reference to the first. -/
noncomputable def sosPositiveLocality_reverseHistoryTransport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    twoStepHistory n Θ₁ Θ₂ φ hφ :=
  sosPositiveLocality_historyTransport
    (hφ := hψ) (hψ := hφ)
    (sosPositiveLocality_componentHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    P
    (sosPositiveLocality_componentHistoryTransport_footprint
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    hφP

/-- The outer layer obtained by reversing component transport. -/
noncomputable def sosPositiveLocality_reverseOuterLayer
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) : SosOuterHistoryLayer φ hφ :=
  sosPositiveLocality_outerLayer
    (hφ := hψ) (hψ := hφ)
    (sosPositiveLocality_componentHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    P
    (sosPositiveLocality_componentHistoryTransport_footprint
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    hφP

/-- The inner layer of the reversed history, packed from the already admissible reversed
history. This retains the same intermediate carrier by construction. -/
noncomputable def sosPositiveLocality_reverseInnerLayer
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    SosInnerHistoryLayer (sosPositiveLocality_reverseOuterLayer
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP) := by
  let R := sosPositiveLocality_reverseHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  let O := sosPositiveLocality_reverseOuterLayer
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  exact ⟨R.innerDefects, R.innerSupportsNonempty, R.innerSeparated,
    R.finalSurface, R.finalPeriodic, R.finalSos, R.finalIsPatch, R.innerTetris⟩

/-- Reversing reference transport recovers the original outer layer. -/
theorem sosPositiveLocality_reverseOuterLayer_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    sosPositiveLocality_reverseOuterLayer
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP =
        sosPositiveLocality_originalOuterLayer X := by
  apply sosPositiveLocality_outerLayer_ext
  · exact sosPositiveLocality_outerDefectFamily_roundtrip
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  · exact sosPositiveLocality_outerIntermediate_roundtrip
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP

/-- The reverse inner layer casts back to the original layer along the outer-family equality.
This is the dependent-family step in the component transport inverse. -/
theorem sosPositiveLocality_reverseInnerLayer_cast_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hO : sosPositiveLocality_reverseOuterLayer
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP =
        sosPositiveLocality_originalOuterLayer X) :
    cast (congrArg (fun O : SosOuterHistoryLayer φ hφ => SosInnerHistoryLayer O) hO)
      (sosPositiveLocality_reverseInnerLayer
        (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP) =
      sosPositiveLocality_originalInnerLayer X := by
  classical
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let hYfoot := sosPositiveLocality_componentHistoryTransport_footprint
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hI : sosPositiveLocality_outerIntermediate
        (hφ := hψ) (hψ := hφ) Y P hYfoot hφP = X.history.intermediate :=
    congrArg SosOuterHistoryLayer.intermediate hO
  have hF := sosPositiveLocality_innerDefectFamily_roundtrip
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP hI
  have hS := sosPositiveLocality_finalSurface_roundtrip
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP hI
  have hD : Finset.image (sosPositiveLocality_axisDefectCast hI)
      (sosPositiveLocality_reverseInnerLayer
        (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP).innerDefects =
        X.history.innerDefects := by
    change Finset.image (sosPositiveLocality_axisDefectCast hI)
      (Finset.univ.image (fun k : HistoryInnerDefect
        (sosPositiveLocality_componentHistoryTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP).history =>
        sosPositiveLocality_innerDefectTransport
          (hφ := hψ) (hψ := hφ)
          (sosPositiveLocality_componentHistoryTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP)
          P
          (sosPositiveLocality_componentHistoryTransport_footprint
            (hφ := hφ) (hψ := hψ) X P hfoot hψP)
          hφP k
          ((sosPositiveLocality_componentHistoryTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP).allDefectsInComponent
              (Sum.inr k)))) = X.history.innerDefects
    rw [Finset.image_image]
    exact hF
  have hS' : (sosPositiveLocality_reverseInnerLayer
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP).finalSurface =
      (sosPositiveLocality_originalInnerLayer X).finalSurface := by
    change (sosPositiveLocality_reverseHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP).finalSurface =
        X.history.finalSurface
    simpa [sosPositiveLocality_reverseHistoryTransport,
      sosPositiveLocality_historyTransport,
      sosTwoStepHistoryAssemble] using hS
  let Oback := sosPositiveLocality_reverseOuterLayer
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  let Oorig := sosPositiveLocality_originalOuterLayer X
  let Iback := sosPositiveLocality_reverseInnerLayer
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  let Iorig := sosPositiveLocality_originalInnerLayer X
  have hO' : Oback = Oorig := hO
  have hI' : Oback.intermediate = Oorig.intermediate := hI
  have hD' : Finset.image (sosPositiveLocality_axisDefectCast hI')
      Iback.innerDefects = Iorig.innerDefects := hD
  have hS'' : Iback.finalSurface = Iorig.finalSurface := hS'
  exact @sosPositiveLocality_innerLayer_cast_ext n Θ₁ Θ₂ φ hφ
    Oback Oorig hO' hI' Iback Iorig hD' hS''

/-- The transported two-stage history is inverted after both dependent layers are reconstructed.
The sigma decomposition of histories handles the change of intermediate carrier. -/
theorem sosPositiveLocality_historyTransport_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    sosPositiveLocality_reverseHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP = X.history := by
  let Oback := sosPositiveLocality_reverseOuterLayer
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  let Iback := sosPositiveLocality_reverseInnerLayer
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  let Oorig := sosPositiveLocality_originalOuterLayer X
  let Iorig := sosPositiveLocality_originalInnerLayer X
  have hO := sosPositiveLocality_reverseOuterLayer_roundtrip
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP
  have hInnerCast := sosPositiveLocality_reverseInnerLayer_cast_roundtrip
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP hO
  have hInner : HEq Iback Iorig :=
    (cast_eq_iff_heq).mp hInnerCast
  have hPair :
      (⟨Oback, Iback⟩ : Σ O : SosOuterHistoryLayer φ hφ,
        SosInnerHistoryLayer O) = ⟨Oorig, Iorig⟩ := Sigma.ext hO hInner
  calc
    sosPositiveLocality_reverseHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP =
      sosTwoStepHistoryAssemble Oback Iback :=
        ((sosTwoStepHistoryLayerEquiv φ hφ).left_inv
          (sosPositiveLocality_reverseHistoryTransport
            (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP)).symm
    _ = sosTwoStepHistoryAssemble Oorig Iorig :=
      congrArg (fun p : Σ O : SosOuterHistoryLayer φ hφ,
        SosInnerHistoryLayer O => sosTwoStepHistoryAssemble p.1 p.2) hPair
    _ = X.history :=
      (sosTwoStepHistoryLayerEquiv φ hφ).left_inv X.history

/-- Two one-component history records over the same reference are equal once their complete
two-step histories agree. The component field is then forced by their all-defects-in-component
conditions and a common vertex of the graph component (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_singleComponentHistory_ext_of_history_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    {X Y : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ}
    (hh : X.history = Y.history) : X = Y := by
  rcases X with ⟨HX, CX, hX⟩
  rcases Y with ⟨HY, CY, hY⟩
  dsimp at hh
  cases hh
  obtain ⟨d, hd⟩ := CX.nonempty_supp
  have hdY : d ∈ CY.supp := hY d
  have hC : CX = CY := SimpleGraph.ConnectedComponent.eq_of_common_vertex hd hdY
  cases hC
  rfl

/-- Reversing the whole component transport recovers the original one-component history. -/
theorem sosPositiveLocality_componentHistoryTransport_roundtrip
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1) :
    sosPositiveLocality_componentHistoryTransport
      (hφ := hψ) (hψ := hφ)
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      P
      (sosPositiveLocality_componentHistoryTransport_footprint
        (hφ := hφ) (hψ := hψ) X P hfoot hψP)
      hφP = X := by
  apply sosPositiveLocality_singleComponentHistory_ext_of_history_eq
  exact sosPositiveLocality_historyTransport_roundtrip
    (hφ := hφ) (hψ := hψ) X P hfoot hψP hφP

/-- Histories whose single carried component has footprint `P`, transported between references
that both contain the same connected pattern with its inherited period identifications. -/
noncomputable def sosPositiveLocality_footprintHistoryEquiv
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
      sosSingleComponentFootprint X = P} ≃
    {Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ //
      sosSingleComponentFootprint Y = P} where
  toFun X := ⟨sosPositiveLocality_componentHistoryTransport
      (hφ := hφ) (hψ := hψ) X.1 P X.2 hψP,
    sosPositiveLocality_componentHistoryTransport_footprint
      (hφ := hφ) (hψ := hψ) X.1 P X.2 hψP⟩
  invFun Y := ⟨sosPositiveLocality_componentHistoryTransport
      (hφ := hψ) (hψ := hφ) Y.1 P Y.2 hφP,
    sosPositiveLocality_componentHistoryTransport_footprint
      (hφ := hψ) (hψ := hφ) Y.1 P Y.2 hφP⟩
  left_inv X := by
    apply Subtype.ext
    exact sosPositiveLocality_componentHistoryTransport_roundtrip
      (hφ := hφ) (hψ := hψ) X.1 P X.2 hψP hφP
  right_inv Y := by
    apply Subtype.ext
    exact sosPositiveLocality_componentHistoryTransport_roundtrip
      (hφ := hψ) (hψ := hφ) Y.1 P Y.2 hφP hψP

/-- Rebasing one connected history component preserves its total two-stage excess. The proof
reindexes the actual outer and inner defect occurrences and uses the local energy identity for
each transported defect (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_componentHistoryTransport_excess
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    (sosPositiveLocality_componentHistoryTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP).history.excess =
      X.history.excess := by
  let Y := sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let e := sosPositiveLocality_historyDefectEquiv
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hall {ρ : PeriodicTorusSurface n Θ₁ Θ₂} {hρ : IsMonotoneSurface ρ.1}
      (Z : SosSingleComponentHistory n Θ₁ Θ₂ ρ hρ) :
      sosComponentTotalExcess Z.history Z.component =
        ∑ d : HistoryDefect Z.history, sosHistoryMemberExcess Z.history d := by
    rw [sosComponentTotalExcess_eq_sum_memberExcess]
    unfold sosComponentMemberExcessSum
    apply Finset.sum_congr rfl
    intro d _
    simp [Z.allDefectsInComponent d]
  have hmem (d : HistoryDefect X.history) :
      sosHistoryMemberExcess Y.history (e d) =
        sosHistoryMemberExcess X.history d := by
    cases d with
    | inl a =>
        change (axisTorusDefectExcess
          (sosPositiveLocality_outerHistoryDefectEquiv
            (hφ := hφ) (hψ := hψ) X P hfoot hψP a).val : ℝ) =
          (axisTorusDefectExcess a.val : ℝ)
        exact_mod_cast sosPositiveLocality_outerDefectTransport_excess
          (hφ := hφ) (hψ := hψ) X P hfoot hψP a
    | inr g =>
        change (axisTorusDefectExcess
          (sosPositiveLocality_innerHistoryDefectEquiv
            (hφ := hφ) (hψ := hψ) X P hfoot hψP g).val : ℝ) =
          (axisTorusDefectExcess g.val : ℝ)
        exact_mod_cast sosPositiveLocality_innerDefectTransport_excess
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g
          (X.allDefectsInComponent (Sum.inr g))
  calc
    Y.history.excess = sosComponentTotalExcess Y.history Y.component :=
      sosSingleComponentHistory_excess_eq_component Y
    _ = ∑ d : HistoryDefect Y.history, sosHistoryMemberExcess Y.history d := hall Y
    _ = ∑ d : HistoryDefect X.history, sosHistoryMemberExcess X.history d := by
      symm
      exact Fintype.sum_equiv e _ _ (fun d => (hmem d).symm)
    _ = sosComponentTotalExcess X.history X.component := (hall X).symm
    _ = X.history.excess := (sosSingleComponentHistory_excess_eq_component X).symm

/-- Reindex the footprint-filtered component series using the transported history equivalence. -/
theorem sosPositiveLocalCoefficient_eq_of_footprintHistoryEquiv
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    sosPositiveLocalCoefficient t φ hφ P =
      sosPositiveLocalCoefficient t ψ hψ P := by
  classical
  let e := sosPositiveLocality_footprintHistoryEquiv
    (hφ := hφ) (hψ := hψ) P hφP hψP
  have hweight (X : {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
      sosSingleComponentFootprint X = P}) :
      sosPositiveHistoryWeight t (e X).1.history =
        sosPositiveHistoryWeight t X.1.history := by
    change sosPositiveHistoryWeight t
      (sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X.1 P X.2 hψP).history = _
    unfold sosPositiveHistoryWeight
    rw [sosPositiveLocality_componentHistoryTransport_excess]
  unfold sosPositiveLocalCoefficient
  calc
    (∑' X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ,
        if sosSingleComponentFootprint X = P then
          sosPositiveHistoryWeight t X.history else 0) =
      ∑' X : {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
          sosSingleComponentFootprint X = P},
        sosPositiveHistoryWeight t X.1.history := by
          exact (tsum_subtype
            ({X | sosSingleComponentFootprint X = P})
            (fun X => sosPositiveHistoryWeight t X.history)).symm
    _ = ∑' X : {X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ //
          sosSingleComponentFootprint X = P},
        sosPositiveHistoryWeight t (e X).1.history := by
          apply tsum_congr
          intro X
          exact (hweight X).symm
    _ = ∑' Y : {Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ //
          sosSingleComponentFootprint Y = P},
        sosPositiveHistoryWeight t Y.1.history :=
          e.tsum_eq (fun Y => sosPositiveHistoryWeight t Y.1.history)
    _ = ∑' Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ,
          if sosSingleComponentFootprint Y = P then
            sosPositiveHistoryWeight t Y.history else 0 := by
          exact tsum_subtype
            ({Y | sosSingleComponentFootprint Y = P})
            (fun Y => sosPositiveHistoryWeight t Y.history)

/-- Two monotone torus references containing the same connected lifted pattern give the same
one-component SOS coefficient. The set of oriented faces carries the prescribed period
identifications, so the equivalence transports the actual quotient histories with their inherited
offsets (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ)
    (P : Set OrientedReferenceFace)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    sosPositiveLocalCoefficient t φ hφ P =
      sosPositiveLocalCoefficient t ψ hψ P := by
  exact sosPositiveLocalCoefficient_eq_of_footprintHistoryEquiv
    t P hφP hψP

/-!
## `st:sos-positive-locality`

Lean declaration, verbatim:

```lean
theorem sosPositiveLocality
    {n Θ₁ Θ₂ : ℕ+} (t : ℝ)
    (P : Set OrientedReferenceFace)
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (hφP : P ⊆ orientedReferenceFaces φ.1)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    sosPositiveLocalCoefficient t φ hφ P =
      sosPositiveLocalCoefficient t ψ hψ P
```

* Source parameter, inverse temperature: `t`.
* Source pattern with prescribed period identifications: `P`; its oriented faces retain period
  offsets, including for contractible footprints whose full periodic lifts are disconnected.
* Source quantifier, any monotone tiling containing `P`: `φ`, `ψ`, `hφ`, `hψ`, `hφP`, and `hψP`.
* Conclusion, histories and weights defining `c^SOS_t(P)` are determined by `P` independently
  of the containing tiling: equality of the two `sosPositiveLocalCoefficient` values. The proof
  constructs inverse transports on the footprint-`P` history subtypes and preserves each history
  excess, hence its source weight.
* Constant scope: the statement introduces no additional mathematical constants.

-/

end
end TiltedIsing.Impl.Sos

end
