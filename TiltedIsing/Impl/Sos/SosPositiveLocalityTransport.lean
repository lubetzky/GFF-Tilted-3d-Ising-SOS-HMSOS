-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosPositiveLocality

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

/-- Direction-one reference dots determine the full x₂-sorting columns by the same graph-height
argument (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_referenceEq_of_commonFacePatch_axis1
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (N : Set Square) (P : Set OrientedReferenceFace)
    (hpatch : axisReferenceFootprint 1 φ.1 N ⊆ P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∀ c : Cube, axisPlanePoint 1 c ∈ N → φ.1 c = ψ.1 c := by
  let a : Square → ℤ := fun v => charge (axisDefectSupport.axisFiber 1 φ.1 v)
  let b : Square → ℤ := fun v => charge (axisDefectSupport.axisFiber 1 ψ.1 v)
  have hendsφ : HasFiberEnds 1 φ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1
      φ.property.choose_spec 1
  have hendsψ : HasFiberEnds 1 ψ.1 :=
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ ψ.property.choose ψ.1
      ψ.property.choose_spec 1
  have hgraphφ : AxisHeightGraph 1 φ.1 a := by
    simpa [a] using axisHeightGraph_of_antitone 1 φ.1 hφ.2.1 hendsφ
  have hgraphψ : AxisHeightGraph 1 ψ.1 b := by
    simpa [b] using axisHeightGraph_of_antitone 1 ψ.1 hψ.2.1 hendsψ
  intro c hc
  let v := axisPlanePoint 1 c
  have hdotφ : axisColumnDot 1 v (a v) ∈ axisReferenceFootprint 1 φ.1 N :=
    axisColumnDot_mem 1 φ.1 a hgraphφ N v hc
  have hdotψ : axisColumnDot 1 v (a v) ∈ orientedReferenceFaces ψ.1 :=
    hψP (hpatch hdotφ)
  have hheight : a v = b v :=
    (axisColumnDot_mem_iff 1 ψ.1 b hgraphψ v (a v)).mp hdotψ
  have hcoord : axisColumnCube 1 v (cubeCoord c 1) = c := by
    simp [v, axisColumnCube, axisDefectSupport.axisFiberBase, axisPlanePoint,
      cubeCoord, setCubeCoord]
  calc
    φ.1 c = φ.1 (axisColumnCube 1 v (cubeCoord c 1)) := by rw [hcoord]
    _ = decide (cubeCoord c 1 < a v) := hgraphφ v (cubeCoord c 1)
    _ = decide (cubeCoord c 1 < b v) := by rw [hheight]
    _ = ψ.1 (axisColumnCube 1 v (cubeCoord c 1)) :=
      (hgraphψ v (cubeCoord c 1)).symm
    _ = ψ.1 c := by rw [hcoord]

/-- Every x₂-sorting face in an inner support window is carried into the component pattern.
A face already present in the intermediate is carried to itself; a face removed by the outer
patch lies in the removing defect's assigned footprint (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerReferencePatch_subset_component
    {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (g : HistoryInnerDefect X.history)
    (hg : Sum.inr g ∈ X.component.supp) :
    axisReferenceFootprint 1 φ.1 (nbhd2 (axisSupportLift 1 g.val.support)) ⊆ P := by
  intro q hq
  rcases hq with ⟨hqφ, hq0, hq1⟩
  by_cases hqH : q ∈ orientedReferenceFaces X.history.intermediate
  · have hqInner : q ∈ historyInnerFootprint X.history g := by
      change q ∈ axisReferenceFootprint 1 X.history.intermediate
        (nbhd2 (axisSupportLift 1 g.val.support))
      exact ⟨hqH, hq0, hq1⟩
    have hcarrier : q ∈ historyFaceCarrier X.history q := by
      rw [Interface.historyFaceCarrier_eq_singleton X.history q ⟨hqH, hqφ⟩]
      simp
    have hcarried : q ∈ historyCarriedFootprint X.history g :=
      Set.mem_iUnion₂.mpr ⟨q, hqInner, hcarrier⟩
    have hcomponent := Interface.historyAssignedFootprint_subset_component
      X.history (Sum.inr g)
    have hsame :
        (historyOverlapGraph X.history).connectedComponentMk (Sum.inr g) = X.component :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff X.component (Sum.inr g)).mp hg
    have hqX : q ∈ Interface.historyFootprint X.history X.component := by
      simpa [hsame] using hcomponent hcarried
    rw [← hfoot]
    exact hqX
  · have hqNotCombined : q ∉ orientedReferenceFaces
        (combineAxisDefectFamily n Θ₁ Θ₂ 0 φ.1 X.history.outerDefects
          X.history.outerSeparated) := by
      simpa [X.history.intermediateIsPatch] using hqH
    obtain ⟨a, ha, hremoved⟩ := Interface.combineAxisDefectFamily_removed_face
      X.history.outerDefects X.history.outerSeparated q ⟨hqφ, hqNotCombined⟩
    have hassigned : q ∈ historyAssignedFootprint X.history (Sum.inl ⟨a, ha⟩) := by
      change q ∈ historyOuterFootprint X.history ⟨a, ha⟩
      exact Interface.axisDefectRemovedFaces_subset a hremoved
    have hcomponent := Interface.historyAssignedFootprint_subset_component
      X.history (Sum.inl ⟨a, ha⟩)
    have houterComponent : Sum.inl (⟨a, ha⟩ : HistoryOuterDefect X.history) ∈
        X.component.supp := X.allDefectsInComponent (Sum.inl ⟨a, ha⟩)
    have hsame :
        (historyOverlapGraph X.history).connectedComponentMk
          (Sum.inl (⟨a, ha⟩ : HistoryOuterDefect X.history)) = X.component :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff X.component _).mp houterComponent
    have hqX : q ∈ Interface.historyFootprint X.history X.component := by
      simpa [hsame] using hcomponent hassigned
    rw [← hfoot]
    exact hqX

/-- The common component pattern fixes every original-reference column in an inner support window.
The window's direction-one faces are carried either directly or by their outer defect
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerReferenceEq_of_componentPattern
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history)
    (hg : Sum.inr g ∈ X.component.supp) :
    ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
        φ.1 c = ψ.1 c := by
  exact sosPositiveLocality_referenceEq_of_commonFacePatch_axis1 φ ψ hφ hψ _ P
    (sosPositiveLocality_innerReferencePatch_subset_component X P hfoot g hg) hψP


/-- The rebuilt intermediate agrees with the old intermediate on every inner support window.
The component pattern first fixes the original reference columns there, and outer re-patching then
preserves the intermediate (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerIntermediateEq_of_componentPattern
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history)
    (hg : Sum.inr g ∈ X.component.supp) :
    ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
        sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
          X P hfoot hψP c = X.history.intermediate c := by
  intro c hc
  exact sosPositiveLocality_outerIntermediate_eq_of_referenceEq
    (hφ := hφ) (hψ := hψ) X P hfoot hψP c
    (sosPositiveLocality_innerReferenceEq_of_componentPattern
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg c hc)

/-- Rebase an inner defect onto the intermediate generated over the second reference. The
isolated SOS test is preserved because the intermediate agrees on the full two-square support
window (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_innerDefectTransport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history) (hg : Sum.inr g ∈ X.component.supp) :
    AxisTorusDefect n Θ₁ Θ₂ 1
      (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) :=
  sosRebasedInnerDefect g.val
    ((twoStepHistory_perDefectAdmissible X.history).2 g.val g.property)
    (sosPositiveLocality_outerIntermediate_periodic
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosPositiveLocality_outerIntermediate_hmsos
      (hφ := hφ) (hψ := hψ) X P hfoot hψP)
    (sosPositiveLocality_innerIntermediateEq_of_componentPattern
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg)

/-- Inner re-basing keeps the quotient support exactly. -/
@[simp] theorem sosPositiveLocality_innerDefectTransport_support
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history) (hg : Sum.inr g ∈ X.component.supp) :
    (sosPositiveLocality_innerDefectTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg).support = g.val.support := rfl

/-- The inner isolated excess is preserved by the re-basing. The bond endpoints lie in the
support window, where the two intermediate surfaces agree (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerDefectTransport_excess
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history) (hg : Sum.inr g ∈ X.component.supp) :
    axisTorusDefectExcess
        (sosPositiveLocality_innerDefectTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg) =
      axisTorusDefectExcess g.val := by
  let Hnew := sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let τold : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨X.history.intermediate, X.history.intermediatePeriodic⟩
  let τnew : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨Hnew, sosPositiveLocality_outerIntermediate_periodic
      (hφ := hφ) (hψ := hψ) X P hfoot hψP⟩
  have hlocal : ∀ c : Cube,
      axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) →
        τnew.1 c = τold.1 c := by
    intro c hc
    exact sosPositiveLocality_innerIntermediateEq_of_componentPattern
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg c hc
  have href : ∀ b : Bond,
      (axisPlanePoint 1 b.1 ∈ axisSupportLift 1 g.val.support ∨
        axisPlanePoint 1 (b.1 + TiltedIsing.unitVec b.2) ∈
          axisSupportLift 1 g.val.support) →
      τnew.1 b.1 = τold.1 b.1 ∧
        τnew.1 (b.1 + TiltedIsing.unitVec b.2) =
          τold.1 (b.1 + TiltedIsing.unitVec b.2) := by
    intro b hb
    let D := axisSupportLift 1 g.val.support
    let x := axisPlanePoint 1 b.1
    let y := axisPlanePoint 1 (b.1 + TiltedIsing.unitVec b.2)
    have hxy := Interface.axisBondColumns_related 1 b
    have hselfN {p : Square} (hp : p ∈ D) : p ∈ nbhd2 D := by
      exact Interface.mem_nbhd2_of_sqStarDist_le
        (a := p) (x := p) hp (by simp [sqStarDist_eq_supDist])
    have hxN : x ∈ nbhd2 D := by
      rcases hb with hx | hy
      · exact hselfN hx
      · rcases hxy with hxy | hxy
        · have hxD : x ∈ D := by
            change axisPlanePoint 1 b.1 ∈ D
            rw [hxy]
            exact hy
          exact hselfN hxD
        · exact carried_mem_nbhd2_of_adjacent hy (sqStarGraph.adj_symm hxy)
    have hyN : y ∈ nbhd2 D := by
      rcases hb with hx | hy
      · rcases hxy with hxy | hxy
        · have hyD : y ∈ D := by
            change axisPlanePoint 1 (b.1 + TiltedIsing.unitVec b.2) ∈ D
            rw [← hxy]
            exact hx
          exact hselfN hyD
        · exact carried_mem_nbhd2_of_adjacent hx hxy
      · exact hselfN hy
    exact ⟨hlocal b.1 (by simpa [D, x] using hxN),
      hlocal (b.1 + TiltedIsing.unitVec b.2) (by simpa [D, y] using hyN)⟩
  have henergy := sosPositiveLocality_rebase_energy
    (i := 1) (τ := τold) g.val τnew href
  have henergyR :
      (TiltedIsing.isingEnergy n
        (rebaseAxisDefectPatch ({g.val} :
          Finset (AxisTorusDefect n Θ₁ Θ₂ 1 X.history.intermediate))
          (sosPositiveLocality_singletonSeparated g.val) Hnew) : ℝ) -
          TiltedIsing.isingEnergy n Hnew =
        (TiltedIsing.isingEnergy n g.val.configuration : ℝ) -
          TiltedIsing.isingEnergy n X.history.intermediate := by
    exact_mod_cast henergy
  have hcast :
      (axisTorusDefectExcess
        (sosPositiveLocality_innerDefectTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg) : ℝ) =
        (axisTorusDefectExcess g.val : ℝ) := by
    rw [axisTorusDefectExcess_eq,
      axisTorusDefectExcess_eq g.val]
    simpa [sosPositiveLocality_innerDefectTransport, sosRebasedInnerDefect,
      Hnew, τnew, τold] using henergyR
  exact_mod_cast hcast

/-- The transported inner defect is injective on the original inner family: its support is
unchanged, and the original supports are separated and nonempty. -/
theorem sosPositiveLocality_innerDefectTransport_injective
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    Function.Injective (fun g : HistoryInnerDefect X.history =>
      sosPositiveLocality_innerDefectTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP g (X.allDefectsInComponent (Sum.inr g))) := by
  intro g k hEq
  apply Subtype.ext
  by_contra hne
  have hs : g.val.support = k.val.support := by
    have h := congrArg
      (fun d : AxisTorusDefect n Θ₁ Θ₂ 1
        (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) => d.support) hEq
    simpa using h
  obtain ⟨q, hq⟩ := X.history.innerSupportsNonempty g.val g.property
  have hq' : q ∈ k.val.support := by rw [← hs]; exact hq
  exact X.history.innerSeparated g.val g.property k.val k.property hne q hq q hq'
    (Or.inl rfl)

/-- The finite inner family obtained by transporting every inner defect of the component. -/
noncomputable def sosPositiveLocality_innerDefectFamily
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    Finset (AxisTorusDefect n Θ₁ Θ₂ 1
      (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
        X P hfoot hψP)) :=
  Finset.univ.image (fun g : HistoryInnerDefect X.history =>
    sosPositiveLocality_innerDefectTransport (hφ := hφ) (hψ := hψ)
      X P hfoot hψP g (X.allDefectsInComponent (Sum.inr g)))

/-- The transported inner family remains separated because all its quotient supports are the
original supports. -/
theorem sosPositiveLocality_innerDefectFamily_separated
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    AxisDefectFamilySeparated
      (sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) := by
  intro d hd e he hne q hq r hr htouch
  rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
  rcases Finset.mem_image.mp he with ⟨k, -, rfl⟩
  have hgk : g ≠ k := by
    intro hEq
    subst k
    exact hne rfl
  have hgk' : g.val ≠ k.val := by
    intro he
    apply hgk
    exact Subtype.ext he
  have hq' : q ∈ g.val.support := by simpa using hq
  have hr' : r ∈ k.val.support := by simpa using hr
  exact X.history.innerSeparated g.val g.property k.val k.property hgk' q hq' r hr' htouch

/-- The transported inner family retains the nonempty-support condition. -/
theorem sosPositiveLocality_innerDefectFamily_supportsNonempty
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∀ d ∈ sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
        X P hfoot hψP, d.support.Nonempty := by
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
  exact X.history.innerSupportsNonempty g.val g.property

/-- The second-stage patch formed by all transported inner defects. -/
noncomputable def sosPositiveLocality_finalSurface
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) : Cube → Bool :=
  combineAxisDefectFamily n Θ₁ Θ₂ 1
    (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)
    (sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)
    (sosPositiveLocality_innerDefectFamily_separated (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)

/-- The final transported patch is periodic. -/
theorem sosPositiveLocality_finalSurface_periodic
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    ∃ M : ℕ, sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
      X P hfoot hψP ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M := by
  let H := sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨H, sosPositiveLocality_outerIntermediate_periodic
      (hφ := hφ) (hψ := hψ) X P hfoot hψP⟩
  let G := sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let hG := sosPositiveLocality_innerDefectFamily_separated
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hp := rebaseAxisDefectPatch_periodic G hG τ
  have hpatch : rebaseAxisDefectPatch G hG H =
      sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
        X P hfoot hψP := by
    funext c
    exact rebaseAxisDefectPatch_eq_of_reference_eq G hG H c rfl
  rw [← hpatch]
  exact hp

/-- The final patch maps back to the transported intermediate under the x₂ step. -/
theorem sosPositiveLocality_finalSurface_tetrisImage
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    tetris 1 (sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
      X P hfoot hψP) =
        sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
          X P hfoot hψP := by
  let H := sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let τ : PeriodicTorusSurface n Θ₁ Θ₂ :=
    ⟨H, sosPositiveLocality_outerIntermediate_periodic
      (hφ := hφ) (hψ := hψ) X P hfoot hψP⟩
  apply combineAxisDefectFamily_tetrisImage 1 τ
    (sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)
    (sosPositiveLocality_innerDefectFamily_separated (hφ := hφ) (hψ := hψ)
      X P hfoot hψP)
  · exact tetris_eq_self_of_antitone 1 H
      (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ τ.property.choose H
        τ.property.choose_spec 1)
      (carriedHmsos_antitoneIn1 H
        (sosPositiveLocality_outerIntermediate_hmsos
          (hφ := hφ) (hψ := hψ) X P hfoot hψP))
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
    exact (sosPositiveLocality_innerDefectTransport
      (hφ := hφ) (hψ := hψ) X P hfoot hψP g
      (X.allDefectsInComponent (Sum.inr g))).tetrisImage

/-- The transported final patch is SOS because every rebased isolated inner state passes its
local x₃ monotonicity test (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_finalSurface_isSos
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) :
    IsSosInputSurface (sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
      X P hfoot hψP) := by
  let O := sosPositiveLocality_outerLayer (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let G := sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let hG := sosPositiveLocality_innerDefectFamily_separated
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  let S := sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  have hSperiodic := sosPositiveLocality_finalSurface_periodic
    (hφ := hφ) (hψ := hψ) X P hfoot hψP
  have hiff := twoStepHistory_perDefectAdmissibility_iff ψ hψ
    O.outerDefects O.outerSeparated O.intermediate O.intermediatePeriodic rfl
    G hG S rfl
  have houter : ∀ d ∈ O.outerDefects, IsHMSOSSurface d.configuration := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨a, -, rfl⟩
    exact sosPositiveLocality_rebase_outerHmsos ψ hψ a.val
      ((twoStepHistory_perDefectAdmissible X.history).1 a.val a.property)
      (fun c hc => (sosPositiveLocality_outerReferenceEq_of_componentPattern
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a c hc).symm)
  have hinner : ∀ d ∈ G, IsSosInputSurface d.configuration := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨g, -, rfl⟩
    change AntitoneIn 2
      (rebaseAxisDefectPatch ({g.val} :
        Finset (AxisTorusDefect n Θ₁ Θ₂ 1 X.history.intermediate))
        (sosPositiveLocality_singletonSeparated g.val) O.intermediate)
    exact sosRebasedInner_antitoneIn2 g.val
      ((twoStepHistory_perDefectAdmissible X.history).2 g.val g.property)
      O.intermediateHmsos
      (sosPositiveLocality_innerIntermediateEq_of_componentPattern
        (hφ := hφ) (hψ := hψ) X P hfoot hψP g
        (X.allDefectsInComponent (Sum.inr g)))
  exact (hiff.2 ⟨houter, hinner⟩).2

/-- Assemble the transported outer and inner layers into an admissible two-step history over
the second reference (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
noncomputable def sosPositiveLocality_historyTransport
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1) : twoStepHistory n Θ₁ Θ₂ ψ hψ := by
  let O := sosPositiveLocality_outerLayer (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let I : SosInnerHistoryLayer O :=
    ⟨sosPositiveLocality_innerDefectFamily (hφ := hφ) (hψ := hψ)
        X P hfoot hψP,
      sosPositiveLocality_innerDefectFamily_supportsNonempty
        (hφ := hφ) (hψ := hψ) X P hfoot hψP,
      sosPositiveLocality_innerDefectFamily_separated
        (hφ := hφ) (hψ := hψ) X P hfoot hψP,
      sosPositiveLocality_finalSurface (hφ := hφ) (hψ := hψ)
        X P hfoot hψP,
      sosPositiveLocality_finalSurface_periodic
        (hφ := hφ) (hψ := hψ) X P hfoot hψP,
      sosPositiveLocality_finalSurface_isSos
        (hφ := hφ) (hψ := hψ) X P hfoot hψP,
      rfl,
      sosPositiveLocality_finalSurface_tetrisImage
        (hφ := hφ) (hψ := hψ) X P hfoot hψP⟩
  exact sosTwoStepHistoryAssemble O I

/-- A source outer defect represented in the transported history's actual outer carrier. -/
noncomputable def sosPositiveLocality_outerHistoryDefectMap
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : HistoryOuterDefect X.history) :
    HistoryOuterDefect
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) :=
  ⟨sosPositiveLocality_outerDefectTransport (hφ := hφ) (hψ := hψ)
      X P hfoot hψP a,
    Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩

/-- A source inner defect represented in the transported history's actual inner carrier. -/
noncomputable def sosPositiveLocality_innerHistoryDefectMap
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history) :
    HistoryInnerDefect
      (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) :=
  ⟨sosPositiveLocality_innerDefectTransport (hφ := hφ) (hψ := hψ)
      X P hfoot hψP g (X.allDefectsInComponent (Sum.inr g)),
    Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩⟩

/-- Outer reference footprints are unchanged under the local transport. -/
theorem sosPositiveLocality_outerFootprint_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (a : HistoryOuterDefect X.history) :
    historyOuterFootprint X.history a =
      historyOuterFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP)
        (sosPositiveLocality_outerHistoryDefectMap
          (hφ := hφ) (hψ := hψ) X P hfoot hψP a) := by
  let N := nbhd2 (axisSupportLift 0 a.val.support)
  have hlocal := sosPositiveLocality_outerReferenceEq_of_componentPattern
    (hφ := hφ) (hψ := hψ) X P hfoot hψP a
  have hpatch : axisReferenceFootprint 0 φ.1 N =
      axisReferenceFootprint 0 ψ.1 N := by
    ext q
    constructor
    · rintro ⟨hq, hq0, hq1⟩
      exact ⟨(Interface.orientedReferenceFaces_mem_congr φ.1 ψ.1 q
        (hlocal q.1.1 hq0) (hlocal (q.1.1 + TiltedIsing.unitVec q.1.2) hq1)).mp hq,
        hq0, hq1⟩
    · rintro ⟨hq, hq0, hq1⟩
      exact ⟨(Interface.orientedReferenceFaces_mem_congr φ.1 ψ.1 q
        (hlocal q.1.1 hq0) (hlocal (q.1.1 + TiltedIsing.unitVec q.1.2) hq1)).mpr hq,
        hq0, hq1⟩
  change axisReferenceFootprint 0 φ.1 N =
    axisReferenceFootprint 0 ψ.1 (nbhd2 (axisSupportLift 0
      (sosPositiveLocality_outerDefectTransport
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a).support))
  rw [sosPositiveLocality_outerDefectTransport_support
    (hφ := hφ) (hψ := hψ) X P hfoot hψP a]
  exact hpatch

/-- The inner reference footprints are unchanged since the two intermediate configurations agree
on the inner support window. -/
theorem sosPositiveLocality_innerFootprint_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history) :
    historyInnerFootprint X.history g =
      historyInnerFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP)
        (sosPositiveLocality_innerHistoryDefectMap
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g) := by
  let N := nbhd2 (axisSupportLift 1 g.val.support)
  have hlocal := sosPositiveLocality_innerIntermediateEq_of_componentPattern
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g
    (X.allDefectsInComponent (Sum.inr g))
  have hpatch : axisReferenceFootprint 1
      (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
        X P hfoot hψP) N =
      axisReferenceFootprint 1 X.history.intermediate N := by
    ext q
    constructor
    · rintro ⟨hq, hq0, hq1⟩
      exact ⟨(Interface.orientedReferenceFaces_mem_congr
        (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) X.history.intermediate q
        (hlocal q.1.1 hq0) (hlocal (q.1.1 + TiltedIsing.unitVec q.1.2) hq1)).mp hq,
        hq0, hq1⟩
    · rintro ⟨hq, hq0, hq1⟩
      exact ⟨(Interface.orientedReferenceFaces_mem_congr
        (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) X.history.intermediate q
        (hlocal q.1.1 hq0) (hlocal (q.1.1 + TiltedIsing.unitVec q.1.2) hq1)).mpr hq,
        hq0, hq1⟩
  change axisReferenceFootprint 1 X.history.intermediate N =
    axisReferenceFootprint 1
      (sosPositiveLocality_outerIntermediate (hφ := hφ) (hψ := hψ)
        X P hfoot hψP)
      (nbhd2 (axisSupportLift 1
        (sosPositiveLocality_innerDefectTransport
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g
          (X.allDefectsInComponent (Sum.inr g))).support))
  rw [sosPositiveLocality_innerDefectTransport_support
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g
    (X.allDefectsInComponent (Sum.inr g))]
  exact hpatch.symm

/-- The face carrier used by an inner defect is preserved on its local footprint. A face already
present in the final reference has the singleton carrier; a newly created face keeps its unique
outer creator and that creator's footprint (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerFaceCarrier_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history)
    (hg : Sum.inr g ∈ X.component.supp)
    (q : OrientedReferenceFace)
    (hq : q ∈ historyInnerFootprint X.history g) :
    historyFaceCarrier X.history q =
      historyFaceCarrier
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP) q := by
  let Hnew := sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  have href := sosPositiveLocality_innerReferenceEq_of_componentPattern
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg
  have hinter := sosPositiveLocality_innerIntermediateEq_of_componentPattern
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg
  have href0 : φ.1 q.1.1 = ψ.1 q.1.1 := href q.1.1 hq.2.1
  have href1 : φ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) =
      ψ.1 (q.1.1 + TiltedIsing.unitVec q.1.2) := href
        (q.1.1 + TiltedIsing.unitVec q.1.2) hq.2.2
  have hinter0 : Hnew.intermediate q.1.1 = X.history.intermediate q.1.1 :=
    hinter q.1.1 hq.2.1
  have hinter1 : Hnew.intermediate (q.1.1 + TiltedIsing.unitVec q.1.2) =
      X.history.intermediate (q.1.1 + TiltedIsing.unitVec q.1.2) :=
    hinter (q.1.1 + TiltedIsing.unitVec q.1.2) hq.2.2
  have hrefmem : q ∈ orientedReferenceFaces ψ.1 ↔
      q ∈ orientedReferenceFaces φ.1 :=
    Interface.orientedReferenceFaces_mem_congr ψ.1 φ.1 q href0.symm href1.symm
  have hintermem : q ∈ orientedReferenceFaces Hnew.intermediate ↔
      q ∈ orientedReferenceFaces X.history.intermediate :=
    Interface.orientedReferenceFaces_mem_congr Hnew.intermediate
      X.history.intermediate q hinter0 hinter1
  by_cases hqφ : q ∈ orientedReferenceFaces φ.1
  · have hqH : q ∈ orientedReferenceFaces X.history.intermediate := hq.1
    have hqP : q ∈ P := by
      have hqCarrier : q ∈ historyFaceCarrier X.history q := by
        rw [Interface.historyFaceCarrier_eq_singleton X.history q ⟨hqH, hqφ⟩]
        simp
      have hqCarried : q ∈ historyCarriedFootprint X.history g :=
        Set.mem_iUnion₂.mpr ⟨q, hq, hqCarrier⟩
      have hsame :
          (historyOverlapGraph X.history).connectedComponentMk (Sum.inr g) =
            X.component :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff X.component
          (Sum.inr g)).mp hg
      have hassigned := Interface.historyAssignedFootprint_subset_component
        X.history (Sum.inr g)
      have hassigned' : historyAssignedFootprint X.history (Sum.inr g) ⊆
          Interface.historyFootprint X.history X.component := by
        simpa [hsame] using hassigned
      rw [← hfoot]
      exact hassigned' hqCarried
    have hqψ : q ∈ orientedReferenceFaces ψ.1 := hψP hqP
    have hqNew : q ∈ orientedReferenceFaces Hnew.intermediate :=
      hintermem.mpr hqH
    rw [Interface.historyFaceCarrier_eq_singleton X.history q ⟨hqH, hqφ⟩,
      Interface.historyFaceCarrier_eq_singleton Hnew q ⟨hqNew, hqψ⟩]
  · have hqNotψ : q ∉ orientedReferenceFaces ψ.1 := by
      intro hqψ
      exact hqφ ((hrefmem).mp hqψ)
    have hqH : q ∈ orientedReferenceFaces X.history.intermediate := hq.1
    have hqNew : q ∈ orientedReferenceFaces Hnew.intermediate :=
      hintermem.mpr hqH
    have hqOldAdded : q ∈ orientedReferenceFaces X.history.intermediate \
        orientedReferenceFaces φ.1 := ⟨hqH, hqφ⟩
    obtain ⟨aOld, haddOld, hcreator⟩ := Interface.history_unique_creator
      X.history q hqOldAdded
    let aNew := sosPositiveLocality_outerHistoryDefectMap
      (hφ := hφ) (hψ := hψ) X P hfoot hψP aOld
    have hconfig : ∀ c ∈ ({q.1.1, q.1.1 + TiltedIsing.unitVec q.1.2} : Set Cube),
        aNew.val.configuration c = aOld.val.configuration c := by
      intro c hc
      have hwindow : axisPlanePoint 1 c ∈ nbhd2 (axisSupportLift 1 g.val.support) := by
        rcases hc with rfl | rfl
        · exact hq.2.1
        · exact hq.2.2
      by_cases hs : (QuotientAddGroup.mk (axisPlanePoint 0 c) :
          AxisSquareTorus n Θ₁ Θ₂ 0) ∈ aOld.val.support
      · change rebaseAxisDefectPatch ({aOld.val} :
          Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
          (sosPositiveLocality_singletonSeparated aOld.val) ψ.1 c =
          aOld.val.configuration c
        exact sosPositiveLocality_rebase_value_on_support aOld.val c hs
      · have hrebased : aNew.val.configuration c = ψ.1 c := by
          change rebaseAxisDefectPatch ({aOld.val} :
            Finset (AxisTorusDefect n Θ₁ Θ₂ 0 φ.1))
            (sosPositiveLocality_singletonSeparated aOld.val) ψ.1 c = ψ.1 c
          exact sosPositiveLocality_rebase_value_off_support aOld.val c hs
        rw [hrebased, axisTorusDefect_eq_off_support aOld.val c hs]
        exact (href c hwindow).symm
    have haddNew : q ∈ axisDefectAddedFaces aNew.val := by
      have hface := Interface.orientedReferenceFaces_mem_congr
        aOld.val.configuration aNew.val.configuration q
        (hconfig q.1.1 (Or.inl rfl)).symm
        (hconfig (q.1.1 + TiltedIsing.unitVec q.1.2) (Or.inr rfl)).symm
      exact ⟨hface.mp haddOld.1, hqNotψ⟩
    have hNewAdded : q ∈ orientedReferenceFaces Hnew.intermediate \
        orientedReferenceFaces ψ.1 := ⟨hqNew, hqNotψ⟩
    rw [Interface.historyFaceCarrier_eq_outerFootprint X.history q
        hqOldAdded aOld haddOld,
      Interface.historyFaceCarrier_eq_outerFootprint Hnew q
        hNewAdded aNew haddNew,
      sosPositiveLocality_outerFootprint_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hψP aOld]

/-- Rebuilding an intermediate from the same component pattern preserves each inner defect's
carried footprint (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_innerCarriedFootprint_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (g : HistoryInnerDefect X.history)
    (hg : Sum.inr g ∈ X.component.supp) :
    historyCarriedFootprint X.history g =
      historyCarriedFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP)
        (sosPositiveLocality_innerHistoryDefectMap
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g) := by
  let Hnew := sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
    X P hfoot hψP
  let gNew := sosPositiveLocality_innerHistoryDefectMap
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g
  have hinner := sosPositiveLocality_innerFootprint_eq
    (hφ := hφ) (hψ := hψ) X P hfoot hψP g
  ext r
  constructor
  · intro hr
    rcases Set.mem_iUnion₂.mp hr with ⟨q, hq, hqr⟩
    refine Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩
    · rw [← hinner]
      exact hq
    · exact (congrArg (fun S : Set OrientedReferenceFace => r ∈ S)
        (sosPositiveLocality_innerFaceCarrier_eq
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg q hq)).mp hqr
  · intro hr
    rcases Set.mem_iUnion₂.mp hr with ⟨q, hq, hqr⟩
    refine Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩
    · rw [hinner]
      exact hq
    · exact (congrArg (fun S : Set OrientedReferenceFace => r ∈ S)
        (sosPositiveLocality_innerFaceCarrier_eq
          (hφ := hφ) (hψ := hψ) X P hfoot hψP g hg q
          (by rw [hinner]; exact hq))).mpr hqr

/-- The assigned plaquette set is preserved for either type of history defect. This is the local
incidence equality needed to transport the overlap graph (Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). -/
theorem sosPositiveLocality_assignedFootprint_eq
    {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ)
    (P : Set OrientedReferenceFace)
    (hfoot : sosSingleComponentFootprint X = P)
    (hψP : P ⊆ orientedReferenceFaces ψ.1)
    (d : HistoryDefect X.history)
    (hd : d ∈ X.component.supp) :
    historyAssignedFootprint X.history d =
      historyAssignedFootprint
        (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
          X P hfoot hψP)
        (Sum.elim
          (fun a => Sum.inl (sosPositiveLocality_outerHistoryDefectMap
            (hφ := hφ) (hψ := hψ) X P hfoot hψP a))
          (fun g => Sum.inr (sosPositiveLocality_innerHistoryDefectMap
            (hφ := hφ) (hψ := hψ) X P hfoot hψP g)) d) := by
  cases d with
  | inl a =>
      change historyOuterFootprint X.history a =
        historyOuterFootprint
          (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
            X P hfoot hψP)
          (sosPositiveLocality_outerHistoryDefectMap
            (hφ := hφ) (hψ := hψ) X P hfoot hψP a)
      exact sosPositiveLocality_outerFootprint_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hψP a
  | inr g =>
      change historyCarriedFootprint X.history g =
        historyCarriedFootprint
          (sosPositiveLocality_historyTransport (hφ := hφ) (hψ := hψ)
            X P hfoot hψP)
          (sosPositiveLocality_innerHistoryDefectMap
            (hφ := hφ) (hψ := hψ) X P hfoot hψP g)
      exact sosPositiveLocality_innerCarriedFootprint_eq
        (hφ := hφ) (hψ := hψ) X P hfoot hψP g hd



end
end TiltedIsing.Impl.Sos

end
