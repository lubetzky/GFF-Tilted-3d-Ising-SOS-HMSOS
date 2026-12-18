-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceTranslateFootprint
public import TiltedIsing.Impl.Interface.InterfaceComponentsDeletion

/-! # Covariance of the base components and of proposed groups under cube translations

§3.3.3 [`sec:interface-components`] (base components: lower overlap components and third-stage
defects, the overlap graph of assigned footprints) and the proof of Lemma 3.24 [`lem:interface-components`] (proposed groups).  The translate
`interfaceTranslateHistory u hφ X` of a complete history has the translated base objects: the bijection
`interfaceBaseObjectTr` is an isomorphism `interfaceBaseOverlapIso` of the base overlap graphs
carrying assigned footprints to their translates, and a proposed group (an atom) translates to a
proposed group (`interfaceAtomTr`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical

noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ φ' : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ0 : IsMonotoneSurface φ.1} {hφ0' : IsMonotoneSurface φ'.1}
  (u : Cube) (hφ : φ'.1 = physicalInterfaceCubeTranslate u φ.1)
  (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ0)

/-- The translate of a vertical defect, as a vertical defect of the translated history. -/
def interfaceVerticalTr :
    ↥X.verticalDefects → ↥(interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects :=
  fun d => ⟨interfaceTranslateAxisDefect u rfl d.1, Finset.mem_image_of_mem _ d.2⟩

theorem interfaceVerticalTr_bijective :
    Function.Bijective (interfaceVerticalTr (hφ0' := hφ0') u hφ X) := by
  refine ⟨fun a b hab => Subtype.ext (interfaceTranslateAxisDefect_injective u rfl
    (congrArg Subtype.val hab)), ?_⟩
  rintro ⟨d', hd'⟩
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
  exact ⟨⟨d, hd⟩, rfl⟩

/-- The bijection of base objects of a complete history and of its translate. -/
def interfaceBaseObjectTr :
    InterfaceBaseObject X.lower X.verticalDefects ≃
      InterfaceBaseObject (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
        (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects :=
  Equiv.sumCongr ((historyOverlapIso (hφ0' := hφ0') u hφ X.lower).connectedComponentEquiv)
    (Equiv.ofBijective (interfaceVerticalTr (hφ0' := hφ0') u hφ X)
      (interfaceVerticalTr_bijective u hφ X))

theorem interfaceBaseAssignedFootprint_translate
    (d : InterfaceBaseObject X.lower X.verticalDefects) (q : OrientedReferenceFace) :
    q ∈ interfaceBaseAssignedFootprint (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
        (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
        (interfaceBaseObjectTr u hφ X d) ↔
      orientedFaceShift (-u) q ∈ interfaceBaseAssignedFootprint X.lower X.verticalDefects d := by
  cases d with
  | inl C => exact historyFootprint_translate u hφ X.lower C q
  | inr d =>
    exact axisReferenceFootprint_translate' 2 u φ.1 φ'.1 hφ _ _
      (nbhd2_axisSupportLift_translate 2 u d.1.support) q

/-- The base overlap graph of a complete history is isomorphic to that of its translate. -/
def interfaceBaseOverlapIso : interfaceBaseOverlapGraph X.lower X.verticalDefects ≃g
    interfaceBaseOverlapGraph (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
      (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects :=
  ⟨interfaceBaseObjectTr u hφ X, fun {a b} => by
    refine and_congr (interfaceBaseObjectTr (hφ0' := hφ0') u hφ X).injective.ne_iff ?_
    exact nonempty_inter_iff_of_shift (orientedFaceShift (-u))
      (interfaceBaseAssignedFootprint_translate u hφ X a)
      (interfaceBaseAssignedFootprint_translate u hφ X b)⟩

/-- The union footprint of a base component of the translate is the translated footprint. -/
theorem interfaceBaseFootprintComponents_translate
    (C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent)
    (q : OrientedReferenceFace) :
    q ∈ (interfaceBaseFootprintComponents
        (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).lower
        (interfaceTranslateHistory (hφ0' := hφ0') u hφ X).verticalDefects
        ((interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X).connectedComponentEquiv C)).1 ↔
      orientedFaceShift (-u) q ∈
        (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 := by
  unfold interfaceBaseFootprintComponents
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨d', hd', hq⟩
    obtain ⟨d, rfl⟩ := (interfaceBaseObjectTr (hφ0' := hφ0') u hφ X).surjective d'
    exact ⟨d, (mem_supp_iso_iff (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X) C d).1 hd',
      (interfaceBaseAssignedFootprint_translate u hφ X d q).1 hq⟩
  · rintro ⟨d, hd, hq⟩
    exact ⟨interfaceBaseObjectTr u hφ X d,
      (mem_supp_iso_iff (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ X) C d).2 hd,
      (interfaceBaseAssignedFootprint_translate u hφ X d q).2 hq⟩

/-- The translate of a proposed group (an isolated base component): the translated history with the
translated component. -/
def interfaceAtomTr (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0) :
    @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ' hφ0' where
  history := interfaceTranslateHistory u hφ G.history
  component :=
    (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ G.history).connectedComponentEquiv G.component
  everyMemberBelongs := fun d' => by
    obtain ⟨d, rfl⟩ := (interfaceBaseObjectTr (hφ0' := hφ0') u hφ G.history).surjective d'
    exact (mem_supp_iso_iff (interfaceBaseOverlapIso (hφ0' := hφ0') u hφ G.history) _ d).2
      (G.everyMemberBelongs d)

@[simp] theorem interfaceAtomTr_history (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0) :
    (interfaceAtomTr (hφ0' := hφ0') u hφ G).history = interfaceTranslateHistory u hφ G.history :=
  rfl

theorem interfaceProposedGroupFootprint_translate
    (G : @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ0) (q : OrientedReferenceFace) :
    q ∈ interfaceProposedGroupFootprint (interfaceAtomTr (hφ0' := hφ0') u hφ G) ↔
      orientedFaceShift (-u) q ∈ interfaceProposedGroupFootprint G :=
  interfaceBaseFootprintComponents_translate u hφ G.history G.component q

/-! ## Statement

Source: §3.3.3 [`sec:interface-components`] (base components, `interfaceBaseOverlapGraph`),
the proof of Lemma 3.24 [`lem:interface-components`] (proposed groups).
Lean: `interfaceBaseOverlapIso u hφ X` (graph isomorphism of the base overlap graphs of `X` and of
`interfaceTranslateHistory u hφ X`), `interfaceBaseFootprintComponents_translate` (the union footprint of a
base component is translated by `u`; the excess component `.2` is NOT treated), `interfaceAtomTr`
(proposed group of the translate) and `interfaceProposedGroupFootprint_translate`.  Premises: `hφ` only;
`u` arbitrary; no constants. -/

end

end TiltedIsing.Impl.Interface

end
