-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarHistoryLiftInjective
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarAgreement
public import TiltedIsing.Impl.Sos.PlanarHistoryCopyGeometry

/-! # The anchored history identification from the planar lift

`lem:interface-perturbed-anchored-lifting` and its use in Corollary 6.14 [`cor:history-joint-diagonal`]
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the geometric input
`InterfacePerturbedPlanarAnchoredHistoryIdentification` of
`interfacePerturbed_restrictedKernel_eq_planar_of_anchoredHistoryIdentification` has three parts: a
bijection `e` of the window histories with a class of planar histories (with the observation
transported), the copy chart, and the anchored label equivalence.

This module proves the first two parts from the planar lift (`interfacePlanarHistoryLift`): given a
chart `ch` on which every window history is localized (`hloc`), the planar histories
`interfacePlanarHistoryLift K_X ch` are pairwise distinct (`interfacePlanarHistoryLift_injective`), so
`retain := range` and `e := Equiv.ofInjective` give the bijection, the observation is transported
along it, and the copy-chart clause is `interfacePlanarHistoryLift_copy`. The label clause is a named
hypothesis here (`InterfacePerturbedLabelClause`), as is the localization of the window histories.

PROVEN UNDER FURTHER ASSUMPTIONS: `hloc` (the changed cubes of every window history lie over the
sheet of `ch`: the anchoring statement of the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], not proved) and `hlabels` (the anchored label
equivalence of part 4, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`], not proved).

Caveat: `retain := range` is the class of planar histories reached by
the lift; it is the source's planar window class only if the lift is also surjective onto the planar
histories of that class, which this module does not prove.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- The anchored label clause of `InterfacePerturbedPlanarAnchoredHistoryIdentification` for one
periodic history `K` and one planar history `H` over the reference `ψ` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: the
correspondence of the contact marks preserves masses, coefficients and every contact predicate on the
changed and the reference faces). -/
def InterfacePerturbedLabelClause {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (keepPlane : U.family.Label none → Prop) {ψ : PlanarFootprintReference}
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (H : InterfaceFinitePlanarHistory ψ) : Prop :=
  let w := interfacePhysicalContactWorld U hn M
  let I := interfacePhysicalContactFaces U hn M hM K.periodicInterface
  let ref := interfacePhysicalContactFaces U hn M hM φ
  let Ip := interfacePerturbedPlanarContactFaces U.family H.interface.1
  let refp := interfacePerturbedPlanarContactFaces U.family ψ.spin
  ∃ eL : interfacePerturbedAnchoredLabels U.family w keep I ref ≃
      interfacePerturbedAnchoredLabels U.family none keepPlane Ip refp,
    (∀ x, U.family.mass w x.1 = U.family.mass none (eL x).1) ∧
    (∀ x, U.family.coefficient w x.1 = U.family.coefficient none (eL x).1) ∧
    (∀ x, contactSetIndicator U.family w x.1 I = contactSetIndicator U.family none (eL x).1 Ip) ∧
    (∀ x, contactSetIndicator U.family w x.1 ref = contactSetIndicator U.family none (eL x).1 refp)

/-- **The anchored history identification from the planar lift.** PROVEN UNDER FURTHER ASSUMPTIONS:
`hloc` (every window history is localized on the chart `ch`) and `hlabels` (the label clause for the
planar lift of every window history). The class `retain` is the range of the lift. -/
theorem interfacePerturbedPlanarAnchoredHistoryIdentification_of_lift {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (keepPlane : U.family.Label none → Prop) (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (hloc : ∀ X : InterfacePerturbedWindowHistories enlarge W,
      InterfaceHistoryLocalized (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch)
    (hlabels : ∀ X : InterfacePerturbedWindowHistories enlarge W,
      InterfacePerturbedLabelClause U hn M hM keep keepPlane
        (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
        (interfacePlanarHistoryLift (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch
          (hloc X))) :
    ∃ (retain : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) → Prop)
      (e : InterfacePerturbedWindowHistories enlarge W ≃ {H // retain H})
      (observe : {H // retain H} → Finset (Finset (Finset
        (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))),
      InterfacePerturbedPlanarAnchoredHistoryIdentification U hn M hM keep enlarge W visible
        retain keepPlane e observe := by
  let lift : InterfacePerturbedWindowHistories enlarge W →
      InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) :=
    fun X => interfacePlanarHistoryLift (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch
      (hloc X)
  have hinj : Function.Injective lift := by
    intro X Y h
    have hK := interfacePlanarHistoryLift_injective (hloc X) (hloc Y) h
    have h1 : X.1 = Y.1 :=
      (interfaceBudgetCompatibleCollectionHistoryEquiv W).injective (Subtype.ext hK)
    exact Subtype.ext h1
  let e : InterfacePerturbedWindowHistories enlarge W ≃ {H // H ∈ Set.range lift} :=
    Equiv.ofInjective lift hinj
  refine ⟨fun H => H ∈ Set.range lift, e,
    fun H => interfacePerturbedWindowObservation enlarge visible (e.symm H), ?_⟩
  refine ⟨rfl, fun X => ?_⟩
  have hX : (e X).1 = lift X := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
  · -- the copy chart
    refine ⟨(ch.W : Set Cube), ch.T, ch.W.finite_toSet, ch.sheet_subset, ch.inj, ch.neighbors, ?_⟩
    have hs : ∀ c, c ∉ (ch.W : Set Cube) →
        (lift X).interface.1 c = (planarHistory_reference φ hφ).spin c := fun c hc =>
      interfaceLiftSpin_of_notMem hc
    refine ⟨fun c hc => by rw [hX]; exact hs c hc, ?_⟩
    exact interfacePlanarHistoryLift_copy _ ch (hloc X) hs
  · have := hlabels X
    rw [hX]
    exact this

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `interfacePerturbedPlanarAnchoredHistoryIdentification_of_lift`

Source: `lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("By `lem:interface-perturbed-anchored-lifting`, the kernel depends only on the tiling in `B(o,r+C)` and agrees with the plane kernel when that ball embeds"). Lean: `InterfacePerturbedLabelClause` is the
label clause of `InterfacePerturbedPlanarAnchoredHistoryIdentification` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], contact labels
correspond on the changed and reference faces) verbatim, for one `(K, H)`. The theorem: given the
perturbation `U`, large `β` is not used; `n ≥ 3`, a tiling `M ∈ gammaCompatible`, retained labels `keep`
(periodic) and `keepPlane`, an enlargement `enlarge`, a window `W` of faces, a visibility test, a chart
`ch : InterfaceHistoryChart` (sheet `ch.W`, injective neighbourhood `ch.T`, transverse charts), the
localization hypothesis `hloc` (every window history `K_X` has its intermediate and final surfaces and its
interface equal to `φ` off the projected sheet) and the label hypothesis `hlabels`: there exist the class
`retain` of planar histories over `planarHistory_reference φ hφ`, the bijection `e`, the transported
observation `observe`, and the identification. Quantifier order: the chart and the hypotheses are fixed
before `retain, e, observe`; `retain` is the range of the lift. The class `retain` is
the range of `interfacePlanarHistoryLift`; the source's planar window class equals it only if the lift
is surjective onto that class (the inverse direction `copy`, with its no-bubble transfer, is not proved).
-/
