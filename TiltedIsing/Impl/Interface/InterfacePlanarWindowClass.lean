-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceHistoryCopy
public import TiltedIsing.Impl.Interface.InterfaceCarrierFaces

/-! # The planar window class and the anchored history identification onto it

`lem:interface-perturbed-anchored-lifting` (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: "If a component of the full inverse image of `S(P)` projects bijectively onto `S(P)`, the same correspondence holds with its bulk components"), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("Restrict geometric history groups to patterns contained in `W`. … By `lem:interface-perturbed-anchored-lifting`, the kernel depends only on the tiling in `B(o,r+C)` and agrees with the plane kernel when that ball embeds") and `InterfacePerturbedPlanarAnchoredHistoryIdentification`.

The planar window class `InterfacePlanarWindowClass ch enlarge W` is the set of planar three-stage histories over
the planar reference that are confined to the sheet of the chart `ch` and whose periodic copy
(`interfaceCopyHistory`) is a history of the window `W` (a history whose regrouped groups have patterns in `W`).
Because the copy is the inverse of the lift (`interfaceHistoryLiftEquiv`), this class is exactly the range of the
planar lift on the window histories (`interfaceWindowLift_range_eq_class`), and the anchored history
identification holds with `retain` equal to it (`..._of_box_class`).

NOT here: the intrinsic planar description of the class (group patterns of the planar overlap graph and of its
expanded footprints inside the planar copy of `W`): the planar expanded footprints and the planar atoms are not
defined in the project; the source's assertion (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]) that the enlargement cores and tile closures live on
the common diagonal pattern, so the two descriptions agree, is the content of that identification and is not
formalized.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- **The planar window class** (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): the planar three-stage histories over the planar
reference, confined to the sheet of the chart, whose periodic copy is a window history. -/
def InterfacePlanarWindowClass (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) :
    Set (InterfaceFinitePlanarHistory (planarHistory_reference φ hφ)) :=
  {H | ∃ hH : H.ConfinedTo ch.W,
    ∃ X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W,
      (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 = interfaceCopyHistory ch H hH.1 hH.2}

/-- **The range of the lift of the window histories is the planar window class.** -/
theorem interfaceWindowLift_range_eq_class (ch : InterfaceHistoryChart n Θ₁ Θ₂)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hloc : ∀ X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W,
      InterfaceHistoryLocalized (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch) :
    Set.range (fun X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W =>
      interfacePlanarHistoryLift (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch
        (hloc X)) = InterfacePlanarWindowClass ch enlarge W := by
  ext H
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨interfacePlanarHistoryLift_confined ch _ (hloc X), X,
      (interfaceCopyHistory_lift ch _ (hloc X)).symm⟩
  · rintro ⟨hH, X, hX⟩
    refine ⟨X, ?_⟩
    refine (interfacePlanarHistoryLift_congr ch hX (hloc X)
      (interfaceCopyHistory_localized ch H hH.1 hH.2)).trans ?_
    exact interfacePlanarHistoryLift_interfaceCopyHistory ch H hH.1 hH.2

/-- **The anchored history identification onto the planar window class, for window histories on the box chart**
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  PROVEN UNDER FURTHER ASSUMPTIONS: exactly those of
`interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_keep` (`hcover`, `hWbox`, the source smallness
`4 ω + 16 < c n`, `2 (Kb + 2) < n`, and the consumer's `P`, `root`, `hMP`, `htrivial`, `hkeep`, `hdiam`); the
conclusion is stronger in that `retain` is the planar window class of the box chart `interfaceWindowBoxChart`
(`InterfacePlanarWindowClass`), not an unspecified class. -/
theorem interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_class {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn3 : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn3 M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn3 M) → Prop)
    (hkeep : ∀ x, keep x → interfaceKeepOver U hn3 M P root x)
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂) (Lb Ub : Fin 3 → ℤ) (ω : ℤ) (hω0 : 0 ≤ ω)
    (hω : ∀ j, Ub j - Lb j ≤ ω) (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B)
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hWbox : ∀ q ∈ W, ∃ r ∈ orientedReferenceFaces φ.1, r.1.1 ∈ planarHistory_cubeBox Lb Ub ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r = q)
    (Kb : ℤ) (hKb : 2 * (Kb + 2) < ((n : ℕ) : ℤ))
    (hdiam : ∀ v ∈ P.liftComponent root, ∀ c₀ ∈
      (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn).W,
      |v.1.1 - (diagProj c₀).1| ≤ Kb ∧ |v.1.2 - (diagProj c₀).2| ≤ Kb) :
    ∃ (keepPlane : U.family.Label none → Prop)
      (e : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W ≃
        {H // H ∈ InterfacePlanarWindowClass
          (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn) enlarge W})
      (observe : {H // H ∈ InterfacePlanarWindowClass
          (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn) enlarge W} →
        Finset (Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))),
      InterfacePerturbedPlanarAnchoredHistoryIdentification U hn3 M hM keep enlarge W visible
        (fun H => H ∈ InterfacePlanarWindowClass
          (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn) enlarge W)
        keepPlane e observe := by
  let ch := interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn
  have hloc : ∀ X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W,
      InterfaceHistoryLocalized (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch :=
    fun X => interfaceWindowHistory_localized_box c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn enlarge hcover
      W hWbox X
  let lift : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W →
      InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) :=
    fun X => interfacePlanarHistoryLift (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch
      (hloc X)
  have hinj : Function.Injective lift := by
    intro X Y h
    have hK := interfacePlanarHistoryLift_injective (hloc X) (hloc Y) h
    exact Subtype.ext ((interfaceBudgetCompatibleCollectionHistoryEquiv W).injective (Subtype.ext hK))
  have hrange : Set.range lift = InterfacePlanarWindowClass ch enlarge W :=
    interfaceWindowLift_range_eq_class ch enlarge W hloc
  let e : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W ≃
      {H // H ∈ InterfacePlanarWindowClass ch enlarge W} :=
    (Equiv.ofInjective lift hinj).trans (Equiv.subtypeEquivRight (fun H => by rw [hrange]))
  let keepPlane : U.family.Label none → Prop := fun x' => x' ∈ Set.range (fun x : {x // keep x} =>
    (U.planarLabelLift n Θ₁ Θ₂ hn3 M P hconn hMP root height htrivial
      ⟨x.1, hkeep x.1 x.2⟩).1)
  refine ⟨keepPlane, e, fun H => interfacePerturbedWindowObservation enlarge visible (e.symm H),
    ⟨rfl, fun X => ?_⟩⟩
  have hX : (e X).1 = lift X := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
  · refine ⟨(ch.W : Set Cube), ch.T, ch.W.finite_toSet, ch.sheet_subset, ch.inj, ch.neighbors, ?_⟩
    have hs : ∀ c', c' ∉ (ch.W : Set Cube) →
        (lift X).interface.1 c' = (planarHistory_reference φ hφ).spin c' := fun c' hc' =>
      interfaceLiftSpin_of_notMem hc'
    refine ⟨fun c' hc' => by rw [hX]; exact hs c' hc', ?_⟩
    exact interfacePlanarHistoryLift_copy _ ch (hloc X) hs
  · rw [hX]
    have hs : ∀ c', c' ∉ (ch.W : Set Cube) →
        (lift X).interface.1 c' = (planarHistory_reference φ hφ).spin c' := fun c' hc' =>
      interfaceLiftSpin_of_notMem hc'
    have hcopy := interfacePlanarHistoryLift_copy
      (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 ch (hloc X) hs
    exact interfacePerturbedLabelClause_of_faceCorrespondence U hn3 M hM keep keepPlane _ _
      (interfaceLabelFaceCorrespondence_of_keep U hn3 M hM P hconn hMP root height htrivial keep
        hkeep _ _ rfl
        (interfaceCopyChart_agree _ _ _ _ rfl hcopy (P.liftComponent root : Set HexVertex) Kb hKb
          (fun v hv c₀ hc₀ => hdiam v hv c₀ (Finset.mem_coe.mp hc₀))))

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfacePlanarWindowClass`, `interfaceWindowLift_range_eq_class`,
`interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_class`

Source: the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] (bulk components for an embedded planar lift), §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (patterns contained in the ball),
§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] (`InterfacePerturbedPlanarAnchoredHistoryIdentification`).
`InterfacePlanarWindowClass ch enlarge W` (a `Set` of planar histories over `planarHistory_reference φ hφ`): `H` confined to
`ch.W` whose periodic copy is the history of a window history `X : InterfacePerturbedWindowHistories enlarge W`.
`interfaceWindowLift_range_eq_class` (PROVEN): given `hloc` (every window history localized on `ch`), the range of
`X ↦ interfacePlanarHistoryLift K_X ch` is this class.  `..._of_box_class` (PROVEN UNDER FURTHER ASSUMPTIONS, those of
`..._of_box_keep`: `hcover`, `hWbox`, `4 ω + 16 < c n`, `2 (Kb + 2) < n`, and the consumer's `P`, `root`, `hMP`, `htrivial`,
`hkeep`, `hdiam`): `∃ keepPlane e observe` with `retain := (· ∈ InterfacePlanarWindowClass (interfaceWindowBoxChart ..) enlarge W)`.
Quantifier order as in `..._of_box_keep`.  What is NOT proved: that this class equals the planar histories whose groups have
patterns inside the planar copy of `W` stated intrinsically on the plane (planar expanded footprints and planar atoms are
not defined in the project); the class is the transport of the torus window condition through the proven bijection
`interfaceHistoryLiftEquiv`.
-/
