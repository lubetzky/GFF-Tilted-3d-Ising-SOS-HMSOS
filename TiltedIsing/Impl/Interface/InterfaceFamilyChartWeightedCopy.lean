-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartWeightedWindow

/-! # The weighted window chart with its copy identity

Expose the round-trip identity for the same equivalence that transports the
weights. This connects the canonical atom comparison with the normalized
physical window law (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The anchored lift on the box chart preserves the weights and its
periodic copy recovers the very same physical window history. -/
theorem interfaceWindowWeightedCopyEquiv_of_box {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β) (hn3 : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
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
    let ch := interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn
    ∃ (e : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W ≃
          {H // H ∈ InterfacePlanarWindowClass ch enlarge W}),
      let keepPlane : U.family.Label none → Prop := fun x' => x' ∈ Set.range (fun x : {x // keep x} =>
        (U.planarLabelLift n Θ₁ Θ₂ hn3 M P hconn hMP root height htrivial
          ⟨x.1, hkeep x.1 x.2⟩).1)
      (∀ X, ∃ hH : (e X).1.ConfinedTo ch.W,
        (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1 =
          interfaceCopyHistory ch (e X).1 hH.1 hH.2) ∧
      ∀ X, interfacePerturbedPlanarHistoryWeight U β keepPlane (e X).1 =
        interfacePerturbedWindowWeight U β hn3 M hM keep enlarge W X := by
  intro ch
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
  let observe := fun H : {H // H ∈ InterfacePlanarWindowClass ch enlarge W} =>
    interfacePerturbedWindowObservation enlarge visible (e.symm H)
  refine ⟨e, (fun X => ⟨interfacePlanarHistoryLift_confined ch _ (hloc X),
    (interfaceCopyHistory_lift ch _ (hloc X)).symm⟩), ?_⟩
  have hid : InterfacePerturbedPlanarAnchoredHistoryIdentification U hn3 M hM keep enlarge W visible
      (· ∈ InterfacePlanarWindowClass ch enlarge W) keepPlane e observe := ⟨rfl, fun X => by
    have hX : (e X).1 = lift X := rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [observe, Equiv.symm_apply_apply]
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
  ⟩
  exact interfaceWindowWeight_eq_of_anchored_reindex U β hβ hn3 M hM keep enlarge W visible
    keepPlane e observe hid e Subtype.val (fun _ => rfl)

end
end TiltedIsing.Impl.Interface
