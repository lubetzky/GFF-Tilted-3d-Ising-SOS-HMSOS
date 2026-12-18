-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartPatternWindow
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartObservationCode

/-! # The weighted anchored lift on the retained pattern carrier

The same planar history appears before and after the change of carrier.
The anchored copy gives the excess identity and the correspondence of
contact labels gives the relative contact-potential identity
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

/-- The anchored history identification supplies the pointwise weight
identity for any reindexing that retains the same underlying planar history. -/
theorem interfaceWindowWeight_eq_of_anchored_reindex
    {n a b : ℕ+} {φ : PeriodicTorusSurface n a b} {hφ : IsMonotoneSurface φ.1} {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n a b) (hM : M ∈ gammaCompatible n a b)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset (@InterfaceProposedGroupHistory n a b φ hφ) → Finset (InterfaceFaceOf n a b))
    (W : Finset (InterfaceFaceOf n a b)) (visible : Finset (InterfaceFaceOf n a b) → Prop)
    {ψ : PlanarFootprintReference} {retain : InterfaceFinitePlanarHistory ψ → Prop}
    (keepPlane : U.family.Label none → Prop)
    (e : InterfacePerturbedWindowHistories enlarge W ≃ {H // retain H})
    (observe : {H // retain H} → Finset (Finset (Finset (@InterfaceProposedGroupHistory n a b φ hφ))))
    (hid : InterfacePerturbedPlanarAnchoredHistoryIdentification U hn M hM keep enlarge W visible
      retain keepPlane e observe)
    {X : Type*} (E : InterfacePerturbedWindowHistories enlarge W ≃ X)
    (history : X → InterfaceFinitePlanarHistory ψ)
    (hE : ∀ S, history (E S) = (e S).1) (S : InterfacePerturbedWindowHistories enlarge W) :
    interfacePerturbedPlanarHistoryWeight U β keepPlane (history (E S)) =
      interfacePerturbedWindowWeight U β hn M hM keep enlarge W S := by
  rw [hE]
  obtain ⟨href, hc⟩ := hid
  obtain ⟨_, ⟨P, T, hP, hPT, hT, hnb, hs, hcopy⟩, eL, hm, hcoeff, hI, hr⟩ := hc S
  let K := (interfaceBudgetCompatibleCollectionHistoryEquiv W S.1).1
  have hE := interfacePerturbed_planarHistory_excess_eq_of_copy (e S).1 K href P T hP hPT hT hnb hs hcopy
  exact interfacePerturbed_planarHistory_weight_eq_of_anchoredLift U β hβ hn M hM keep keepPlane
    (e S).1 K hE eL hm hcoeff hI hr

end
end TiltedIsing.Impl.Interface
