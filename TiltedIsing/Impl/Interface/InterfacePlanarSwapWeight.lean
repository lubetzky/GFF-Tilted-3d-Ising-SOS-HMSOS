-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarSwapEquiv
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarKernel

/-! # Planar reference swap and the contact weight

The common-pattern swap preserves the area contribution. The remaining contact
contribution must be compared on the retained labels (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- The common-pattern swap preserves the planar weight when its retained
contact difference is preserved. This isolates the contact comparison from the
already proved three-stage area comparison. -/
theorem interfacePlanarSwap_weight_eq_of_contactDifference
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (keep : U.family.Label none → Prop)
    (φ ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ P)
    (hcontact : restrictedPlaneContactDifferenceEnergy U.family β keep
      (interfacePerturbedPlanarContactFaces U.family
        (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1.interface.1)
      (interfacePerturbedPlanarContactFaces U.family ψ.spin) =
      restrictedPlaneContactDifferenceEnergy U.family β keep
        (interfacePerturbedPlanarContactFaces U.family H.1.interface.1)
        (interfacePerturbedPlanarContactFaces U.family φ.spin)) :
    interfacePerturbedPlanarHistoryWeight U β keep
      (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1 =
      interfacePerturbedPlanarHistoryWeight U β keep H.1 := by
  unfold interfacePerturbedPlanarHistoryWeight
  rw [interfacePlanarSwap_equiv_excess, hcontact]

/-- It is enough to compare the change of each retained contact indicator;
the reference indicators themselves need not agree for labels that are
unaffected by the history. -/
theorem interfacePlanarSwap_weight_eq_of_contactIndicators
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (keep : U.family.Label none → Prop)
    (φ ψ : PlanarFootprintReference) (P : Set OrientedReferenceFace)
    (hφP : P ⊆ orientedReferenceFaces φ.spin)
    (hψP : P ⊆ orientedReferenceFaces ψ.spin)
    (H : InterfacePlanarPatternHistory φ P)
    (hcontact : ∀ x, keep x →
      contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family
        (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1.interface.1) -
      contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family ψ.spin) =
      contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family H.1.interface.1) -
      contactSetIndicator U.family none x (interfacePerturbedPlanarContactFaces U.family φ.spin)) :
    interfacePerturbedPlanarHistoryWeight U β keep
      (interfacePlanarSwap_equiv φ ψ P hφP hψP H).1 =
      interfacePerturbedPlanarHistoryWeight U β keep H.1 := by
  apply interfacePlanarSwap_weight_eq_of_contactDifference
  unfold restrictedPlaneContactDifferenceEnergy
  apply tsum_congr
  intro x
  unfold restrictedPlaneContactDifferenceTerm
  split_ifs with hx
  · rw [hcontact x hx]
  · rfl

end
end TiltedIsing.Impl.Interface
