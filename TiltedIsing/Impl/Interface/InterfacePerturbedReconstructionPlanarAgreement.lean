-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarKernel
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryLift
public import TiltedIsing.Impl.Sos.SmallLocalityCopy

/-! # Exact agreement of the restricted kernel with the planar kernel -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The geometric input to exact planar agreement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
The restricted planar and periodic histories correspond, carry the same
observation, and copy the actual states through a chart containing the
changed cubes and their neighbors. Contact labels correspond on the
changed and reference faces, including the anchoring of their cylinders.
The lower two stages of the history correspondence are the planar
component deletion and rebase. -/
def InterfacePerturbedPlanarAnchoredHistoryIdentification
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face) (W : Finset Face) (visible : Finset Face → Prop)
    {ψ : PlanarFootprintReference} (retain : InterfaceFinitePlanarHistory ψ → Prop)
    (keepPlane : U.family.Label none → Prop)
    (e : InterfacePerturbedWindowHistories enlarge W ≃ {H // retain H})
    (observe : {H // retain H} → Finset (Finset (Finset Atom))) : Prop :=
  ∃ href : ψ.spin = φ.1, ∀ X,
    let H := (e X).1
    let K := (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
    let w := interfacePhysicalContactWorld U hn M
    let I := interfacePhysicalContactFaces U hn M hM K.periodicInterface
    let ref := interfacePhysicalContactFaces U hn M hM φ
    let Ip := interfacePerturbedPlanarContactFaces U.family H.interface.1
    let refp := interfacePerturbedPlanarContactFaces U.family ψ.spin
    observe (e X) = interfacePerturbedWindowObservation enlarge visible X ∧
    (∃ (S T : Set Cube), S.Finite ∧ S ⊆ T ∧ InjOn qCube T ∧
      (∀ j : Fin 3, ∀ c ∈ S,
        c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T) ∧
      ∃ hs : ∀ c ∉ S, H.interface.1 c = ψ.spin c,
        let lifted : LocalCopy.LiftedState qCube (sosSmallLocality_surfaceSpin φ) S :=
          ⟨H.interface.1, fun c hc => (hs c hc).trans (congrFun href c)⟩
        K.interface = (fun c => (LocalCopy.copy _ _ S lifted).1 (qCube c))) ∧
    (∃ eL : interfacePerturbedAnchoredLabels U.family w keep I ref ≃
        interfacePerturbedAnchoredLabels U.family none keepPlane Ip refp,
      (∀ x, U.family.mass w x.1 = U.family.mass none (eL x).1) ∧
      (∀ x, U.family.coefficient w x.1 = U.family.coefficient none (eL x).1) ∧
      (∀ x, contactSetIndicator U.family w x.1 I =
        contactSetIndicator U.family none (eL x).1 Ip) ∧
      (∀ x, contactSetIndicator U.family w x.1 ref =
        contactSetIndicator U.family none (eL x).1 refp))

/-- The physical restricted kernel agrees exactly with the planar kernel
under the anchored history identification in §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. The
copy chart gives equality of energies, while the anchored labels give
equality of the relative contact potential. -/
theorem interfacePerturbed_restrictedKernel_eq_planar_of_anchoredHistoryIdentification
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face) (W : Finset Face) (visible : Finset Face → Prop)
    {ψ : PlanarFootprintReference} (retain : InterfaceFinitePlanarHistory ψ → Prop)
    (keepPlane : U.family.Label none → Prop)
    (e : InterfacePerturbedWindowHistories enlarge W ≃ {H // retain H})
    (observe : {H // retain H} → Finset (Finset (Finset Atom)))
    (hfinite : interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep W ≠ ⊤)
    (h : InterfacePerturbedPlanarAnchoredHistoryIdentification U hn M hM keep enlarge W visible
      retain keepPlane e observe) :
    let wp := fun H : {H // retain H} => interfacePerturbedPlanarHistoryWeight U β keepPlane H.1
    ∃ (hp₀ : (∑' H, wp H) ≠ 0) (hp : (∑' H, wp H) ≠ ⊤),
      interfacePerturbedRestrictedKernelOfFiniteSum U β hn M hM keep enlarge W visible hfinite =
        (PMF.normalize wp hp₀ hp).map observe := by
  obtain ⟨href, hc⟩ := h
  refine interfacePerturbed_restrictedKernel_eq_planar_of_historyLift U β hn M hM keep
    enlarge W visible retain keepPlane e observe hfinite ?_ (fun X => (hc X).1)
  intro X
  let H := (e X).1
  let K := (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
  obtain ⟨_, ⟨S, T, hS, hST, hT, hnb, hs, hcopy⟩, eL, hm, hcoeff, hI, hr⟩ := hc X
  have hE := interfacePerturbed_planarHistory_excess_eq_of_copy H K href S T hS hST hT hnb hs hcopy
  exact interfacePerturbed_planarHistory_weight_eq_of_anchoredLift U β hβ hn M hM keep keepPlane
    H K hE eL hm hcoeff hI hr

end
end TiltedIsing.Impl.Interface
