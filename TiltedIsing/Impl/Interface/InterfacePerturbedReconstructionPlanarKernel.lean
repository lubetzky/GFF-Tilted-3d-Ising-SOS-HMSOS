-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarHistory
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernel
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionAnchoredWeights
import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionLiftRegrouping
import TiltedIsing.Impl.Sos.SmallLocalityPlanarEnergy

/-! # The relative restricted weight on the physical planar history -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical ENNReal
noncomputable section

/-- The planar contact plaquettes are the actual unoriented domain walls,
using the perturbation's planar plaquette naming equivalence. -/
def interfacePerturbedPlanarContactFaces {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (σ : Cube → Bool) : Set (F.Plaquette none) :=
  {p | let b := F.planarPlaquetteEquiv p
       σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2)}

/-- The physical relative weight of the complete planar three-stage history.
The contact potential is evaluated by baseline subtraction term by term,
as in §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
def interfacePerturbedPlanarHistoryWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (keep : U.family.Label none → Prop) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * (H.excess : ℝ) +
    restrictedPlaneContactDifferenceEnergy U.family β keep
      (interfacePerturbedPlanarContactFaces U.family H.interface.1)
      (interfacePerturbedPlanarContactFaces U.family ψ.spin)))

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

local notation "qCube" => (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)

/-- The complete three-stage excess is preserved by copying the actual
interface through a finite, neighbor-buffered chart. This comparison
includes every changed bond and uses the same monotone reference. -/
theorem interfacePerturbed_planarHistory_excess_eq_of_copy
    {ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory ψ)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (href : ψ.spin = φ.1)
    (S T : Set Cube) (hS : S.Finite) (hST : S ⊆ T) (hT : InjOn qCube T)
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hs : ∀ c ∉ S, H.interface.1 c = ψ.spin c) :
    let lifted : LocalCopy.LiftedState qCube (sosSmallLocality_surfaceSpin φ) S :=
      ⟨H.interface.1, fun c hc => (hs c hc).trans (congrFun href c)⟩
    K.interface = (fun c => (LocalCopy.copy _ _ S lifted).1 (qCube c)) →
    (H.excess : ℝ) = K.excess := by
  intro lifted hk
  have h := sosSmallLocality_planarPair_energy φ S T hS hST hT hnb lifted
    (sosSmallLocality_baseState φ S)
  rw [sosSmallLocality_copy_baseState φ S] at h
  unfold InterfaceFinitePlanarHistory.excess CompleteInterfaceHistory.excess
  calc
    _ = ((∑' b : Bond, sosLocalityBondWeight H.interface.1 φ.1 b : ℤ) : ℝ) :=
      congrArg (fun τ => ((∑' b : Bond, sosLocalityBondWeight H.interface.1 τ b : ℤ) : ℝ)) href
    _ = _ := by rw [hk]; exact h

/-- A copied physical planar history and its periodic realization have
the same Boltzmann weight once the retained changed-face labels have
been aligned. This uses the actual contact terms on both surfaces,
including the common reference term of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]. -/
theorem interfacePerturbed_planarHistory_weight_eq_of_anchoredLift
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ) (hβ : U.threshold ≤ β)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (keepPlane : U.family.Label none → Prop)
    {ψ : PlanarFootprintReference} (H : InterfaceFinitePlanarHistory ψ)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (hexcess : (H.excess : ℝ) = K.excess) :
    let w := interfacePhysicalContactWorld U hn M
    let I := interfacePhysicalContactFaces U hn M hM K.periodicInterface
    let ref := interfacePhysicalContactFaces U hn M hM φ
    let Ip := interfacePerturbedPlanarContactFaces U.family H.interface.1
    let refp := interfacePerturbedPlanarContactFaces U.family ψ.spin
    ∀ e : interfacePerturbedAnchoredLabels U.family w keep I ref ≃
        interfacePerturbedAnchoredLabels U.family none keepPlane Ip refp,
    (∀ x, U.family.mass w x.1 = U.family.mass none (e x).1) →
    (∀ x, U.family.coefficient w x.1 = U.family.coefficient none (e x).1) →
    (∀ x, contactSetIndicator U.family w x.1 I = contactSetIndicator U.family none (e x).1 Ip) →
    (∀ x, contactSetIndicator U.family w x.1 ref =
      contactSetIndicator U.family none (e x).1 refp) →
    interfacePerturbedPlanarHistoryWeight U β keepPlane H =
      ENNReal.ofReal (interfacePerturbedRelativeHistoryWeight U β w keep I ref K.excess) := by
  intro w I ref Ip refp e hm hc hI hr
  have hp := interfacePerturbedAnchoredPotential_eq_of_labelEquiv U.family β w none keep
    keepPlane I ref Ip refp e hm hc hI hr
  rw [interfacePerturbedAnchoredPotential_eq_sub U β hβ, interfacePerturbedAnchoredPotential_eq_planeDifference] at hp
  change ENNReal.ofReal (Real.exp (-β * (H.excess : ℝ) +
    restrictedPlaneContactDifferenceEnergy U.family β keepPlane Ip refp)) = _
  rw [hexcess, ← hp]
  rfl

/-- Transport the exact normalized law of the periodic restricted
kernel to the physical three-stage planar history carrier. Once the
geometric lift gives equality of weights and of the complete observed
groups, normalizability and all atom probabilities transport together. -/
theorem interfacePerturbed_restrictedKernel_eq_planar_of_historyLift
    {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
      Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (W : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (visible : Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) → Prop)
    {ψ : PlanarFootprintReference}
    (retain : InterfaceFinitePlanarHistory ψ → Prop)
    (keepPlane : U.family.Label none → Prop)
    (e : InterfacePerturbedWindowHistories enlarge W ≃ {H // retain H})
    (observe : {H // retain H} → Finset (Finset (Finset
      (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))) :
    let wt := interfacePerturbedWindowWeight U β hn M hM keep enlarge W
    let wp := fun H : {H // retain H} => interfacePerturbedPlanarHistoryWeight U β keepPlane H.1
    ∀ (hfinite : interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep W ≠ ⊤),
    (∀ X, wp (e X) = wt X) →
    (∀ X, observe (e X) = interfacePerturbedWindowObservation enlarge visible X) →
    ∃ (hp₀ : (∑' H, wp H) ≠ 0) (hp : (∑' H, wp H) ≠ ⊤),
      interfacePerturbedRestrictedKernelOfFiniteSum U β hn M hM keep enlarge W visible hfinite =
        (PMF.normalize wp hp₀ hp).map observe := by
  intro wt wp hfinite hw ho
  have ht : (∑' X, wt X) ≠ ⊤ := ne_top_of_le_ne_top hfinite
    (interfacePerturbedWindowWeight_sum_le U β hn M hM keep enlarge W)
  have hz : (∑' X, wt X) = ∑' H, wp H := by
    rw [← e.tsum_eq wp]
    exact tsum_congr (fun X => (hw X).symm)
  have ht₀ := interfacePerturbedWindowWeight_normalizer_ne_zero U β hn M hM keep enlarge W
  have hp₀ : (∑' H, wp H) ≠ 0 := hz ▸ ht₀
  have hp : (∑' H, wp H) ≠ ⊤ := hz ▸ ht
  exact ⟨hp₀, hp, interfacePerturbedObservedLaw_eq_of_weightPreservingEquiv
    e wt wp (interfacePerturbedWindowObservation enlarge visible) observe
    ht₀ hp₀ ht hp hw ho⟩

end
end TiltedIsing.Impl.Interface
