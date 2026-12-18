-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedPlanarIdentificationOfLift
public import TiltedIsing.Impl.Interface.InterfaceWindowHistoryLocalization

/-! # The label clause from a face-level correspondence of the retained labels

`lem:interface-perturbed-anchored-lifting` part 4, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] ("Thus the transported history has the same contacts"), and `InterfacePerturbedPlanarAnchoredHistoryIdentification` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).

`InterfacePerturbedLabelClause` asks for an equivalence of the anchored labels (retained labels touching the
symmetric difference of the contact faces with the reference) preserving mass, coefficient and the contact
indicators on the interface and on the reference.  This module reduces it to a face-level statement
`InterfaceLabelFaceCorrespondence`: an equivalence `lab` of the retained labels of the torus world and of the
plane, preserving mass and coefficient, such that every face of the carrier of a label has a face of the carrier
of its image with the same membership in the contact faces of the interface and of the reference, and
conversely.  The reduction is purely logical (`interfacePerturbedLabelClause_of_faceCorrespondence`).

PROVEN here: the reduction.  NOT proved here: `InterfaceLabelFaceCorrespondence` itself, which is the geometric
content of part 4 (the planar label lift `InterfacePerturbation.planarLabelLift` along an embedded connected
partial matching containing the window, and the agreement of the interface and of its planar lift on the
anchored carriers); the consumer chooses `keep`, `keepPlane` so that it holds.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical symmDiff
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}

/-- The contact indicator depends only on whether the set meets the carrier. -/
theorem contactSetIndicator_congr {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (w w' : Option F.Sector) (x : F.Label w) (x' : F.Label w')
    (I : Set (F.Plaquette w)) (I' : Set (F.Plaquette w'))
    (h : (∃ p, p ∈ I ∧ p ∈ F.carrier w x) ↔ (∃ p', p' ∈ I' ∧ p' ∈ F.carrier w' x')) :
    contactSetIndicator F w x I = contactSetIndicator F w' x' I' := by
  unfold contactSetIndicator
  exact if_congr h rfl rfl

/-- **Anchored labels from a face-level correspondence.**  An equivalence `lab` of the retained labels of two
worlds such that each carrier face of a label has a carrier face of its image with the same membership in the
two contact-face sets, and conversely, restricts to an equivalence of the anchored labels that preserves the
contact indicators on both sets. -/
theorem anchoredLabels_equiv_of_faceCorrespondence {C₀ : ℕ} (F : InterfaceContactFamily C₀)
    (w : Option F.Sector) (keep : F.Label w → Prop) (keepPlane : F.Label none → Prop)
    (I ref : Set (F.Plaquette w)) (Ip refp : Set (F.Plaquette none))
    (lab : {x : F.Label w // keep x} ≃ {x' : F.Label none // keepPlane x'})
    (hf : ∀ x, ∀ p ∈ F.carrier w x.1, ∃ p' ∈ F.carrier none (lab x).1,
      (p ∈ I ↔ p' ∈ Ip) ∧ (p ∈ ref ↔ p' ∈ refp))
    (hb : ∀ x, ∀ p' ∈ F.carrier none (lab x).1, ∃ p ∈ F.carrier w x.1,
      (p ∈ I ↔ p' ∈ Ip) ∧ (p ∈ ref ↔ p' ∈ refp)) :
    ∃ eL : interfacePerturbedAnchoredLabels F w keep I ref ≃
        interfacePerturbedAnchoredLabels F none keepPlane Ip refp,
      (∀ x, (eL x).1 = (lab ⟨x.1, x.2.1⟩).1) ∧
      (∀ x, contactSetIndicator F w x.1 I = contactSetIndicator F none (eL x).1 Ip) ∧
      (∀ x, contactSetIndicator F w x.1 ref = contactSetIndicator F none (eL x).1 refp) := by
  have fwd : ∀ x : interfacePerturbedAnchoredLabels F w keep I ref,
      (lab ⟨x.1, x.2.1⟩).1 ∈ interfacePerturbedAnchoredLabels F none keepPlane Ip refp := by
    intro x
    refine ⟨(lab ⟨x.1, x.2.1⟩).2, ?_⟩
    obtain ⟨p, hp, hpc⟩ := x.2.2
    obtain ⟨p', hp'c, hI, hr⟩ := hf ⟨x.1, x.2.1⟩ p hpc
    refine ⟨p', ?_, hp'c⟩
    rw [Set.mem_symmDiff] at hp ⊢
    tauto
  have bwd : ∀ y : interfacePerturbedAnchoredLabels F none keepPlane Ip refp,
      (lab.symm ⟨y.1, y.2.1⟩).1 ∈ interfacePerturbedAnchoredLabels F w keep I ref := by
    intro y
    refine ⟨(lab.symm ⟨y.1, y.2.1⟩).2, ?_⟩
    obtain ⟨p', hp', hp'c⟩ := y.2.2
    have hx : (lab (lab.symm ⟨y.1, y.2.1⟩)).1 = y.1 := by
      rw [lab.apply_symm_apply]
    obtain ⟨p, hpc, hI, hr⟩ := hb (lab.symm ⟨y.1, y.2.1⟩) p' (by rw [hx]; exact hp'c)
    refine ⟨p, ?_, hpc⟩
    rw [Set.mem_symmDiff] at hp' ⊢
    tauto
  let eL : interfacePerturbedAnchoredLabels F w keep I ref ≃
      interfacePerturbedAnchoredLabels F none keepPlane Ip refp :=
    { toFun := fun x => ⟨(lab ⟨x.1, x.2.1⟩).1, fwd x⟩
      invFun := fun y => ⟨(lab.symm ⟨y.1, y.2.1⟩).1, bwd y⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (lab.symm ⟨(lab ⟨x.1, x.2.1⟩).1, (lab ⟨x.1, x.2.1⟩).2⟩).1 = x.1
        rw [Subtype.coe_eta, lab.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change (lab ⟨(lab.symm ⟨y.1, y.2.1⟩).1, (lab.symm ⟨y.1, y.2.1⟩).2⟩).1 = y.1
        rw [Subtype.coe_eta, lab.apply_symm_apply] }
  refine ⟨eL, fun x => rfl, fun x => ?_, fun x => ?_⟩
  · apply contactSetIndicator_congr
    constructor
    · rintro ⟨p, hpI, hpc⟩
      obtain ⟨p', hp'c, hI, -⟩ := hf ⟨x.1, x.2.1⟩ p hpc
      exact ⟨p', hI.mp hpI, hp'c⟩
    · rintro ⟨p', hpI, hpc⟩
      obtain ⟨p, hpc', hI, -⟩ := hb ⟨x.1, x.2.1⟩ p' hpc
      exact ⟨p, hI.mpr hpI, hpc'⟩
  · apply contactSetIndicator_congr
    constructor
    · rintro ⟨p, hpI, hpc⟩
      obtain ⟨p', hp'c, -, hr⟩ := hf ⟨x.1, x.2.1⟩ p hpc
      exact ⟨p', hr.mp hpI, hp'c⟩
    · rintro ⟨p', hpI, hpc⟩
      obtain ⟨p, hpc', -, hr⟩ := hb ⟨x.1, x.2.1⟩ p' hpc
      exact ⟨p, hr.mpr hpI, hpc'⟩

/-- **The face-level correspondence of the retained labels** of a periodic history `K` and a planar history `H`
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]): an equivalence `lab` of the retained labels of the torus world and of the plane preserving
mass and coefficient, such that every face of the carrier of a label is matched by a face of the carrier of its
image with the same membership in the contact faces of the interface and of the reference, and conversely.  This
is the statement the consumer must supply for the pair `(keep, keepPlane)`; it is not proved here. -/
def InterfaceLabelFaceCorrespondence {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (keepPlane : U.family.Label none → Prop) {ψ : PlanarFootprintReference}
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (H : InterfaceFinitePlanarHistory ψ) : Prop :=
  ∃ lab : {x : U.family.Label (interfacePhysicalContactWorld U hn M) // keep x} ≃
      {x' : U.family.Label none // keepPlane x'},
    (∀ x, U.family.mass (interfacePhysicalContactWorld U hn M) x.1 =
      U.family.mass none (lab x).1) ∧
    (∀ x, U.family.coefficient (interfacePhysicalContactWorld U hn M) x.1 =
      U.family.coefficient none (lab x).1) ∧
    (∀ x, ∀ p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x.1,
      ∃ p' ∈ U.family.carrier none (lab x).1,
        (p ∈ interfacePhysicalContactFaces U hn M hM K.periodicInterface ↔
          p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1) ∧
        (p ∈ interfacePhysicalContactFaces U hn M hM φ ↔
          p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin)) ∧
    (∀ x, ∀ p' ∈ U.family.carrier none (lab x).1,
      ∃ p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x.1,
        (p ∈ interfacePhysicalContactFaces U hn M hM K.periodicInterface ↔
          p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1) ∧
        (p ∈ interfacePhysicalContactFaces U hn M hM φ ↔
          p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin))

/-- **The label clause from the face-level correspondence** (conditional helper: PROVEN UNDER FURTHER
ASSUMPTIONS, the assumption being `InterfaceLabelFaceCorrespondence`). -/
theorem interfacePerturbedLabelClause_of_faceCorrespondence {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (keepPlane : U.family.Label none → Prop) {ψ : PlanarFootprintReference}
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) (H : InterfaceFinitePlanarHistory ψ)
    (h : InterfaceLabelFaceCorrespondence U hn M hM keep keepPlane K H) :
    InterfacePerturbedLabelClause U hn M hM keep keepPlane K H := by
  obtain ⟨lab, hm, hc, hf, hb⟩ := h
  obtain ⟨eL, he, hI, hr⟩ := anchoredLabels_equiv_of_faceCorrespondence U.family
    (interfacePhysicalContactWorld U hn M) keep keepPlane
    (interfacePhysicalContactFaces U hn M hM K.periodicInterface : Set _)
    (interfacePhysicalContactFaces U hn M hM φ : Set _)
    (interfacePerturbedPlanarContactFaces U.family H.interface.1)
    (interfacePerturbedPlanarContactFaces U.family ψ.spin) lab hf hb
  exact ⟨eL, fun x => by rw [he x]; exact hm ⟨x.1, x.2.1⟩,
    fun x => by rw [he x]; exact hc ⟨x.1, x.2.1⟩, hI, hr⟩

/-- **The anchored history identification for window histories on a box chart** (conditional helper: PROVEN
UNDER FURTHER ASSUMPTIONS).  The localization `hloc` is `interfaceWindowHistory_localized_box` (PROVEN); the
only assumption is the face-level label correspondence `hfaces` of the retained labels `(keep, keepPlane)` for
the planar lift of every window history. -/
theorem interfacePerturbedPlanarAnchoredHistoryIdentification_of_box {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (hn3 : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn3 M) → Prop)
    (keepPlane : U.family.Label none → Prop)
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
    (hfaces : ∀ X : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W,
      InterfaceLabelFaceCorrespondence U hn3 M hM keep keepPlane
        (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
        (interfacePlanarHistoryLift (interfaceBudgetCompatibleCollectionHistoryEquiv W X.1).1
          (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn)
          (interfaceWindowHistory_localized_box c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn enlarge hcover
            W hWbox X))) :
    ∃ (retain : InterfaceFinitePlanarHistory (planarHistory_reference φ hφ) → Prop)
      (e : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W ≃ {H // retain H})
      (observe : {H // retain H} → Finset (Finset (Finset
        (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))),
      InterfacePerturbedPlanarAnchoredHistoryIdentification U hn3 M hM keep enlarge W visible
        retain keepPlane e observe :=
  interfacePerturbedPlanarAnchoredHistoryIdentification_of_lift U hn3 M hM keep enlarge W visible
    keepPlane (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn)
    (fun X => interfaceWindowHistory_localized_box c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hω hn enlarge hcover
      W hWbox X)
    (fun X => interfacePerturbedLabelClause_of_faceCorrespondence U hn3 M hM keep keepPlane _ _
      (hfaces X))

section PlanarLift

/-- The retained torus labels over the pattern `P` (Definition 3.27 [`def:interface-perturbation`]): the labels whose projected carrier, after
a period translation `d`, lies in the chosen component of the lifted pattern. -/
def interfaceKeepOver {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (root : P.liftSupport) :
    U.family.Label (interfacePhysicalContactWorld U hn M) → Prop :=
  fun x => ∃ d : diagonalLattice n Θ₁ Θ₂,
    {v | ∃ u ∈ U.projectedCarrier (interfacePhysicalContactWorld U hn M) x,
      v = translateHex d.val u} ⊆ P.liftComponent root

/-- The retained planar labels over the pattern `P`: the labels whose projected carrier lies in the chosen
component of the lifted pattern. -/
def interfaceKeepPlaneOver {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂)) (root : P.liftSupport) :
    U.family.Label none → Prop :=
  fun x => {v | ∃ p ∈ U.family.carrier none x,
    v ∈ projectedPlaquetteTriangles (U.family.planarPlaquetteEquiv p)} ⊆ P.liftComponent root

/-- **The face-level correspondence along the planar label lift** (the geometric content of part 4, NOT proved):
for the equivalence `U.planarLabelLift` of the labels over an embedded connected pattern `P` (trivial stabilizer),
each face of the carrier of a label is matched by a face of the carrier of its planar image with the same
membership in the contact faces of the interface (`K` resp. `H`) and of the reference, and conversely. -/
def InterfaceCarrierFaceCorrespondence {C₀ : ℕ} (U : InterfacePerturbation C₀) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ) : Prop :=
  (∀ x : {x // interfaceKeepOver U hn M P root x}, ∀ p ∈ U.family.carrier
      (interfacePhysicalContactWorld U hn M) x.1,
    ∃ p' ∈ U.family.carrier none
        (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x).1,
      (p ∈ interfacePhysicalContactFaces U hn M hM K.periodicInterface ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1) ∧
      (p ∈ interfacePhysicalContactFaces U hn M hM φ ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin)) ∧
  (∀ x : {x // interfaceKeepOver U hn M P root x}, ∀ p' ∈ U.family.carrier none
        (U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x).1,
    ∃ p ∈ U.family.carrier (interfacePhysicalContactWorld U hn M) x.1,
      (p ∈ interfacePhysicalContactFaces U hn M hM K.periodicInterface ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family H.interface.1) ∧
      (p ∈ interfacePhysicalContactFaces U hn M hM φ ↔
        p' ∈ interfacePerturbedPlanarContactFaces U.family ψ.spin))

/-- **Mass and coefficient come for free along the planar label lift** (conditional helper): with the retained
labels `interfaceKeepOver`, `interfaceKeepPlaneOver` and the equivalence `U.planarLabelLift`, only the face-level
correspondence of the carriers remains for `InterfaceLabelFaceCorrespondence`. -/
theorem interfaceLabelFaceCorrespondence_of_planarLift {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (P : TorusPartialMatching (diagonalLattice n Θ₁ Θ₂))
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce P.support).Connected)
    (hMP : P.ContainedIn (honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M))
    (root : P.liftSupport) (height : ℤ) (htrivial : P.componentStabilizer root = ⊥)
    (K : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) {ψ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory ψ)
    (h : InterfaceCarrierFaceCorrespondence U hn M hM P hconn hMP root height htrivial K H) :
    InterfaceLabelFaceCorrespondence U hn M hM (interfaceKeepOver U hn M P root)
      (interfaceKeepPlaneOver U P root) K H :=
  ⟨U.planarLabelLift n Θ₁ Θ₂ hn M P hconn hMP root height htrivial,
    fun x => U.planarLabelLift_mass n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x,
    fun x => U.planarLabelLift_coefficient n Θ₁ Θ₂ hn M P hconn hMP root height htrivial x,
    h.1, h.2⟩

end PlanarLift

end
end TiltedIsing.Impl.Interface

/-!
## Statement — `InterfaceLabelFaceCorrespondence`, `interfacePerturbedLabelClause_of_faceCorrespondence`

Source: `lem:interface-perturbed-anchored-lifting` part 4 (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]) and the label clause of
`InterfacePerturbedPlanarAnchoredHistoryIdentification` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
`InterfaceLabelFaceCorrespondence U hn M hM keep keepPlane K H` (a Prop, NOT proved here): for the perturbation `U`,
`n ≥ 3`, a tiling `M ∈ gammaCompatible`, retained-label predicates `keep` (torus world) and `keepPlane` (plane), a
periodic complete history `K` and a planar history `H` over `ψ`: there is an equivalence `lab` of `{x // keep x}`
with `{x' // keepPlane x'}` preserving `mass` and `coefficient`, such that each carrier face `p` of `x` has a
carrier face `p'` of `lab x` with `p ∈ I ↔ p' ∈ Ip` and `p ∈ ref ↔ p' ∈ refp` (`I`, `ref`, `Ip`, `refp` as in
`InterfacePerturbedLabelClause`), and conversely.
`interfacePerturbedLabelClause_of_faceCorrespondence`: PROVEN UNDER FURTHER ASSUMPTIONS (the correspondence);
the conclusion is `InterfacePerturbedLabelClause` for the same data.  Quantifier order: `U`, `n`, `M`, `keep`,
`keepPlane`, `K`, `H`, correspondence.  The correspondence is the geometric content of part 4 (the planar label
lift `InterfacePerturbation.planarLabelLift` along an embedded connected partial matching, `H_P = 0`) and the
agreement of `K.interface` with its planar lift on the anchored carriers; the consumer must choose `keep` and
`keepPlane` so that it holds (e.g. both `retain labels whose projected carrier lies in the window component`).

`interfaceKeepOver`, `interfaceKeepPlaneOver`, `InterfaceCarrierFaceCorrespondence`,
`interfaceLabelFaceCorrespondence_of_planarLift`: for a connected partial matching `P` of the diagonal torus
contained in the tiling (`hMP`), a root `root` of its lift with trivial component stabilizer (`htrivial`; the
embedded case `H_P = {0}`, Definition 3.27 [`def:interface-perturbation`]) and the retained labels over `P` (torus: some period translate of the projected
carrier lies in the lifted component; plane: the projected carrier lies in it), the equivalence
`U.planarLabelLift` preserves mass and coefficient by the fields `planarLabelLift_mass` and
`planarLabelLift_coefficient` of `InterfacePerturbation`; so `InterfaceLabelFaceCorrespondence` for
`(interfaceKeepOver, interfaceKeepPlaneOver)` reduces to the carrier-face statement
`InterfaceCarrierFaceCorrespondence` (a Prop, NOT proved).  PROVEN UNDER FURTHER ASSUMPTIONS (that Prop).
`interfacePerturbedPlanarAnchoredHistoryIdentification_of_box`: `of_lift` with `hloc` supplied by
`interfaceWindowHistory_localized_box`; PROVEN UNDER FURTHER ASSUMPTIONS (`hfaces`, the face-level correspondence
for the planar lift of every window history); it does NOT prove that `retain` (the range of the lift) is the
source's planar window class (surjectivity of the lift is not proved).
-/
