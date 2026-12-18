-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDefects
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryAnchoring
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryColumnDisplacement
import TiltedIsing.Impl.Sos.SmallLocalitySupport
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryLowerSorting

/-! # Changed-column components in the planar lift-first history -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris

/-- Every changed planar column has a cylindrical owner. Its entire planar
star component equals the corresponding lifted cylindrical support, and
the latter's selected sorting faces lie on the chosen diagonal component. -/
def AuxiliaryLiftFirstPlanarOwnerTrace {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (i : Fin 3) {τ : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (W : Set HexVertex) (σ' τ' : Cube → Bool) : Prop :=
  ∀ r ∈ axisDefectSupport i σ' τ', ∃ d : ↥F,
    r ∈ cylAxisSupportLift G i d.val.support ∧
    liftFirstSupportComponent (axisDefectSupport i σ' τ') r =
      cylLiftedSupportComponent G i d.val.support r ∧
    ∀ f ∈ cylLiftFirstComponentFaces G i τ d.val.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W

private theorem planarRelativeChange {W : Set HexVertex} {φ ψ σ τ σ' τ' : Cube → Bool}
    (trace : ∀ c, MeetsW W c → σ' c = σ c ∧ τ' c = τ c)
    (hs : {c | σ' c ≠ ψ c} = {c | IsWCube W c ∧ σ c ≠ φ c})
    (ht : {c | τ' c ≠ ψ c} = {c | IsWCube W c ∧ τ c ≠ φ c})
    (c : Cube) :
    σ' c ≠ τ' c ↔ IsWCube W c ∧ σ c ≠ τ c := by
  constructor
  · intro hc
    have hw : IsWCube W c := by
      by_cases h : σ' c = ψ c
      · have ht' : c ∈ {d | τ' d ≠ ψ d} := fun e => hc (h.trans e.symm)
        rw [ht] at ht'
        exact ht'.1
      · have hs' : c ∈ {d | σ' d ≠ ψ d} := h
        rw [hs] at hs'
        exact hs'.1
    obtain ⟨h₁, h₂⟩ := trace c ⟨0, hw 0⟩
    exact ⟨hw, by simpa only [h₁, h₂] using hc⟩
  · rintro ⟨hw, hc⟩
    obtain ⟨h₁, h₂⟩ := trace c ⟨0, hw 0⟩
    simpa only [h₁, h₂] using hc

private theorem planarOwnerTrace_of_change {Λ : AddSubgroup HexCoord} (P : TorusPartialMatching Λ)
    (root : P.liftSupport) {L : Type} [AddCommGroup L] {G : L →+ Cube} (i : Fin 3)
    {σ τ σ' τ' : Cube → Bool} (F : Finset (CylAxisDefect G i τ))
    (hF : CylAxisDefectFamilySeparated F) (patch : σ = combineCylAxisDefectFamily G i τ F hF)
    (change : ∀ c, σ' c ≠ τ' c ↔ IsWCube (P.liftComponent root) c ∧ σ c ≠ τ c)
    (anchored : ∀ (d : ↥F) (r : Square), r ∈ cylAxisSupportLift G i d.val.support →
      ∃ root' : P.liftSupport,
        (∀ f ∈ cylLiftFirstComponentFaces G i τ d.val.support r,
          ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ P.liftComponent root') ∧
        (∀ c, axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r →
          σ c ≠ τ c → IsWCube (P.liftComponent root') c)) :
    AuxiliaryLiftFirstPlanarOwnerTrace G i F (P.liftComponent root) σ' τ' := by
  let W := P.liftComponent root
  let E := axisDefectSupport i σ' τ'
  have src (x : Square) (hx : x ∈ E) :
      ∃ c, axisPlanePoint i c = x ∧ IsWCube W c ∧ σ c ≠ τ c := by
    change x ∈ axisDefectSupport i σ' τ' at hx
    rw [axisDefectSupport_eq_changedCube_image] at hx
    obtain ⟨c, hc, he⟩ := hx
    exact ⟨c, he, (change c).mp hc⟩
  have owner (x : Square) (hx : x ∈ E) :
      ∃ d : ↥F, x ∈ cylAxisSupportLift G i d.val.support := by
    obtain ⟨c, rfl, _, hc⟩ := src x hx
    obtain ⟨d, hd, hs⟩ := cyl_patch_changed_spin_support F hF c (patch ▸ hc)
    exact ⟨⟨d, hd⟩, hs⟩
  intro r hr
  obtain ⟨d, hd⟩ := owner r hr
  obtain ⟨r', faces, cubes⟩ := anchored d r hd
  obtain ⟨c, hc, hcW, hcn⟩ := src r hr
  have hcK : axisPlanePoint i c ∈ cylLiftedSupportComponent G i d.val.support r :=
    hc.symm ▸ (show r ∈ cylLiftedSupportComponent G i d.val.support r from ⟨hd, .refl⟩)
  have hrootEq : P.liftComponent r' = W := by
    have h₁ := cubes c hcK hcn 0
    have h₂ := hcW 0
    ext v
    exact ⟨fun h => ⟨h.1, h₂.2.trans (h₁.2.symm.trans h.2)⟩,
      fun h => ⟨h.1, h₁.2.trans (h₂.2.symm.trans h.2)⟩⟩
  let K := cylLiftedSupportComponent G i d.val.support r
  have enters {x : Square} (hx : x ∈ K) : x ∈ E := by
    have hx' : x ∈ axisDefectSupport i d.val.configuration τ := d.val.supportLiftEq.symm ▸ hx.1
    rw [axisDefectSupport_eq_changedCube_image] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    have hy' : σ y ≠ τ y := by
      rw [patch]
      exact cyl_patch_changed_spin_of_member F hF d.val d.property y hy
    have hyW : IsWCube W y := by simpa only [hrootEq] using cubes y hx hy'
    change axisPlanePoint i y ∈ axisDefectSupport i σ' τ'
    rw [axisDefectSupport_eq_changedCube_image]
    exact ⟨y, (change y).mpr ⟨hyW, hy'⟩, rfl⟩
  have closed {x y : Square} (hx : x ∈ K) (hy : y ∈ E) (hxy : SqStarAdj x y) : y ∈ K := by
    obtain ⟨e, he⟩ := owner y hy
    have hde : d.val = e.val := by
      by_contra hn
      exact hF d.val d.property e.val e.property hn _ hx.1 _ he
        (Or.inr ⟨x, y, rfl, rfl, hxy⟩)
    have hyD : y ∈ cylAxisSupportLift G i d.val.support := hde.symm ▸ he
    exact ⟨hyD, hx.2.tail ⟨hx.1, hyD, hxy⟩⟩
  refine ⟨d, hd, ?_, ?_⟩
  swap
  · intro f hf v hv
    change v ∈ W
    rw [← hrootEq]
    exact faces f hf v hv
  ext x
  constructor
  · rintro ⟨_, p⟩
    induction p with
    | refl => exact ⟨hd, .refl⟩
    | tail _ hab ih => exact closed (ih hab.1) hab.2.1 hab.2.2
  · intro hx
    refine ⟨enters hx, ?_⟩
    have forward {a : Square} (p : Relation.ReflTransGen
        (fun u v => u ∈ cylAxisSupportLift G i d.val.support ∧
          v ∈ cylAxisSupportLift G i d.val.support ∧ SqStarAdj u v) r a) :
        Relation.ReflTransGen (fun u v => u ∈ E ∧ v ∈ E ∧ SqStarAdj u v) r a := by
      induction p with
      | refl => exact .refl
      | tail p hab ih =>
        exact ih.tail ⟨enters ⟨hab.1, p⟩, enters ⟨hab.2.1, p.tail hab⟩, hab.2.2⟩
    exact forward hx.2

private theorem planarOwner_occurs_of_change {L : Type} [AddCommGroup L] {G : L →+ Cube}
    (i : Fin 3) {W : Set HexVertex} {σ τ σ' τ' : Cube → Bool}
    (F : Finset (CylAxisDefect G i τ)) (hF : CylAxisDefectFamilySeparated F)
    (patch : σ = combineCylAxisDefectFamily G i τ F hF)
    (periodic : CylPeriodic G τ)
    (place : ∀ c, σ c ≠ τ c → ∃ p : L, IsWCube W (c + G p))
    (change : ∀ c, σ' c ≠ τ' c ↔ IsWCube W c ∧ σ c ≠ τ c)
    (d : ↥F) (hne : d.val.support.Nonempty) :
    ∃ r ∈ axisDefectSupport i σ' τ', r ∈ cylAxisSupportLift G i d.val.support := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hr : r ∈ axisDefectSupport i d.val.configuration τ := d.val.supportLiftEq.symm ▸ hq
  rw [axisDefectSupport_eq_changedCube_image] at hr
  obtain ⟨c, hc, rfl⟩ := hr
  have hpatch (x : Cube) (hx : d.val.configuration x ≠ τ x) : σ x ≠ τ x := by
    rw [patch]
    exact cyl_patch_changed_spin_of_member F hF d.val d.property x hx
  obtain ⟨p, hp⟩ := place c (hpatch c hc)
  let x := c + G p
  have hx : d.val.configuration x ≠ τ x := by
    change d.val.configuration (c + G p) ≠ τ (c + G p)
    rw [d.val.periodicBubbleFree.1, periodic]
    exact hc
  refine ⟨axisPlanePoint i x, ?_, ?_⟩
  · rw [axisDefectSupport_eq_changedCube_image]
    exact ⟨x, (change x).mpr ⟨hp, hpatch x hx⟩, rfl⟩
  · rw [← d.val.supportLiftEq, axisDefectSupport_eq_changedCube_image]
    exact ⟨x, hx, rfl⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- An active cylindrical history contained in the embedded pattern has
-- a finite planar history. Each planar changed-column component is a
-- whole lifted component of the actual source owner, on the same sheet
-- as the selected sorting faces of that owner.
theorem auxiliaryLiftFirst_planarHistory_ownerTrace_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (root : P.liftSupport) (htrivial : P.componentStabilizer root = ⊥)
    (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    (φ : PlanarFootprintReference)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c) :
    ∃ (H : InterfaceFinitePlanarHistory φ),
      (∀ c, MeetsW (P.liftComponent root) c →
        φ.spin c = auxiliaryReference S c ∧
        H.lower.intermediate.val c = X.history.lower.intermediate c ∧
        H.lower.finalState.val c = X.history.lower.finalSurface c ∧
        H.interface.val c = X.history.interface c) ∧
      AuxiliaryLiftFirstPlanarHistorySupport X (P.liftComponent root) H ∧
      AuxiliaryLiftFirstPlanarOwnerTrace (auxiliaryPeriodMap S) 0 X.history.lower.outerDefects
        (P.liftComponent root) H.lower.intermediate.val φ.spin ∧
      AuxiliaryLiftFirstPlanarOwnerTrace (auxiliaryPeriodMap S) 1 X.history.lower.innerDefects
        (P.liftComponent root) H.lower.finalState.val H.lower.intermediate.val ∧
      AuxiliaryLiftFirstPlanarOwnerTrace (auxiliaryPeriodMap S) 2 X.history.verticalDefects
        (P.liftComponent root) H.interface.val H.lower.finalState.val ∧
      (∀ d : ↥X.history.lower.outerDefects,
        ∃ r ∈ axisDefectSupport 0 H.lower.intermediate.val φ.spin,
          r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 0 d.val.support) ∧
      (∀ d : ↥X.history.lower.innerDefects,
        ∃ r ∈ axisDefectSupport 1 H.lower.finalState.val H.lower.intermediate.val,
          r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 1 d.val.support) ∧
      (∀ d : ↥X.history.verticalDefects,
        ∃ r ∈ axisDefectSupport 2 H.interface.val H.lower.finalState.val,
          r ∈ cylAxisSupportLift (auxiliaryPeriodMap S) 2 d.val.support) := by
  obtain ⟨H, trace, sT, sF, sI⟩ :=
    auxiliaryLiftFirst_exists_planarHistory_of_reference_agreement X h₃ P hP root htrivial hW φ hφ
  let h := X.history.lower
  have sφ : {c | φ.spin c ≠ φ.spin c} =
      {c | IsWCube (P.liftComponent root) c ∧ auxiliaryReference S c ≠ auxiliaryReference S c} := by
    ext c
    simp
  have changeT := planarRelativeChange (fun c hc => ⟨(trace c hc).2.1, (trace c hc).1⟩) sT sφ
  have changeF := planarRelativeChange (fun c hc => ⟨(trace c hc).2.2.1, (trace c hc).2.1⟩) sF sT
  have changeI := planarRelativeChange (fun c hc => ⟨(trace c hc).2.2.2, (trace c hc).2.2.1⟩) sI sF
  have place (σ τ : Cube → Bool)
      (hσ : σ = h.intermediate ∨ σ = h.finalSurface ∨ σ = X.history.interface)
      (hτ : τ = auxiliaryReference S ∨ τ = h.intermediate ∨ τ = h.finalSurface)
      (c : Cube) (hc : σ c ≠ τ c) :
      ∃ p : diagonalLattice S.n S.Θ₁ S.Θ₂, IsWCube (P.liftComponent root) (c + auxiliaryPeriodMap S p) := by
    by_cases hs : σ c = auxiliaryReference S c
    · have ht : τ c ≠ auxiliaryReference S c := fun he => hc (hs.trans he.symm)
      rcases hτ with rfl | rfl | rfl
      · exact (ht rfl).elim
      · exact liftFirst_stageChange_lifts X P hP root hW _ (Or.inl rfl) c ht
      · exact liftFirst_stageChange_lifts X P hP root hW _ (Or.inr (Or.inl rfl)) c ht
    · exact liftFirst_stageChange_lifts X P hP root hW σ hσ c hs
  refine ⟨H, trace, ⟨sT, sF, sI⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact planarOwnerTrace_of_change P root 0 h.outerDefects h.outerSeparated h.intermediateIsPatch changeT
      (fun d _ hd => auxiliaryLiftFirst_outer_diagonalComponent X P hW h₃ d hd)
  · exact planarOwnerTrace_of_change P root 1 h.innerDefects h.innerSeparated h.finalIsPatch changeF
      (fun d _ hd => auxiliaryLiftFirst_inner_diagonalComponent X P hW d hd)
  · exact planarOwnerTrace_of_change P root 2 X.history.verticalDefects X.history.verticalSeparated
      X.history.interfaceIsPatch changeI
      (fun d _ hd => auxiliaryLiftFirst_third_diagonalComponent X P hW d hd)
  · intro d
    exact planarOwner_occurs_of_change 0 h.outerDefects h.outerSeparated h.intermediateIsPatch
      (auxiliaryReference_periodic S) (place _ _ (Or.inl rfl) (Or.inl rfl)) changeT d
      (h.outerSupportsNonempty d.val d.property)
  · intro d
    exact planarOwner_occurs_of_change 1 h.innerDefects h.innerSeparated h.finalIsPatch h.intermediatePeriodic.1
      (place _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))) changeF d
      (h.innerSupportsNonempty d.val d.property)
  · intro d
    exact planarOwner_occurs_of_change 2 X.history.verticalDefects X.history.verticalSeparated
      X.history.interfaceIsPatch h.finalPeriodic.1 (place _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)))
      changeI d (X.history.verticalNonempty d.val d.property)

end TiltedIsing.Impl.RG
