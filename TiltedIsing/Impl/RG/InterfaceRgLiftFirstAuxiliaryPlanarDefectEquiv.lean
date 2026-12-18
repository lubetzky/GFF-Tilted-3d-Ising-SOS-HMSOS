-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarColumnOrbits
import TiltedIsing.Impl.Sos.PlanarHistoryFamilyTransport
import TiltedIsing.Impl.Interface.InterfacePlanarHistoryUniqueness

/-! # Bijection of the actual planar and cylindrical defect families -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem planarMember_support_eq_component {A : Type} (D : Finset A)
    (support : A → Set Square) (E : Set Square)
    (covers : ∀ x, x ∈ E ↔ ∃ a ∈ D, x ∈ support a)
    (separated : ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
      ∀ x ∈ support a, ∀ y ∈ support b, ¬ (x = y ∨ SqStarAdj x y))
    (a : ↥D) (connected : SqStarConnected (support a.val)) {r : Square} (hr : r ∈ support a.val) :
    liftFirstSupportComponent E r = support a.val := by
  have enters {x : Square} (hx : x ∈ support a.val) : x ∈ E := (covers x).mpr ⟨a.val, a.property, hx⟩
  ext x
  constructor
  · rintro ⟨_, path⟩
    induction path with
    | refl => exact hr
    | @tail u v path step ih =>
      obtain ⟨b, hb, hv⟩ := (covers v).mp step.2.1
      have he : a.val = b := by
        by_contra hn
        exact separated a.val a.property b hb hn u (ih step.1) v hv (Or.inr step.2.2)
      exact he.symm ▸ hv
  · intro hx
    exact ⟨enters hx, Relation.ReflTransGen.mono
      (fun _ _ step => ⟨enters step.1, enters step.2.1, step.2.2⟩) r x (connected hr hx)⟩

/-- A planar defect has the full support of one lifted cylindrical defect.
Its transverse projection is bijective and its physical collar faces are
on the selected diagonal sheet. -/
def AuxiliaryLiftFirstPlanarDefectMatch {L : Type} [AddCommGroup L] (G : L →+ Cube)
    (i : Fin 3) {τ : Cube → Bool} (W : Set HexVertex) (D : Set Square)
    (d : CylAxisDefect G i τ) : Prop :=
  Set.BijOn (QuotientAddGroup.mk : Square → CylAxisSquareTorus G i) D d.support ∧
  ∃ r, r ∈ cylAxisSupportLift G i d.support ∧ D = cylLiftedSupportComponent G i d.support r ∧
    ∀ f ∈ cylLiftFirstComponentFaces G i τ d.support r,
      ∀ v ∈ projectedPlaquetteTriangles f.1, v ∈ W

private theorem planarFamilyEquiv_of_ownerOrbits {L : Type} [AddCommGroup L] {G : L →+ Cube}
    {i : Fin 3} {τ σ' τ' : Cube → Bool}
    (F : Finset (CylAxisDefect G i τ)) (hF : CylAxisDefectFamilySeparated F)
    (hNonempty : ∀ d : ↥F, d.val.support.Nonempty)
    {W : Set HexVertex} (orbits : AuxiliaryLiftFirstPlanarOwnerOrbits G i F W σ' τ')
    {A : Type} (D : Finset A) (support : A → Set Square)
    (covers : ∀ x, x ∈ axisDefectSupport i σ' τ' ↔ ∃ a ∈ D, x ∈ support a)
    (separated : ∀ a ∈ D, ∀ b ∈ D, a ≠ b →
      ∀ x ∈ support a, ∀ y ∈ support b, ¬ (x = y ∨ SqStarAdj x y))
    (hne : ∀ a : ↥D, (support a.val).Nonempty)
    (hconn : ∀ a : ↥D, SqStarConnected (support a.val)) :
    ∃ e : ↥D ≃ ↥F, ∀ a,
      AuxiliaryLiftFirstPlanarDefectMatch G i W (support a.val) (e a).val := by
  let q : Square → CylAxisSquareTorus G i := QuotientAddGroup.mk
  let E := axisDefectSupport i σ' τ'
  obtain ⟨hE, _, perOwner⟩ := orbits
  have enters {a : ↥D} {x : Square} (hx : x ∈ support a.val) : x ∈ E :=
    (covers x).mpr ⟨a.val, a.property, hx⟩
  have matchOwner (a : ↥D) : ∃ d : ↥F,
      AuxiliaryLiftFirstPlanarDefectMatch G i W (support a.val) d.val := by
    obtain ⟨r, hr⟩ := hne a
    obtain ⟨d, hd, hK, hq, _, hf⟩ := perOwner r (enters hr)
    have he := planarMember_support_eq_component D support E covers separated a (hconn a) hr
    exact ⟨d, he ▸ hq, r, hd, he.symm.trans hK, hf⟩
  choose f hf using matchOwner
  have hinj : Function.Injective f := by
    intro a b he
    by_contra hn
    obtain ⟨x, hx⟩ := hne a
    have hq : q x ∈ (f b).val.support := (congrArg (fun d : ↥F => d.val.support) he) ▸ (hf a).1.mapsTo hx
    obtain ⟨y, hy, hxy⟩ := (hf b).1.surjOn hq
    exact separated a.val a.property b.val b.property (fun h => hn (Subtype.ext h)) x hx y hy
      (Or.inl (hE.injOn (enters hx) (enters hy) hxy.symm))
  have hsurj : Function.Surjective f := by
    intro d
    obtain ⟨y, hy⟩ := hNonempty d
    obtain ⟨x, hx, hq⟩ := hE.surjOn (Set.mem_iUnion.mpr ⟨d, hy⟩)
    obtain ⟨a, ha, hx'⟩ := (covers x).mp hx
    let a' : ↥D := ⟨a, ha⟩
    refine ⟨a', Subtype.ext ?_⟩
    by_contra hn
    exact hF (f a').val (f a').property d.val d.property hn (q x)
      ((hf a').1.mapsTo hx') y hy (Or.inl hq)
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Each actual finite family in the planar complete history is in
-- bijection with the corresponding cylindrical family. The actual
-- changed-column support of every member is identified by projection.
theorem auxiliaryLiftFirst_planarHistory_defectEquivs_of_reference_agreement {S : InterfaceMatchingSector}
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching (diagonalLattice S.n S.Θ₁ S.Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (hM : P.ContainedIn S.planeMatching)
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
      ∃ (eT : ↥H.lower.outerDefects ≃ ↥X.history.lower.outerDefects)
        (eF : ↥H.lower.innerDefects ≃ ↥X.history.lower.innerDefects)
        (eI : ↥H.vertical ≃ ↥X.history.verticalDefects),
        (∀ a : ↥H.lower.outerDefects,
          AuxiliaryLiftFirstPlanarDefectMatch (auxiliaryPeriodMap S) 0 (P.liftComponent root)
            (axisDefectSupport 0 a.val.val.val φ.spin) (eT a).val) ∧
        (∀ a : ↥H.lower.innerDefects,
          AuxiliaryLiftFirstPlanarDefectMatch (auxiliaryPeriodMap S) 1 (P.liftComponent root)
            (axisDefectSupport 1 a.val.val.val H.lower.intermediate.val) (eF a).val) ∧
        ∀ a : ↥H.vertical,
          AuxiliaryLiftFirstPlanarDefectMatch (auxiliaryPeriodMap S) 2 (P.liftComponent root)
            (axisDefectSupport 2 a.val.val.val H.lower.finalState.val) (eI a).val := by
  obtain ⟨H, trace, support, outer, inner, third⟩ :=
    auxiliaryLiftFirst_planarHistory_ownerOrbits_of_reference_agreement X h₃ P hP hM root htrivial hW φ hφ
  let h := X.history.lower
  obtain ⟨eT, ht⟩ := planarFamilyEquiv_of_ownerOrbits h.outerDefects h.outerSeparated
    (fun d => h.outerSupportsNonempty d.val d.property) outer H.lower.outerDefects
    (fun a => axisDefectSupport 0 a.val.val φ.spin)
    (planarHistory_patch_support_iff 0 φ.spin H.lower.intermediate.val _ H.lower.outerPatch)
    H.lower.outerSeparated (fun a => a.val.property.2.2.1) (fun a => a.val.property.2.2.2)
  obtain ⟨eF, hf⟩ := planarFamilyEquiv_of_ownerOrbits h.innerDefects h.innerSeparated
    (fun d => h.innerSupportsNonempty d.val d.property) inner H.lower.innerDefects
    (fun a => axisDefectSupport 1 a.val.val H.lower.intermediate.val)
    (planarHistory_patch_support_iff 1 _ H.lower.finalState.val _ H.lower.innerPatch)
    H.lower.innerSeparated (fun a => a.val.property.2.2.1) (fun a => a.val.property.2.2.2)
  obtain ⟨eI, hi⟩ := planarFamilyEquiv_of_ownerOrbits X.history.verticalDefects X.history.verticalSeparated
    (fun d => X.history.verticalNonempty d.val d.property) third H.vertical
    (fun a => axisDefectSupport 2 a.val.val H.lower.finalState.val)
    (interfacePlanarHistory_patch_support_iff H.vertical H.patch)
    H.separated (fun a => a.val.property.2.2.1) (fun a => a.val.property.2.2.2)
  exact ⟨H, trace, support, eT, eF, eI, ht, hf, hi⟩

end
end TiltedIsing.Impl.RG
