-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarOwnerIndices
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliarySlotReadout

/-! # Long-slot equivalence for the actual planar and cylindrical owners -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}
local notation "G" => auxiliaryPeriodMap S
local notation "Λ" => diagonalLattice S.n S.Θ₁ S.Θ₂

private theorem occupiedSlot_equiv_of_readout
    {i : Fin 3} {D : Set OrientedReferenceFace} {V : Set (CylOrientedFace G)}
    (hV : cylOrientedFace G '' D = V)
    (hidx : ∀ f ∈ D, ∀ g ∈ D,
      (cylLiftFirstFaceIndex G i (cylOrientedFace G f) =
        cylLiftFirstFaceIndex G i (cylOrientedFace G g)) ↔
      auxiliaryLiftFirstPlanarFaceIndex i f = auxiliaryLiftFirstPlanarFaceIndex i g) :
    let p := auxiliaryLiftFirstPlanarFaceIndex i
    let q := cylLiftFirstFaceIndex G i
    ∃ e : Set.range (fun f : D => p f.val) ≃ AuxiliaryLiftFirstOccupiedSlots G i V,
      ∀ j, cylOrientedFace G '' {f ∈ D | p f = j.val} = {f ∈ V | q f = (e j).val} := by
  intro p q
  let src := Set.range (fun f : D => p f.val)
  let F (j : src) : D := j.property.choose
  have hf (j : src) : p (F j).val = j.val := j.property.choose_spec
  let out (j : src) : AuxiliaryLiftFirstOccupiedSlots G i V :=
    ⟨q (cylOrientedFace G (F j).val),
      ⟨⟨_, hV ▸ Set.mem_image_of_mem _ (F j).property⟩, rfl⟩⟩
  have ho : Function.Bijective out := by
    constructor
    · intro j k h
      apply Subtype.ext
      exact (hf j).symm.trans (((hidx _ (F j).property _ (F k).property).mp
        (congrArg Subtype.val h)).trans (hf k))
    · rintro ⟨_, ⟨f, hfV⟩, rfl⟩
      obtain ⟨g, hg, rfl⟩ := hV.symm ▸ hfV
      let j : src := ⟨p g, ⟨⟨g, hg⟩, rfl⟩⟩
      exact ⟨j, Subtype.ext ((hidx _ (F j).property _ hg).mpr (hf j))⟩
  refine ⟨Equiv.ofBijective out ho, fun j => ?_⟩
  ext z
  constructor
  · rintro ⟨f, ⟨hfD, h⟩, rfl⟩
    exact ⟨hV ▸ Set.mem_image_of_mem _ hfD,
      (hidx _ hfD _ (F j).property).mpr (h.trans (hf j).symm)⟩
  · rintro ⟨hz, he⟩
    obtain ⟨f, hfD, rfl⟩ := hV.symm ▸ hz
    exact ⟨f, ⟨hfD, ((hidx _ hfD _ (F j).property).mp he).trans (hf j)⟩, rfl⟩

private def longSlotOccupiedEquiv {A F : Type} (D : Set F) (p : F → A) (L : ℕ) (hL : 0 < L) :
    {j : A // L ≤ {f ∈ D | p f = j}.ncard} ≃
      {j : Set.range (fun f : D => p f.val) // L ≤ {f ∈ D | p f = j.val}.ncard} where
  toFun j := ⟨⟨j.val, by
    obtain ⟨f, hf, he⟩ := Set.nonempty_of_ncard_ne_zero
      (show {f ∈ D | p f = j.val}.ncard ≠ 0 from by have := j.property; omega)
    exact ⟨⟨f, hf⟩, he⟩⟩, j.property⟩
  invFun j := ⟨j.val.val, j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem retainedLongSlots_equiv {φ : PlanarFootprintReference}
    (H : InterfaceFinitePlanarHistory φ) (X : AuxiliaryInterfaceHistory S)
    (d : AuxiliaryLiftFirstPlanarOwner H) (e : AuxiliaryLiftFirstRawOwner X)
    (L : ℕ) (hL : 0 < L)
    (P : TorusPartialMatching Λ) (root : P.liftSupport) (ht : P.componentStabilizer root = ⊥)
    (hi : e.elim (fun a => a.elim (fun _ => 0) (fun _ => 1)) (fun _ => 2) =
      auxiliaryLiftFirstPlanarOwnerDirection H d)
    (hV : cylOrientedFace G '' auxiliaryLiftFirstPlanarRetainedOwnerFaces H d =
      auxiliaryLiftFirstRetainedOwnerFaces X e)
    (hW : ∀ f ∈ auxiliaryLiftFirstPlanarRetainedOwnerFaces H d, IsWBond (P.liftComponent root) f.1)
    (hidx : ∀ f ∈ auxiliaryLiftFirstPlanarRetainedOwnerFaces H d,
      ∀ g ∈ auxiliaryLiftFirstPlanarRetainedOwnerFaces H d,
      let i := auxiliaryLiftFirstPlanarOwnerDirection H d
      (cylLiftFirstFaceIndex G i (cylOrientedFace G f) =
        cylLiftFirstFaceIndex G i (cylOrientedFace G g)) ↔
      auxiliaryLiftFirstPlanarFaceIndex i f = auxiliaryLiftFirstPlanarFaceIndex i g) :
    ∃ E : AuxiliaryLiftFirstPlanarOwnerLongSlots H d L ≃
        {j : AuxiliaryOldOwnerSlot X e // L ≤ (auxiliaryLiftFirstRetainedSlot X e j).ncard},
      ∀ j, cylOrientedFace G '' auxiliaryLiftFirstPlanarRetainedSlot H d j.val =
        auxiliaryLiftFirstRetainedSlot X e (E j).val := by
  let D := auxiliaryLiftFirstPlanarRetainedOwnerFaces H d
  let V := auxiliaryLiftFirstRetainedOwnerFaces X e
  let i := auxiliaryLiftFirstPlanarOwnerDirection H d
  let p := auxiliaryLiftFirstPlanarFaceIndex i
  let q (f : CylOrientedFace G) := auxiliaryOldOwnerSlot X e f
  obtain ⟨a, ha⟩ := occupiedSlot_equiv_of_readout hV hidx
  have hb' := auxiliaryLiftFirst_ownerSlotEquiv X e
  dsimp only at hb'
  rw [hi] at hb'
  obtain ⟨b, hb⟩ := hb'
  let F := a.trans b
  have images (j : Set.range (fun f : D => p f.val)) :
      cylOrientedFace G '' {f ∈ D | p f = j.val} = {f ∈ V | q f = (F j).val} :=
    (ha j).trans (hb (a j)).symm
  have sizes (j : Set.range (fun f : D => p f.val)) :
      L ≤ {f ∈ D | p f = j.val}.ncard ↔ L ≤ {f ∈ V | q f = (F j).val}.ncard := by
    rw [← images j]
    have inj : Set.InjOn (cylOrientedFace G) {f ∈ D | p f = j.val} :=
      (auxiliaryLiftFirst_planarFaceProjection_injOn P root ht).mono (fun f hf => hW f hf.1)
    rw [inj.bijOn_image.ncard_eq]
  let l := longSlotOccupiedEquiv D p L hL
  let r := longSlotOccupiedEquiv V q L hL
  let out := l.trans ((F.subtypeEquiv sizes).trans r.symm)
  exact ⟨out, fun j => images (l j).val⟩

-- Statement (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- On the actual embedded planar history the owner bijection carries all
-- long slots, preserving their full retained face slices and multiplicity.
theorem auxiliaryLiftFirst_planarHistory_retainedLongSlots
    (X : AuxiliaryInterfaceHistory S) (h₃ : AuxiliarySectorVerticalActive S)
    (P : TorusPartialMatching Λ) (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (hM : P.ContainedIn S.planeMatching) (root : P.liftSupport)
    (ht : P.componentStabilizer root = ⊥) (hW : auxiliaryLiftFirstTriangleWindow X ⊆ P.liftSupport)
    {φ : PlanarFootprintReference}
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S c)
    (H : InterfaceFinitePlanarHistory φ)
    (hH : AuxiliaryLiftFirstPlanarHistorySupport X (P.liftComponent root) H)
    (hE : ∀ C, projectedFootprintTriangleSupport (auxiliaryLiftFirstPlanarExpandedComponent H C) ⊆
      P.liftComponent root)
    (L : ℕ) (hL : 0 < L) :
    ∃ e : AuxiliaryLiftFirstPlanarOwner H ≃ AuxiliaryLiftFirstRawOwner X,
      ∀ d, ∃ E : AuxiliaryLiftFirstPlanarOwnerLongSlots H d L ≃
          {j : AuxiliaryOldOwnerSlot X (e d) // L ≤ (auxiliaryLiftFirstRetainedSlot X (e d) j).ncard},
        ∀ j, cylOrientedFace G '' auxiliaryLiftFirstPlanarRetainedSlot H d j.val =
          auxiliaryLiftFirstRetainedSlot X (e d) (E j).val ∧
          ∀ f ∈ auxiliaryLiftFirstPlanarRetainedSlot H d j.val, IsWBond (P.liftComponent root) f.1 := by
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarHistory_retainedOwnerIndices X h₃ P hP hM root ht hW
    hφ H hH hE
  refine ⟨e, fun d => ?_⟩
  obtain ⟨hi, hm, hw, hidx⟩ := he d
  obtain ⟨E, read⟩ := retainedLongSlots_equiv H X d (e d) L hL P root ht hi hm hw hidx
  exact ⟨E, fun j => ⟨read j, fun f hf => hw f hf.1⟩⟩

end
end TiltedIsing.Impl.RG
