-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarGroupSlots
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowInclusion

/-! # Long slots under inclusion of the marked window into the ambient gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private abbrev BlockLongSlots {S : InterfaceMatchingSector}
    (X : AuxiliaryLiftFirstNormalizedBlock S) (L : ℕ) :=
  Σ d : AuxiliaryLiftFirstRawOwner X.val,
    {j : AuxiliaryOldOwnerSlot X.val d // L ≤ (auxiliaryLiftFirstRetainedSlot X.val d j).ncard}

private def blockSlots_castEquiv {A B : InterfaceMatchingSector} (h : A = B)
    (X : AuxiliaryLiftFirstNormalizedBlock A) (Y : AuxiliaryLiftFirstNormalizedBlock B)
    (he : cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) X = Y) (L : ℕ) :
    BlockLongSlots X L ≃ BlockLongSlots Y L := by
  subst B
  subst Y
  exact Equiv.refl _

private theorem blockSlots_castEquiv_face {A B : InterfaceMatchingSector} (h : A = B)
    (X : AuxiliaryLiftFirstNormalizedBlock A) (Y : AuxiliaryLiftFirstNormalizedBlock B)
    (he : cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) X = Y)
    (L : ℕ) (j : BlockLongSlots X L)
    (D : Set OrientedReferenceFace)
    (hd : cylOrientedFace (auxiliaryPeriodMap A) '' D =
      auxiliaryLiftFirstRetainedSlot X.val j.1 j.2.val) :
    let k := blockSlots_castEquiv h X Y he L j
    cylOrientedFace (auxiliaryPeriodMap B) '' D = auxiliaryLiftFirstRetainedSlot Y.val k.1 k.2.val := by
  subst B
  subst Y
  exact hd

private theorem supportedBlockEmbeddingEquiv {A B X Y : Type}
    (f : A ↪ B) (g : A ⊕ X →₀ ℕ) (I : A ⊕ X ↪ B ⊕ Y)
    (hl : ∀ a, I (.inl a) = .inl (f a))
    (hr : ∀ x, ∃ y, I (.inr x) = .inr y) :
    ∃ e : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn) ≃
        ↥((g.embDomain I).support.preimage Sum.inl Sum.inl_injective.injOn),
      ∀ d, f d.val = (e d).val := by
  let D := ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)
  let D' := ↥((g.embDomain I).support.preimage Sum.inl Sum.inl_injective.injOn)
  let map (d : D) : D' := ⟨f d.val, Finset.mem_preimage.mpr (by
    rw [← hl, Finsupp.support_embDomain]
    exact Finset.mem_map_of_mem I (Finset.mem_preimage.mp d.property))⟩
  have bij : Function.Bijective map := by
    refine ⟨fun x y he => Subtype.ext (f.injective (congrArg Subtype.val he)), ?_⟩
    intro b
    have hb : Sum.inl b.val ∈ (g.embDomain I).support := Finset.mem_preimage.mp b.property
    have hmem : Sum.inl b.val ∈ g.support.map I := (Finsupp.support_embDomain I g) ▸ hb
    obtain ⟨x, hx, h⟩ := Finset.mem_map.mp hmem
    cases x with
    | inl a =>
      exact ⟨⟨a, Finset.mem_preimage.mpr hx⟩, Subtype.ext (Sum.inl.inj ((hl a).symm.trans h))⟩
    | inr a =>
      obtain ⟨y, hy⟩ := hr a
      rw [hy] at h
      cases h
  exact ⟨Equiv.ofBijective map bij, fun _ => rfl⟩

private theorem sigmaForwardWith {A B : Type} (e : A ≃ B)
    {D : A → Type} {E : B → Type} (f : ∀ a, D a ≃ E (e a))
    (p : (Σ a, D a) → (Σ b, E b) → Prop)
    (hp : ∀ a j, p ⟨a, j⟩ ⟨e a, f a j⟩) :
    ∃ F : (Σ a, D a) ≃ (Σ b, E b), ∀ x, p x (F x) :=
  ⟨Equiv.sigmaCongr e f, fun ⟨a, j⟩ => hp a j⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm S₀
local notation "G" => auxiliaryLiftFirstTorusWindowGas U hn M P root
local notation "I" => auxiliaryLiftFirstWindowObjectEmbedding U hn M P root

private theorem windowAmbient_pairedBlocks (t : ℝ) (g : (G t).Config) :
    let g' := g.embDomain (I t)
    ∃ e : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn) ≃
        ↥(g'.support.preimage Sum.inl Sum.inl_injective.injOn),
      ∀ B, auxiliaryLiftFirstWindowBlockEmbedding U hn M P B.val = (e B).val := by
  dsimp only
  let f := auxiliaryLiftFirstWindowBlockEmbedding U hn M P
  let K := auxiliaryLiftFirstNormalizedGasData U s₀ t
  let J : (G t).Obj ↪ K.Obj := I t
  have left (B : (G t).Comp) : J (.inl B) = .inl (f B) := rfl
  have right (x : Sigma (G t).Mk) : ∃ y : Sigma K.Mk, J (.inr x) = .inr y :=
    ⟨⟨auxiliaryLiftFirstWindowMarkLabel U hn M P root x.1,
      auxiliaryLiftFirstWindowMarkDecoration U hn M P root x.1 x.2⟩, rfl⟩
  exact supportedBlockEmbeddingEquiv f g J left right

/-- The window inclusion preserves the block tag, owner tag, and complete
retained face slice of every long slot of the actual marked configuration. -/
theorem auxiliaryLiftFirst_windowAmbient_longSlots (t : ℝ) (g : (G t).Config) (L : ℕ) :
    ∃ E : AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L ≃
        AuxiliaryLiftFirstLongSlots U s₀ t (g.embDomain (I t)) L,
      ∀ (j : AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L) (D : Set OrientedReferenceFace),
        let k := E j
        cylOrientedFace (auxiliaryPeriodMap S₀) '' D =
          auxiliaryLiftFirstRetainedSlot j.1.val.val.val j.2.1 j.2.2.val →
        cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s₀)) '' D =
          auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val := by
  let g' := g.embDomain (I t)
  let A := ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)
  let B := ↥(g'.support.preimage Sum.inl Sum.inl_injective.injOn)
  have hpair : ∃ e : A ≃ B, ∀ d, auxiliaryLiftFirstWindowBlockEmbedding U hn M P d.val = (e d).val :=
    windowAmbient_pairedBlocks U hn M P root t g
  let pairs : A ≃ B := hpair.choose
  have blocks : ∀ d : A, auxiliaryLiftFirstWindowBlockEmbedding U hn M P d.val = (pairs d).val :=
    hpair.choose_spec
  let h := (U.sectorEquiv.apply_symm_apply S₀).symm
  let fibers (d : A) : BlockLongSlots d.val.val L ≃ BlockLongSlots (pairs d).val L :=
    blockSlots_castEquiv h d.val.val (pairs d).val (blocks d) L
  exact sigmaForwardWith pairs fibers
    (fun (j : AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L)
      (k : AuxiliaryLiftFirstLongSlots U s₀ t (g.embDomain (I t)) L) =>
        ∀ D : Set OrientedReferenceFace,
          cylOrientedFace (auxiliaryPeriodMap S₀) '' D =
            auxiliaryLiftFirstRetainedSlot j.1.val.val.val j.2.1 j.2.2.val →
          cylOrientedFace (auxiliaryPeriodMap (U.sectorEquiv s₀)) '' D =
            auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val)
    (fun B j D hd =>
      blockSlots_castEquiv_face h B.val.val (pairs B).val (blocks B) L j D hd)

end
end TiltedIsing.Impl.RG
