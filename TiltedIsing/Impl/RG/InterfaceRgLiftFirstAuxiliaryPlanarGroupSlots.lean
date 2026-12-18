-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarLongSlotEquiv
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarConfigEquiv

/-! # Long slots of the concrete marked window configuration -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private def supportedBlocksEquiv {A B X Y : Type} (e : A ≃ B) (f : X ≃ Y)
    (g : A ⊕ X →₀ ℕ) :
    ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn) ≃
      ↥((Finsupp.equivMapDomain (e.sumCongr f) g).support.preimage Sum.inl Sum.inl_injective.injOn) :=
  e.subtypeEquiv fun a => by
    simp only [Finset.mem_preimage, Finsupp.mem_support_iff, Finsupp.equivMapDomain_apply,
      Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]

private theorem sigmaReverseWith {A B : Type} (e : A ≃ B)
    {D : A → Type} {E : B → Type} (f : ∀ a, E (e a) ≃ D a)
    (p : (Σ b, E b) → (Σ a, D a) → Prop)
    (hp : ∀ a u, p ⟨e a, u⟩ ⟨a, f a u⟩) :
    ∃ R : (Σ b, E b) ≃ (Σ a, D a), ∀ x, p x (R x) := by
  let J := Equiv.sigmaCongrLeft (β := E) e
  let K := Equiv.sigmaCongrRight f
  refine ⟨J.symm.trans K, fun x => ?_⟩
  obtain ⟨⟨a, u⟩, rfl⟩ := J.surjective x
  change p (J ⟨a, u⟩) (K (J.symm (J ⟨a, u⟩)))
  rw [J.symm_apply_apply]
  exact hp a u

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm S₀
local notation "G" => auxiliaryLiftFirstTorusWindowGas U hn M P root
local notation "H" => auxiliaryLiftFirstPlanarWindowGas U φ T

/-- The native cylindrical indices of the rows of the restricted gas.
The sector coordinates are the actual coordinates of the matching. -/
abbrev AuxiliaryLiftFirstTorusWindowLongSlots (t : ℝ) (g : (G t).Config) (L : ℕ) :=
  Σ B : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn),
    Σ d : AuxiliaryLiftFirstRawOwner B.val.val.val,
      {j : AuxiliaryOldOwnerSlot B.val.val.val d //
        L ≤ (auxiliaryLiftFirstRetainedSlot B.val.val.val d j).ncard}

private theorem windowLongSlots_of_reindex (t : ℝ)
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀)
    (e : (G t).Comp ≃ (H t).Comp)
    (he : ∀ B, AuxiliaryLiftFirstPlanarHistorySupport B.val.val (P.liftComponent root) (e B).val.val)
    (m : Sigma (G t).Mk ≃ Sigma (H t).Mk)
    (g : (G t).Config) (L : ℕ) (hL : 0 < L) :
    let g' := Finsupp.equivMapDomain (e.sumCongr m) g
    ∃ F : AuxiliaryLiftFirstPlanarLongSlots U T t g' L ≃
        AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L,
      ∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
        let k := F j
        cylOrientedFace (auxiliaryPeriodMap S₀) '' D =
          auxiliaryLiftFirstRetainedSlot k.1.val.val.val k.2.1 k.2.2.val ∧
        ∀ f ∈ D, IsWBond (P.liftComponent root) f.1 := by
  intro g'
  let pairs := supportedBlocksEquiv e m g
  have owners (B : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)) :=
    auxiliaryLiftFirst_planarHistory_retainedLongSlots B.val.val.val active P hP hM root ht B.val.property
      hφ (pairs B).val.val.val (he B.val)
      (fun C => hT ▸ (e B.val).property C) L hL
  choose owner slot read using owners
  let fibers (B : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)) :
      (Σ a : AuxiliaryLiftFirstPlanarOwner (pairs B).val.val.val,
        AuxiliaryLiftFirstPlanarOwnerLongSlots (pairs B).val.val.val a L) ≃
      (Σ a : AuxiliaryLiftFirstRawOwner B.val.val.val,
        {j : AuxiliaryOldOwnerSlot B.val.val.val a //
          L ≤ (auxiliaryLiftFirstRetainedSlot B.val.val.val a j).ncard}) :=
    Equiv.sigmaCongr (owner B) (slot B)
  exact sigmaReverseWith pairs fibers
    (fun (j : AuxiliaryLiftFirstPlanarLongSlots U T t g' L)
        (k : AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L) =>
      let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
      cylOrientedFace (auxiliaryPeriodMap S₀) '' D =
        auxiliaryLiftFirstRetainedSlot k.1.val.val.val k.2.1 k.2.2.val ∧
      ∀ f ∈ D, IsWBond (P.liftComponent root) f.1)
    (fun B j => read B j.1 j.2)

-- Statement (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- For the actual marked window term, the same object equivalence that
-- reindexes validity and signed weight preserves all supported block
-- owners and all their long slots, including coinciding row occurrences.
theorem auxiliaryLiftFirst_planarWindowGas_configs_withLongSlotsAndCost
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    ∃ (E : (G t).Obj ≃ (H t).Obj),
      (∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) =
        auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).foot o)) ∧
      ∀ g : (G t).Config,
        let g' := Finsupp.equivMapDomain E g
        ((H t).Valid g' ↔ (G t).Valid g) ∧
        (H t).weight g' = (G t).weight g ∧
        (IsGroup (H t).ov g' ↔ IsGroup (G t).ov g) ∧
        auxiliaryLiftFirstPlanarGasCost U φ T g' = auxiliaryLiftFirstGasCost U s₀
          (g.embDomain (auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t)) ∧
        ∀ (L : ℕ), 0 < L →
          ∃ F : AuxiliaryLiftFirstPlanarLongSlots U T t g' L ≃
              AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L,
            ∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
              let k := F j
              cylOrientedFace (auxiliaryPeriodMap S₀) '' D =
                auxiliaryLiftFirstRetainedSlot k.1.val.val.val k.2.1 k.2.2.val ∧
              ∀ f ∈ D, IsWBond (P.liftComponent root) f.1 := by
  obtain ⟨e, he, ℓ, d, hf, hg⟩ :=
    auxiliaryLiftFirst_planarWindowGas_configs_withCost U hn M P hP hM root ht φ T hT hTiles hmatch hinj hφ active t
  let E : (G t).Obj ≃ (H t).Obj := e.sumCongr (Equiv.sigmaCongr ℓ d)
  refine ⟨E, hf, fun g => ?_⟩
  let g' := Finsupp.equivMapDomain E g
  obtain ⟨hv, hw, hgroup, cost⟩ := hg g
  refine ⟨hv, hw, hgroup, cost, fun L hL => ?_⟩
  exact windowLongSlots_of_reindex U hn M P root φ T t hP hM ht hT hφ active
    e he (Equiv.sigmaCongr ℓ d) g L hL

-- Statement (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- For the actual marked window term, the same object equivalence that
-- reindexes validity and signed weight preserves all supported block
-- owners and all their long slots, including coinciding row occurrences.
theorem auxiliaryLiftFirst_planarWindowGas_configs_with_longSlots
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hTiles : (T : Set _) ⊆ φ.tiling)
    (hmatch : T.image (projectPeriodicTile n a b) ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn (projectPeriodicTile n a b) (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (active : AuxiliarySectorVerticalActive S₀) (t : ℝ) :
    ∃ (E : (G t).Obj ≃ (H t).Obj),
      (∀ o, ((H t).foot (E o)).image (projectPeriodicTile n a b) =
        auxiliaryLiftFirstTorusWindowFaceTiles U hn M ((G t).foot o)) ∧
      ∀ g : (G t).Config,
        let g' := Finsupp.equivMapDomain E g
        ((H t).Valid g' ↔ (G t).Valid g) ∧
        (H t).weight g' = (G t).weight g ∧
        (IsGroup (H t).ov g' ↔ IsGroup (G t).ov g) ∧
        ∀ (L : ℕ), 0 < L →
          ∃ F : AuxiliaryLiftFirstPlanarLongSlots U T t g' L ≃
              AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L,
            ∀ j, let D := auxiliaryLiftFirstPlanarRetainedSlot j.1.val.val.val j.2.1 j.2.2.val
              let k := F j
              cylOrientedFace (auxiliaryPeriodMap S₀) '' D =
                auxiliaryLiftFirstRetainedSlot k.1.val.val.val k.2.1 k.2.2.val ∧
              ∀ f ∈ D, IsWBond (P.liftComponent root) f.1 := by
  have he := auxiliaryLiftFirst_planarWindowGas_configs_withLongSlotsAndCost U hn M P root φ T
    hP hM ht hT hTiles hmatch hinj hφ active t
  refine ⟨he.choose, he.choose_spec.1, fun g => ?_⟩
  have h := he.choose_spec.2 g
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

end
end TiltedIsing.Impl.RG
