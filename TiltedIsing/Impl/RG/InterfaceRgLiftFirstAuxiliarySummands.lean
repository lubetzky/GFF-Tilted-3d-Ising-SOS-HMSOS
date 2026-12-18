-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryEnlargedInjective
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-! # Copying one final overlap group of the revised auxiliary gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

private theorem transportSummand {A B P Q : Type} [DecidableEq A] [DecidableEq B]
    [DecidableEq P] [DecidableEq Q] (p : P ↪ Q)
    (base window : A → Finset P) (base' window' : B → Finset Q)
    (F : Finset A) (e : ↥F ↪ B) (hf : IsSummand base window F)
    (hb : ∀ a, base' (e a) = (base a.val).map p)
    (hw : ∀ a, window' (e a) = (window a.val).map p) :
    IsSummand base' window' (F.attach.map e) ∧
      Sos.EnlargedGas.mixedFamilyPattern window' (F.attach.map e) = (Sos.EnlargedGas.mixedFamilyPattern window F).map p := by
  have mem (b : B) : b ∈ F.attach.map e ↔ ∃ a : ↥F, e a = b := by
    simp only [Finset.mem_map, Finset.mem_attach, true_and]
  let f (a : ↥F) : ↥(F.attach.map e) := ⟨e a, (mem _).mpr ⟨a, rfl⟩⟩
  have hf' : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := (mem b.val).mp b.property
    exact ⟨a, Subtype.ext ha⟩
  refine ⟨⟨(Finset.attach_nonempty_iff.mpr hf.1).map, ?_, ?_⟩, ?_⟩
  · intro a ha b hb' hab
    obtain ⟨u, rfl⟩ := (mem a).mp ha
    obtain ⟨v, rfl⟩ := (mem b).mp hb'
    rw [hb, hb, Finset.disjoint_map]
    exact hf.2.1 u.property v.property
      (fun he => hab (congrArg e (Subtype.ext he)))
  · let copy : (overlapGraph window).induce (F : Set A) →g
        (overlapGraph window').induce (F.attach.map e : Set B) :=
      { toFun := f
        map_rel' := by
          intro a b hab
          change a.val ≠ b.val ∧ ¬ Disjoint (window a.val) (window b.val) at hab
          change e a ≠ e b ∧ ¬ Disjoint (window' (e a)) (window' (e b))
          rw [hw, hw, Finset.disjoint_map]
          exact ⟨fun he => hab.1 (congrArg Subtype.val (e.injective he)), hab.2⟩ }
    exact hf.2.2.map copy hf'
  · ext q
    simp only [Sos.EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨a, _, rfl⟩, ha⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hw a ▸ ha)
      exact ⟨v, ⟨a.val, a.property, hv⟩, rfl⟩
    · rintro ⟨v, ⟨a, ha, hv⟩, rfl⟩
      exact ⟨e ⟨a, ha⟩, ⟨⟨a, ha⟩, Finset.mem_attach F ⟨a, ha⟩, rfl⟩,
        (hw ⟨a, ha⟩).symm ▸ Finset.mem_map_of_mem p hv⟩

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "M" => U.sectorEquiv s
local notation "Tiles" => PeriodicTile (InterfaceMatchingSector.n M)
  (InterfaceMatchingSector.Θ₁ M) (InterfaceMatchingSector.Θ₂ M)

/-- One final overlap group of valid configurations with exact enlarged tile
pattern. Invalid raw configurations have zero weight in the contact sum. -/
abbrev AuxiliaryLiftFirstTileSummand (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset Tiles) :=
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let A := {g : {c : G.Config // IsGroup G.ov c} // G.Valid g.val}
  SummandFiber (fun a : A => auxiliaryLiftFirstGasPatternTiles U s t a.val.val)
    (fun a : A => auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR a.val.val) P

/-- Signed weight of a single final overlap group. -/
def auxiliaryLiftFirstTileSummandWeight (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R) (P : Finset Tiles)
    (F : AuxiliaryLiftFirstTileSummand U s t β L hL R hR P) : ℝ :=
  ∏ a ∈ F.val, (auxiliaryLiftFirstNormalizedGasData U s t).weight a.val.val

-- Statement ( clarification (b), Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). Each term is
-- one final overlap-connected group with exact enlarged tile pattern P.
-- Its whole finite family of raw groups copies injectively. Multiplicity
-- and signed weight stay in the raw configurations carried by the family.
/-- Copy a single final overlap group to any other containing auxiliary
matching, preserving its exact enlarged tile pattern and signed weight. -/
theorem auxiliaryLiftFirstTileSummand_embedding
    (h₃ : AuxiliarySectorVerticalActive M) (t β : ℝ) (L : ℕ) (hL : 2 ≤ L)
    (R : ℝ) (hR : 2 ≤ R)
    (N : HoneycombTorusMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (P : Finset Tiles) (hM : P ⊆ canonicalMatchingTiles (M).matching)
    (hN : P ⊆ canonicalMatchingTiles N)
    (hc : ((honeycombTorus (M).n (M).Θ₁ (M).Θ₂).induce
      (periodicPatternSupport (M).n (M).Θ₁ (M).Θ₂ P : Set _)).Connected) :
    let N₀ := interfaceMatchingSectorOf (M).n (M).Θ₁ (M).Θ₂ (M).localEmbedding N
    let s' := U.sectorEquiv.symm N₀
    let p := (Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply N₀).symm)).toEmbedding
    ∃ f : AuxiliaryLiftFirstTileSummand U s t β L hL R hR P ↪
          AuxiliaryLiftFirstTileSummand U s' t β L hL R hR (P.map p),
      ∀ B, auxiliaryLiftFirstTileSummandWeight U s' t β L hL R hR (P.map p) (f B) =
        auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR P B := by
  intro N₀ s' p
  obtain ⟨copy, hcopy⟩ := auxiliaryLiftFirstGas_enlargedConfig_embedding U s h₃ t β L hL R hR N P hM hN hc
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let G' := auxiliaryLiftFirstNormalizedGasData U s' t
  let A := {g : {c : G.Config // IsGroup G.ov c} // G.Valid g.val}
  let A' := {g : {c : G'.Config // IsGroup G'.ov c} // G'.Valid g.val}
  let base (a : A) := auxiliaryLiftFirstGasPatternTiles U s t a.val.val
  let base' (a : A') := auxiliaryLiftFirstGasPatternTiles U s' t a.val.val
  let window (a : A) := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR a.val.val
  let window' (a : A') := auxiliaryLiftFirstEnlargedTiles U s' t β L hL R hR a.val.val
  let Fs := AuxiliaryLiftFirstTileSummand U s t β L hL R hR P
  let Fs' := AuxiliaryLiftFirstTileSummand U s' t β L hL R hR (P.map p)
  have subset (B : Fs) (a : ↥B.val) : window a.val ⊆ P := by
    intro x hx
    exact B.property.2 ▸ Finset.mem_biUnion.mpr ⟨a.val, a.property, hx⟩
  let d (B : Fs) (a : ↥B.val) : {g : G.Config // G.Valid g ∧
      auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR g ⊆ P} := ⟨a.val.val.val, a.val.property, subset B a⟩
  let write (B : Fs) (a : ↥B.val) : A' :=
    ⟨⟨copy (d B a), (hcopy (d B a)).2.2.2.2.1 a.val.val.property⟩, (hcopy (d B a)).1⟩
  have reflect (B C : Fs) (a : ↥B.val) (b : ↥C.val) (h : write B a = write C b) :
      a.val = b.val := by
    have he : d B a = d C b := copy.injective (congrArg (fun v : A' => v.val.val) h)
    have hval : (d B a).val = (d C b).val := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext hval)
  let emb (B : Fs) : ↥B.val ↪ A' :=
    ⟨write B, fun a b h => Subtype.ext (reflect B B a b h)⟩
  let transport (B : Fs) : Fs' := by
    obtain ⟨hvalid, hp⟩ := transportSummand p base window base' window' B.val (emb B)
      B.property.1 (fun a => (hcopy (d B a)).2.2.1) (fun a => (hcopy (d B a)).2.2.2.2.2)
    exact ⟨B.val.attach.map (emb B), hvalid, hp.trans (congrArg (Finset.map p) B.property.2)⟩
  have reflectMem (B C : Fs) (he : transport B = transport C) {a : A} (ha : a ∈ B.val) :
      a ∈ C.val := by
    have hm : write B ⟨a, ha⟩ ∈ (transport B).val :=
      Finset.mem_map_of_mem (emb B) (Finset.mem_attach _ _)
    rw [he] at hm
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hm
    have he' : b.val = a := reflect C B b ⟨a, ha⟩ hb
    exact he' ▸ b.property
  refine ⟨⟨transport, fun B C he => Subtype.ext (Finset.Subset.antisymm
    (fun _ ha => reflectMem B C he ha) (fun _ ha => reflectMem C B he.symm ha))⟩, ?_⟩
  intro B
  change (∏ a ∈ B.val.attach.map (emb B), G'.weight a.val.val) = ∏ a ∈ B.val, G.weight a.val.val
  rw [Finset.prod_map, ← Finset.prod_attach B.val (fun a => G.weight a.val.val)]
  exact Finset.prod_congr rfl (fun a _ => (hcopy (d B a)).2.1)

private abbrev TileOf (S : InterfaceMatchingSector) := PeriodicTile S.n S.Θ₁ S.Θ₂

private abbrev tileCast {A B : InterfaceMatchingSector} (h : A = B) :
    TileOf A ↪ TileOf B :=
  (Equiv.cast (congrArg TileOf h)).toEmbedding

private theorem summand_embedding_rebase
    (A : InterfaceMatchingSector) (hA : U.sectorEquiv s = A)
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (N : HoneycombTorusMatching (diagonalLattice A.n A.Θ₁ A.Θ₂))
    (P : Finset (TileOf A)) (hM : P ⊆ canonicalMatchingTiles A.matching)
    (hN : P ⊆ canonicalMatchingTiles N)
    (hc : ((honeycombTorus A.n A.Θ₁ A.Θ₂).induce
      (periodicPatternSupport A.n A.Θ₁ A.Θ₂ P : Set _)).Connected) :
    let N₀ := interfaceMatchingSectorOf A.n A.Θ₁ A.Θ₂ A.localEmbedding N
    let s' := U.sectorEquiv.symm N₀
    let P₁ := P.map (tileCast hA.symm)
    let P₂ := P.map (tileCast (U.sectorEquiv.apply_symm_apply N₀).symm)
    ∃ f : AuxiliaryLiftFirstTileSummand U s t β L hL R hR P₁ ↪
          AuxiliaryLiftFirstTileSummand U s' t β L hL R hR P₂,
      ∀ B, auxiliaryLiftFirstTileSummandWeight U s' t β L hL R hR P₂ (f B) =
        auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR P₁ B := by
  subst A
  have hP : P.map (tileCast (rfl : U.sectorEquiv s = U.sectorEquiv s)) = P :=
    Finset.map_refl
  dsimp only
  rw [hP]
  exact auxiliaryLiftFirstTileSummand_embedding U s h₃ t β L hL R hR N P hM hN hc

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). M and N
-- contain the same connected diagonal-torus tile pattern. N₃ is positive
-- on both references. For one final group at the exact pattern, the
-- conclusion reindexes the full signed weight before summing it.
/-- Valid exact-pattern summands on two active containing matchings have
a weight-preserving equivalence, for arbitrary matching period maps. -/
theorem auxiliaryLiftFirstTileSummand_equiv_of_active
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M₁ M₂ : HoneycombTorusMatching (diagonalLattice n a b))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n a b))
    (h₁ : P ⊆ canonicalMatchingTiles M₁) (h₂ : P ⊆ canonicalMatchingTiles M₂)
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b P : Set _)).Connected) :
    let S₁ := interfaceMatchingSectorOf n a b hn M₁
    let S₂ := interfaceMatchingSectorOf n a b hn M₂
    let s₁ := U.sectorEquiv.symm S₁
    let s₂ := U.sectorEquiv.symm S₂
    let P₁ := P.map ((Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply S₁).symm)).toEmbedding)
    let P₂ := P.map ((Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply S₂).symm)).toEmbedding)
    AuxiliarySectorVerticalActive (U.sectorEquiv s₁) →
    AuxiliarySectorVerticalActive (U.sectorEquiv s₂) →
    ∃ e : AuxiliaryLiftFirstTileSummand U s₁ t β L hL R hR P₁ ≃
          AuxiliaryLiftFirstTileSummand U s₂ t β L hL R hR P₂,
      ∀ B, auxiliaryLiftFirstTileSummandWeight U s₂ t β L hL R hR P₂ (e B) =
        auxiliaryLiftFirstTileSummandWeight U s₁ t β L hL R hR P₁ B := by
  intro S₁ S₂ s₁ s₂ P₁ P₂ active₁ active₂
  obtain ⟨f, hf⟩ := summand_embedding_rebase U s₁ S₁ (U.sectorEquiv.apply_symm_apply S₁)
    active₁ t β L hL R hR M₂ P h₁ h₂ hc
  obtain ⟨g, hg⟩ := summand_embedding_rebase U s₂ S₂ (U.sectorEquiv.apply_symm_apply S₂)
    active₂ t β L hL R hR M₁ P h₂ h₁ hc
  let w₁ := auxiliaryLiftFirstTileSummandWeight U s₁ t β L hL R hR P₁
  let w₂ := auxiliaryLiftFirstTileSummandWeight U s₂ t β L hL R hR P₂
  obtain ⟨j, hj, hw⟩ := Function.Embedding.schroeder_bernstein_of_rel f.injective g.injective
    (fun a b => w₂ b = w₁ a) hf (fun b => (hg b).symm)
  exact ⟨Equiv.ofBijective j hj, hw⟩

/-- The active-sector equivalence reindexes the signed and absolute exact
pattern sums. -/
theorem auxiliaryLiftFirstTileSummand_sums_eq_of_active
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M₁ M₂ : HoneycombTorusMatching (diagonalLattice n a b))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (P : Finset (PeriodicTile n a b))
    (h₁ : P ⊆ canonicalMatchingTiles M₁) (h₂ : P ⊆ canonicalMatchingTiles M₂)
    (hc : ((honeycombTorus n a b).induce (periodicPatternSupport n a b P : Set _)).Connected) :
    let S₁ := interfaceMatchingSectorOf n a b hn M₁
    let S₂ := interfaceMatchingSectorOf n a b hn M₂
    let s₁ := U.sectorEquiv.symm S₁
    let s₂ := U.sectorEquiv.symm S₂
    let P₁ := P.map ((Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply S₁).symm)).toEmbedding)
    let P₂ := P.map ((Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply S₂).symm)).toEmbedding)
    AuxiliarySectorVerticalActive (U.sectorEquiv s₁) →
    AuxiliarySectorVerticalActive (U.sectorEquiv s₂) →
    let w₁ := auxiliaryLiftFirstTileSummandWeight U s₁ t β L hL R hR P₁
    let w₂ := auxiliaryLiftFirstTileSummandWeight U s₂ t β L hL R hR P₂
    (∑' B, w₁ B) = (∑' B, w₂ B) ∧ (∑' B, |w₁ B|) = (∑' B, |w₂ B|) := by
  intro S₁ S₂ s₁ s₂ P₁ P₂ active₁ active₂ w₁ w₂
  obtain ⟨e, he⟩ := auxiliaryLiftFirstTileSummand_equiv_of_active U hn M₁ M₂ t β L hL R hR P h₁ h₂ hc
    active₁ active₂
  exact ⟨(tsum_congr fun B => (he B).symm).trans (e.tsum_eq w₂),
    (tsum_congr fun B => congrArg abs (he B).symm).trans (e.tsum_eq (fun B => |w₂ B|))⟩

end
end TiltedIsing.Impl.RG
