-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryInteractionMarksCopy
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCost
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryPatternTransport
public import TiltedIsing.Impl.Interface.InterfaceHistoryBudget
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces

/-! # Copying an actual lift-first gas configuration across period maps -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)

private def encodeFaces (F : Finset (U.family.Plaquette (some s))) :
    Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) :=
  (F.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)

private theorem encodeFaces_disjoint {A B : Finset (U.family.Plaquette (some s))}
    (hA : A ⊆ Ref) :
    Disjoint (encodeFaces U s A) (encodeFaces U s B) ↔ Disjoint A B := by
  rw [encodeFaces, encodeFaces, Finset.disjoint_map, Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · exact fun h a ha hb => h (a := ⟨a, hA ha⟩)
      (Finset.mem_subtype.mpr ha) (Finset.mem_subtype.mpr hb)
  · exact fun h a ha hb => h (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)

private theorem encodeFaces_mark (m : AuxiliaryNormalizedMarkLabel U s) :
    encodeFaces U s (auxiliaryNormalizedMarkFootprint U s m) =
      normalizedLabelTiles U s (m.elim (fun r => r.1) id) := by
  have encode (F : Finset ↥Ref) :
      encodeFaces U s (F.image Subtype.val) = F.map (auxiliaryContactReferenceTile U s) := by
    unfold encodeFaces
    congr 1
    ext p
    simp only [Finset.mem_subtype, Finset.mem_image]
    exact ⟨fun ⟨q, hq, h⟩ => (Subtype.ext h : q = p) ▸ hq, fun hp => ⟨p, hp, rfl⟩⟩
  cases m with
  | inl m => exact encode _
  | inr x => exact encode _

private theorem gasFoot_subset (t : ℝ) (o : (auxiliaryLiftFirstNormalizedGasData U s t).Obj) :
    (auxiliaryLiftFirstNormalizedGasData U s t).foot o ⊆ Ref := by
  cases o with
  | inl B => exact auxiliaryLiftFirstExpandedFaces_contact_subset U s B.val
  | inr m => exact auxiliaryNormalizedMarkFootprint_subset U s m.1

private theorem auxiliaryLiftFirstGasPatternTiles_eq_biUnion (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config) :
    auxiliaryLiftFirstGasPatternTiles U s t g =
      g.support.biUnion (fun o => encodeFaces U s ((auxiliaryLiftFirstNormalizedGasData U s t).foot o)) := by
  ext q
  simp only [auxiliaryLiftFirstGasPatternTiles, GasData.pattern, encodeFaces, Finset.mem_map,
    Finset.mem_biUnion, Finset.mem_subtype]
  constructor
  · rintro ⟨p, ⟨o, ho, hp⟩, rfl⟩
    exact ⟨o, ho, p, hp, rfl⟩
  · rintro ⟨o, ho, p, hp, rfl⟩
    exact ⟨p, ⟨o, ho, hp⟩, rfl⟩

/-- Hard-core compatibility of normalized blocks is disjointness of their reference footprints. -/
theorem auxiliaryLiftFirstNormalizedGas_compat_iff_disjoint_footprint (t : ℝ) (B C : AuxiliaryLiftFirstNormalizedBlock S₀) :
    (auxiliaryLiftFirstNormalizedGasData U s t).compat B C ↔
      Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s B) (auxiliaryLiftFirstNormalizedBlockFootprint U s C) := by
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  refine ⟨?_, G.compat_of_disjoint B C⟩
  intro h
  change Disjoint (auxiliaryLiftFirstExpandedFaces B.val) (auxiliaryLiftFirstExpandedFaces C.val) at h
  apply Finset.disjoint_left.mpr
  intro q hB hC
  obtain ⟨f, hf, hqf⟩ := Finset.mem_image.mp hB
  obtain ⟨g, hg, hqg⟩ := Finset.mem_image.mp hC
  have hfg := (auxiliaryBondOrbitEquiv S₀).injective
    ((U.auxiliaryPlaquetteEquiv s).symm.injective (hqf.trans hqg.symm))
  have tag (D : AuxiliaryLiftFirstNormalizedBlock S₀) {r} (hr : r ∈ auxiliaryLiftFirstExpandedFaces D.val) :
      r.2 = true := by
    obtain ⟨f, hf, rfl⟩ := auxiliaryLiftFirstExpandedFaces_subset_reference U s D.val hr
    exact (orientedReferenceFace_positive_of_monotone _
      (auxiliaryReference_isMonotone S₀) f hf).1
  have he : f = g := Prod.ext hfg ((tag B hf).trans (tag C hg).symm)
  exact Finset.disjoint_left.mp h hf (he.symm ▸ hg)

/-- In every containing matching, the actual raw marked configuration
retains all block and label origins, required sets, multiplicities, weights,
costs, raw tiles, and overlap connectivity (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirstGas_config_copy_with_objectTraces (h₃ : AuxiliarySectorVerticalActive S₀)
    (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g) :
    let M₀ := S₀
    let Λ := diagonalLattice M₀.n M₀.Θ₁ M₀.Θ₂
    ∀ (P : TorusPartialMatching Λ)
      (hP : ((quotientHoneycomb Λ).induce P.support).Connected) (root : P.liftSupport)
      (hM : P.ContainedIn M₀.planeMatching),
      (periodicPatternSupport M₀.n M₀.Θ₁ M₀.Θ₂ (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆
        P.support →
      ∀ (N : HoneycombTorusMatching Λ),
      auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles N →
      ∀ (hN : P.ContainedIn (honeycombTorusMatchingEquiv M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N))
        (height : ℤ),
        let N₀ := interfaceMatchingSectorOf M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding N
        let s' := U.sectorEquiv.symm N₀
        let a := height - matchingHeight M₀.planeMatching root.val.1
        let b := height - matchingHeight N₀.planeMatching root.val.1
        let G := auxiliaryLiftFirstNormalizedGasData U s t
        let G' := auxiliaryLiftFirstNormalizedGasData U s' t
        let q : PeriodicTile M₀.n M₀.Θ₁ M₀.Θ₂ ↪
            PeriodicTile (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ :=
          (Equiv.cast (congrArg (fun S : InterfaceMatchingSector => PeriodicTile S.n S.Θ₁ S.Θ₂)
          (U.sectorEquiv.apply_symm_apply N₀).symm)).toEmbedding
        ∃ e : ↥g.support ↪ G'.Obj,
          let g' := (g.subtypeDomain (· ∈ g.support)).embDomain e
          G'.Valid g' ∧ G'.weight g' = G.weight g ∧
            auxiliaryLiftFirstGasPatternTiles U s' t g' = (auxiliaryLiftFirstGasPatternTiles U s t g).map q ∧
            auxiliaryLiftFirstGasCost U s' g' = auxiliaryLiftFirstGasCost U s g ∧
            (IsGroup G.ov g → IsGroup G'.ov g') ∧
            (∀ (B : G.Comp) (hB : Sum.inl B ∈ g.support),
              ∃ B' : AuxiliaryLiftFirstNormalizedBlock N₀,
                let eB := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock
                  (U.sectorEquiv.apply_symm_apply N₀).symm)
                e ⟨Sum.inl B, hB⟩ = Sum.inl (eB B') ∧
                AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
                  (auxiliaryReference M₀) B.val.history.interface B'.val.history.interface) ∧
            (∀ (B' : G'.Comp), Sum.inl B' ∈ g'.support →
              ∃ (B : G.Comp) (hB : Sum.inl B ∈ g.support), e ⟨Sum.inl B, hB⟩ = Sum.inl B') ∧
            (∀ (m : AuxiliaryReferenceMark U s)
              (hm : Sum.inr ⟨Sum.inl m, PUnit.unit⟩ ∈ g.support),
              ∃ x : AuxiliaryWindowReferenceMark U M₀.localEmbedding M₀.matching P root,
                let original : AuxiliaryReferenceMark U (U.sectorEquiv.symm M₀) := ⟨x.1.val, x.2⟩
                let rebase := Equiv.cast (congrArg (AuxiliaryReferenceMark U)
                  (U.sectorEquiv.symm_apply_apply s).symm)
                let y := auxiliaryWindowReferenceMarkEquiv U M₀.localEmbedding M₀.matching N
                  P hP hM hN root height x
                let m' : AuxiliaryReferenceMark U s' := ⟨y.1.val, y.2⟩
                original = rebase m ∧ e ⟨Sum.inr ⟨Sum.inl m, PUnit.unit⟩, hm⟩ =
                  Sum.inr ⟨Sum.inl m', PUnit.unit⟩) ∧
            (∀ (m : U.family.Label (some s)) (J : AuxiliaryLiftFirstNormalizedMarkDecoration U s (.inr m))
              (hm : Sum.inr ⟨Sum.inr m, J⟩ ∈ g.support),
              ∃ x : InterfaceLabelsOverPattern U.family (U.sectorEquiv.symm M₀)
                  (U.projectedCarrier (some (U.sectorEquiv.symm M₀))) P root,
                let rebase := cast (congrArg (fun w => U.family.Label (some w))
                  (U.sectorEquiv.symm_apply_apply s).symm)
                let y := U.labelLift M₀.n M₀.Θ₁ M₀.Θ₂ M₀.localEmbedding
                  M₀.matching N P hP hM hN root height x
                x.val = rebase m ∧
                  ∃ K : AuxiliaryLiftFirstNormalizedMarkDecoration U s' (.inr y.val),
                    e ⟨Sum.inr ⟨Sum.inr m, J⟩, hm⟩ = Sum.inr ⟨Sum.inr y.val, K⟩ ∧
                    ∀ B' : G'.Comp, B' ∈ K.val ↔
                      ∃ (B : G.Comp) (_ : B ∈ J.val) (hB : Sum.inl B ∈ g.support),
                        e ⟨Sum.inl B, hB⟩ = Sum.inl B') := by
  intro M₀ Λ P hP root hM hWin N hTiles hN height N₀ s' a b G G' q
  obtain ⟨block, mark, hblock, hmark⟩ := auxiliaryLiftFirstGas_supportedInteractionMarks_copy_with_labelTrace U s h₃ t g hg
    P hP root hM hWin N hTiles hN height
  obtain ⟨ref, href⟩ := auxiliaryLiftFirstGas_supportedReferenceMarks_copy_with_siteTrace U s t g
    P hP root hM hWin N hN height
  let rebase := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv.apply_symm_apply N₀).symm)
  let block' := block.trans rebase.toEmbedding
  let Marks (w : U.family.Sector) :=
    Σ x : U.family.Label (some w), AuxiliaryLiftFirstNormalizedMarkDecoration U w (.inr x)
  let mkRef (w : U.family.Sector) (m : AuxiliaryReferenceMark U w) :
      (auxiliaryLiftFirstNormalizedGasData U w t).Obj :=
    Sum.inr ⟨Sum.inl m, PUnit.unit⟩
  let mkMark (w : U.family.Sector) (m : Marks w) : (auxiliaryLiftFirstNormalizedGasData U w t).Obj :=
    Sum.inr ⟨Sum.inr m.1, m.2⟩
  let Blocks := {B : G.Comp // Sum.inl B ∈ g.support}
  let Refs := {m : AuxiliaryReferenceMark U s // mkRef s m ∈ g.support}
  let Interactions := {m : Marks s // mkMark s m ∈ g.support}
  let split (w : U.family.Sector) : (auxiliaryLiftFirstNormalizedGasData U w t).Obj ≃
      AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv w) ⊕ (AuxiliaryReferenceMark U w ⊕ Marks w) :=
    { toFun := fun o => match o with
        | .inl B => .inl B
        | .inr ⟨.inl m, _⟩ => .inr (.inl m)
        | .inr ⟨.inr x, J⟩ => .inr (.inr ⟨x, J⟩)
      invFun := fun o => match o with
        | .inl B => .inl B
        | .inr (.inl m) => mkRef w m
        | .inr (.inr m) => mkMark w m
      left_inv := by rintro (B | ⟨m | x, J⟩) <;> rfl
      right_inv := by rintro (B | m | m) <;> rfl }
  let splitSupport : ↥g.support ≃ Blocks ⊕ (Refs ⊕ Interactions) :=
    { toFun := fun a => match a with
        | ⟨.inl B, h⟩ => .inl ⟨B, h⟩
        | ⟨.inr ⟨.inl m, _⟩, h⟩ => .inr (.inl ⟨m, h⟩)
        | ⟨.inr ⟨.inr x, J⟩, h⟩ => .inr (.inr ⟨⟨x, J⟩, h⟩)
      invFun := fun a => match a with
        | .inl B => ⟨.inl B.val, B.property⟩
        | .inr (.inl m) => ⟨mkRef s m.val, m.property⟩
        | .inr (.inr m) => ⟨mkMark s m.val, m.property⟩
      left_inv := by rintro ⟨B | ⟨m | x, J⟩, h⟩ <;> rfl
      right_inv := by rintro (B | m | m) <;> rfl }
  let e : ↥g.support ↪ G'.Obj :=
    splitSupport.toEmbedding.trans
      ((block'.sumMap (ref.sumMap mark)).trans (split s').symm.toEmbedding)
  let g' := (g.subtypeDomain (· ∈ g.support)).embDomain e
  have mem (o : G'.Obj) : o ∈ g'.support ↔ ∃ a : ↥g.support, e a = o := by
    rw [Finsupp.support_embDomain, Finset.mem_map]
    exact ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ =>
      ⟨a, by simpa only [Finsupp.support_subtypeDomain, Finset.mem_subtype] using a.property, h⟩⟩
  have val (a : ↥g.support) : g' (e a) = g a.val := Finsupp.embDomain_apply_self _ _ _
  have excess (B : AuxiliaryLiftFirstNormalizedBlock N₀) (Q : InterfaceMatchingSector) (h : N₀ = Q) :
      (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) B).val.history.excess =
        B.val.history.excess := by subst Q; rfl
  have cost (a : ↥g.support) (l : ℕ) : G'.objWeight (e a) l = G.objWeight a.val l := by
    rcases a with ⟨B | ⟨m | x, J⟩, ho⟩
    · change Real.exp (-t * (block' ⟨B, ho⟩).val.history.excess) ^ l =
        Real.exp (-t * B.val.history.excess) ^ l
      rw [show (block' ⟨B, ho⟩).val.history.excess = (block ⟨B, ho⟩).val.history.excess
        from excess _ _ (U.sectorEquiv.apply_symm_apply N₀).symm, (hblock ⟨B, ho⟩).1]
    · exact (href ⟨m, ho⟩).2.2.1 l
    · exact (hmark ⟨⟨x, J⟩, ho⟩).2.2.2.1 l
  have objectCost (a : ↥g.support) :
      auxiliaryLiftFirstGasObjectCost U s' (e a) = auxiliaryLiftFirstGasObjectCost U s a.val := by
    rcases a with ⟨B | ⟨m | x, J⟩, ho⟩
    · exact (excess _ _ (U.sectorEquiv.apply_symm_apply N₀).symm).trans (hblock ⟨B, ho⟩).1
    · exact congrArg (fun n : ℕ => (n : ℝ)) (href ⟨m, ho⟩).2.1
    · exact congrArg (fun n : ℕ => (n : ℝ)) (hmark ⟨⟨x, J⟩, ho⟩).2.2.1
  let Tile (S : InterfaceMatchingSector) := PeriodicTile S.n S.Θ₁ S.Θ₂
  have castTiles (D : InterfaceMatchingSector) (h : D = N₀)
      (A : Finset (Tile D)) (B : Finset (Tile N₀)) (he : cast (congrArg (fun Q => Finset (Tile Q)) h) A = B) :
      A = B.map (Equiv.cast (congrArg Tile h.symm)).toEmbedding := by
    subst D
    simpa using he
  have foot (a : ↥g.support) :
      encodeFaces U s' (G'.foot (e a)) =
        (encodeFaces U s (G.foot a.val)).map q := by
    rcases a with ⟨B | ⟨m | x, J⟩, ho⟩
    · change encodeFaces U s' (auxiliaryLiftFirstNormalizedBlockFootprint U s' (block' ⟨B, ho⟩)) =
        (encodeFaces U s (auxiliaryLiftFirstNormalizedBlockFootprint U s B)).map q
      apply Finset.coe_injective
      unfold encodeFaces
      rw [← auxiliaryLiftFirstNormalizedBlockFootprint_tiles U s' (block' ⟨B, ho⟩)]
      have hread (D : InterfaceMatchingSector) (h : N₀ = D) (A : AuxiliaryLiftFirstNormalizedBlock N₀)
          (V : Finset (Tile N₀)) (he : @auxiliaryLiftFirstBlockExpandedTiles N₀ A.val = ↑V) :
          @auxiliaryLiftFirstBlockExpandedTiles D (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) A).val =
            ↑(V.map (Equiv.cast (congrArg Tile h)).toEmbedding) := by
        subst D
        simpa using he
      exact hread _ (U.sectorEquiv.apply_symm_apply N₀).symm _ _ ((hblock ⟨B, ho⟩).2.1.symm.trans
        (auxiliaryLiftFirstNormalizedBlockFootprint_tiles U s B))
    · change encodeFaces U s' (auxiliaryNormalizedMarkFootprint U s' (.inl (ref ⟨m, ho⟩))) = _
      change _ = (encodeFaces U s (auxiliaryNormalizedMarkFootprint U s (.inl m))).map q
      rw [encodeFaces_mark, encodeFaces_mark]
      exact castTiles _ (U.sectorEquiv.apply_symm_apply N₀) _ _ (href ⟨m, ho⟩).1
    · change encodeFaces U s' (auxiliaryNormalizedMarkFootprint U s' (.inr (mark ⟨⟨x, J⟩, ho⟩).1)) = _
      change _ = (encodeFaces U s (auxiliaryNormalizedMarkFootprint U s (.inr x))).map q
      rw [encodeFaces_mark, encodeFaces_mark]
      exact castTiles _ (U.sectorEquiv.apply_symm_apply N₀) _ _ (hmark ⟨⟨x, J⟩, ho⟩).2.1
  have ov (a b : ↥g.support) : G'.ov (e a) (e b) ↔ G.ov a.val b.val := by
    unfold GasData.ov
    rw [← encodeFaces_disjoint U s' (gasFoot_subset U s' t _),
      ← encodeFaces_disjoint U s (gasFoot_subset U s t _), foot a, foot b]
    exact not_congr (Finset.disjoint_map q)
  have hValid : G'.Valid g' := by
    refine ⟨?_, ?_, ?_⟩
    · intro B
      by_cases hB : Sum.inl B ∈ g'.support
      · obtain ⟨⟨A | m, ha⟩, he⟩ := (mem _).mp hB
        · rw [← he, val]
          exact hg.1 A
        · rcases m with ⟨x | x, J⟩ <;> cases he
      · rw [Finsupp.notMem_support_iff.mp hB]
        exact Nat.zero_le _
    · intro B C hb hc hne
      obtain ⟨⟨A | m, ha⟩, he⟩ := (mem _).mp (Finsupp.mem_support_iff.mpr hb)
      · obtain ⟨⟨D | m, hd⟩, hf⟩ := (mem _).mp (Finsupp.mem_support_iff.mpr hc)
        · have had : A ≠ D := by
            intro ht
            exact hne (Sum.inl.inj (he.symm.trans ((congrArg e (Subtype.ext (congrArg Sum.inl ht))).trans hf)))
          apply G'.compat_of_disjoint
          have hs := (auxiliaryLiftFirstNormalizedGas_compat_iff_disjoint_footprint U s t A D).mp
            (hg.2.1 A D (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hd) had)
          exact not_not.mp (fun h => ((ov ⟨_, ha⟩ ⟨_, hd⟩).mp (by rwa [he, hf])) hs)
        · rcases m with ⟨x | x, J⟩ <;> cases hf
      · rcases m with ⟨x | x, J⟩ <;> cases he
    · intro m hm B hB
      obtain ⟨⟨A | ⟨r | x, J⟩, ha⟩, he⟩ := (mem _).mp (Finsupp.mem_support_iff.mpr hm)
      · cases he
      · change mkRef s' (ref ⟨r, ha⟩) = Sum.inr m at he
        cases he
        exact (Finset.notMem_empty _ hB).elim
      · change mkMark s' (mark ⟨⟨x, J⟩, ha⟩) = Sum.inr m at he
        cases he
        change B ∈ (mark ⟨⟨x, J⟩, ha⟩).2.val at hB
        rw [(hmark ⟨⟨x, J⟩, ha⟩).1] at hB
        obtain ⟨A, _, rfl⟩ := Finset.mem_map.mp hB
        exact Finsupp.mem_support_iff.mp ((mem _).mpr ⟨⟨Sum.inl A.val, A.property⟩, rfl⟩)
  refine ⟨e, hValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [GasData.weight, GasData.weight, ite_eq_left hValid, ite_eq_left hg, Finsupp.prod_embDomain]
    rw [← Finsupp.prod_subtypeDomain_index (fun o ho => ho : ∀ o ∈ g.support, o ∈ g.support)]
    exact Finset.prod_congr rfl fun o _ => cost o _
  · rw [auxiliaryLiftFirstGasPatternTiles_eq_biUnion, auxiliaryLiftFirstGasPatternTiles_eq_biUnion,
      Finsupp.support_embDomain]
    ext tile
    constructor
    · intro ht
      obtain ⟨_, ho, ht⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨o, _, rfl⟩ := Finset.mem_map.mp ho
      have he := foot o
      rw [he] at ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
      exact Finset.mem_map_of_mem _ (Finset.mem_biUnion.mpr ⟨o.val, o.property, hv⟩)
    · intro ht
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
      obtain ⟨o, ho, hv⟩ := Finset.mem_biUnion.mp hv
      let a : ↥g.support := ⟨o, ho⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨e a, Finset.mem_map_of_mem _ (by
        simpa only [Finsupp.support_subtypeDomain, Finset.mem_subtype] using ho), ?_⟩
      show q v ∈ encodeFaces U s' (G'.foot (e a))
      rw [foot a]
      exact Finset.mem_map_of_mem _ hv
  · unfold auxiliaryLiftFirstGasCost
    rw [Finsupp.support_embDomain, Finset.sum_map]
    change (g.subtypeDomain (· ∈ g.support)).sum
      (fun a _ => (g' (e a) : ℝ) * auxiliaryLiftFirstGasObjectCost U s' (e a)) = _
    simp_rw [val, objectCost]
    exact Finsupp.sum_subtypeDomain_index (v := g)
      (h := fun o n => (n : ℝ) * auxiliaryLiftFirstGasObjectCost U s o) (fun _ ho => ho)
  · intro hgroup
    refine ⟨fun hz => hgroup.1 ((Finsupp.subtypeDomain_eq_zero_iff fun _ ho => ho).mp
      (Finsupp.embDomain_eq_zero.mp hz)), ?_⟩
    intro a ha b hb
    obtain ⟨a, rfl⟩ := (mem _).mp ha
    obtain ⟨b, rfl⟩ := (mem _).mp hb
    have path (j k : G.Obj) (h : Relation.ReflTransGen (SuppRel G.ov g) j k)
        (hj : j ∈ g.support) (hk : k ∈ g.support) :
        Relation.ReflTransGen (SuppRel G'.ov g' ) (e ⟨j, hj⟩) (e ⟨k, hk⟩) := by
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        exact ih hstep.1 |>.tail
          ⟨(mem _).mpr ⟨⟨_, hstep.1⟩, rfl⟩, (mem _).mpr ⟨⟨_, hk⟩, rfl⟩,
            (ov ⟨_, hstep.1⟩ ⟨_, hk⟩).mpr hstep.2.2⟩
    exact path _ _ (hgroup.2 _ a.property _ b.property) a.property b.property
  · intro B hB
    exact ⟨block ⟨B, hB⟩, rfl, (hblock ⟨B, hB⟩).2.2⟩
  · intro B' hB'
    obtain ⟨⟨B | ⟨m | x, J⟩, hB⟩, he⟩ := (mem _).mp hB'
    · exact ⟨B, hB, he⟩
    · cases he
    · cases he
  · intro m hm
    obtain ⟨x, hsrc, hdst⟩ := (href ⟨m, hm⟩).2.2.2
    refine ⟨x, hsrc, ?_⟩
    change mkRef s' (ref ⟨m, hm⟩) = _
    rw [hdst]
  · intro m J hm
    let a : Interactions := ⟨⟨m, J⟩, hm⟩
    obtain ⟨x, hsrc, hdst⟩ := (hmark a).2.2.2.2
    refine ⟨x, hsrc, ?_⟩
    have spec (b : Marks s') :
        (∀ B' : G'.Comp, B' ∈ b.2.val ↔
          ∃ (B : G.Comp) (_ : B ∈ J.val) (hB : Sum.inl B ∈ g.support),
            e ⟨Sum.inl B, hB⟩ = Sum.inl B') →
        ∀ y : U.family.Label (some s'), b.1 = y →
          ∃ K : AuxiliaryLiftFirstNormalizedMarkDecoration U s' (.inr y),
            mkMark s' b = Sum.inr ⟨Sum.inr y, K⟩ ∧
            ∀ B' : G'.Comp, B' ∈ K.val ↔
              ∃ (B : G.Comp) (_ : B ∈ J.val) (hB : Sum.inl B ∈ g.support),
                e ⟨Sum.inl B, hB⟩ = Sum.inl B' := by
      intro hb y hy
      subst y
      exact ⟨b.2, rfl, hb⟩
    apply spec (mark a) _ _ hdst
    intro B'
    rw [(hmark a).1]
    constructor
    · intro hB'
      obtain ⟨B, hB, he⟩ := Finset.mem_map.mp hB'
      exact ⟨B.val, Finset.mem_subtype.mp hB, B.property, congrArg Sum.inl he⟩
    · rintro ⟨B, hJ, hB, he⟩
      exact Finset.mem_map.mpr ⟨⟨B, hB⟩, Finset.mem_subtype.mpr hJ, Sum.inl.inj he⟩

end
end TiltedIsing.Impl.RG
