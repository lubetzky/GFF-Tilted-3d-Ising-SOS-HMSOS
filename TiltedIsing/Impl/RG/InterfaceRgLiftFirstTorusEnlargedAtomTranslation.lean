-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusAmbientSlotTiles
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusEnlargementTranslation
import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowConfigurations

/-! # Translation of complete enlarged atoms of a lift-first torus window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
local notation "Λ" => diagonalLattice n a b

local instance tileEq (n a b : ℕ+) : DecidableEq (PeriodicTile n a b) := Classical.decEq _

/-- Translate the native tile readout of contact faces under the actual matching shift. -/
theorem auxiliaryLiftFirst_referenceTiles_translate_of_contactImage
    (hn : 3 ≤ (n : ℕ)) (v : HexCoord) (M : HoneycombTorusMatching Λ) (u : Cube)
    (hu : diagProj u = sortingTranslation v)
    (href : physicalInterfaceCubeTranslate u (auxiliaryReference (interfaceMatchingSectorOf n a b hn M)) =
      auxiliaryReference (interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching v M))) :
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching v M)
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    ∀ (hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice)
      (P : Finset (U.family.Plaquette (some s))) (Q : Finset (U.family.Plaquette (some s'))),
      Q = P.map (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding →
      let I := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
      let I' := interfacePerturbedContactFaces U s' (auxiliaryReference (U.sectorEquiv s'))
      let p := (auxiliaryContactReferenceTile U s).trans
        (auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply S)).toEmbedding
      let q := (auxiliaryContactReferenceTile U s').trans
        (auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply S')).toEmbedding
      (Q.subtype (· ∈ I')).map q = canonicalPatternTranslation v ((P.subtype (· ∈ I)).map p) := by
  intro S S' s s' hp P Q hPQ I I' p q
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  let e := canonicalTileTranslation n a b v
  have href' : physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)) =
      auxiliaryReference (U.sectorEquiv s') := by
    rw [U.sectorEquiv.apply_symm_apply S, U.sectorEquiv.apply_symm_apply S']
    exact href
  have hfin : (auxiliaryInterfacePlaquettes (U.sectorEquiv s')
      (physicalInterfaceCubeTranslate u (auxiliaryReference (U.sectorEquiv s)))).Finite := by
    rw [href']
    exact auxiliaryReference_plaquettes_finite _
  have hI := auxiliaryLiftFirst_contactFaces_translate U s s' hp u _
    (auxiliaryReference_plaquettes_finite _) hfin
  rw [href'] at hI
  have hI' : I' = I.map f.toEmbedding := hI
  let ff : ↥I ≃ ↥I' := f.subtypeEquiv (fun a => by
    rw [hI', Finset.mem_map_equiv, Equiv.symm_apply_apply])
  have read (a : ↥I) : q (ff a) = e (p a) :=
    auxiliaryLiftFirst_referenceTile_translate U hn v M u hu href hp a (ff a) rfl
  have mem (a : ↥I) : ff a ∈ Q.subtype (· ∈ I') ↔ a ∈ P.subtype (· ∈ I) := by
    simp only [Finset.mem_subtype]
    change f a.val ∈ Q ↔ a.val ∈ P
    have hQ : Q = P.map f.toEmbedding := hPQ
    rw [hQ, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  change (Q.subtype (· ∈ I')).map q = ((P.subtype (· ∈ I)).map p).map e.toEmbedding
  apply Finset.ext
  intro z
  constructor
  · intro hz
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨a, rfl⟩ := ff.surjective b
    exact Finset.mem_map.mpr ⟨p a, Finset.mem_map_of_mem _ ((mem a).mp hb), (read a).symm⟩
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hy
    exact Finset.mem_map.mpr ⟨ff a, (mem a).mpr ha, read a⟩

private theorem tileRebase_rowSet {S T : InterfaceMatchingSector} (h : S = T) (J : StraightRow) :
    auxiliaryLiftFirstReferenceTileRebase h '' (projectPeriodicTile S.n S.Θ₁ S.Θ₂ '' (J.tiles : Set _)) =
      projectPeriodicTile T.n T.Θ₁ T.Θ₂ '' (J.tiles : Set _) := by
  rw [Set.image_image]
  apply congrArg (fun f : (HexVertex × HexVertex) → PeriodicTile T.n T.Θ₁ T.Θ₂ => f '' (J.tiles : Set _))
  funext q
  exact auxiliaryLiftFirstReferenceTileRebase_project h q

private theorem tileRebase_stack {S T : InterfaceMatchingSector} (h : S = T)
    {I : Type} [Fintype I] (A : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂))
    (J : I → StraightRow) (L R : ℝ) :
    auxiliaryLiftFirstReferenceTileRebase h ''
      periodicStackEnlargement S.n S.Θ₁ S.Θ₂ (surfacePlaquetteImage (auxiliaryReference S))
        A (fun i => .inr (J i)) L R =
      periodicStackEnlargement T.n T.Θ₁ T.Θ₂ (surfacePlaquetteImage (auxiliaryReference T))
        (A.map (auxiliaryLiftFirstReferenceTileRebase h).toEmbedding) (fun i => .inr (J i)) L R := by
  subst T
  change id '' _ = periodicStackEnlargement S.n S.Θ₁ S.Θ₂
    (surfacePlaquetteImage (auxiliaryReference S)) (A.map (Function.Embedding.refl _))
    (fun i => .inr (J i)) L R
  rw [Set.image_id, Finset.map_refl]

private theorem rebaseEnlargedTiles_of_slotEquiv
    (hn : 3 ≤ (n : ℕ)) (v : HexCoord) (M : HoneycombTorusMatching Λ)
    (s s' : U.family.Sector)
    (hs : U.sectorEquiv s = interfaceMatchingSectorOf n a b hn M)
    (hs' : U.sectorEquiv s' = interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching v M))
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (X : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (Y : (auxiliaryLiftFirstNormalizedGasData U s' t).Config)
    (hcost : auxiliaryLiftFirstGasCost U s' Y = auxiliaryLiftFirstGasCost U s X)
    (hcard : ((auxiliaryLiftFirstNormalizedGasData U s' t).pattern Y).card =
      ((auxiliaryLiftFirstNormalizedGasData U s t).pattern X).card)
    (hbase : (auxiliaryLiftFirstGasPatternTiles U s' t Y).map
        (auxiliaryLiftFirstReferenceTileRebase hs').toEmbedding =
      canonicalPatternTranslation v ((auxiliaryLiftFirstGasPatternTiles U s t X).map
        (auxiliaryLiftFirstReferenceTileRebase hs).toEmbedding))
    (E : AuxiliaryLiftFirstLongSlots U s t X L ≃ AuxiliaryLiftFirstLongSlots U s' t Y L)
    (hSlots : ∀ k, let j := E k
      auxiliaryLiftFirstReferenceTileRebase hs' '' auxiliaryLiftFirstSlotTileImage (U.sectorEquiv s')
        (auxiliaryLiftFirstRetainedSlot j.1.val.val j.2.1 j.2.2.val) =
      canonicalTileTranslation n a b v '' (auxiliaryLiftFirstReferenceTileRebase hs '' auxiliaryLiftFirstSlotTileImage (U.sectorEquiv s)
        (auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val))) :
    (auxiliaryLiftFirstEnlargedTiles U s' t β L hL R hR Y).map
        (auxiliaryLiftFirstReferenceTileRebase hs').toEmbedding =
      canonicalPatternTranslation v ((auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR X).map
        (auxiliaryLiftFirstReferenceTileRebase hs).toEmbedding) := by
  let S := interfaceMatchingSectorOf n a b hn M
  let S' := interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching v M)
  let p : PeriodicTile (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂ ↪
      PeriodicTile n a b := (auxiliaryLiftFirstReferenceTileRebase hs).toEmbedding
  let q : PeriodicTile (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ ↪
      PeriodicTile n a b := (auxiliaryLiftFirstReferenceTileRebase hs').toEmbedding
  let base := auxiliaryLiftFirstGasPatternTiles U s t X
  let base' := auxiliaryLiftFirstGasPatternTiles U s' t Y
  let enlarged := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR X
  let enlarged' := auxiliaryLiftFirstEnlargedTiles U s' t β L hL R hR Y
  let K := auxiliaryLiftFirstNormalizedGasData U s t
  let K' := auxiliaryLiftFirstNormalizedGasData U s' t
  have hspec := (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β X L hL R hR).choose_spec
  have hspec' := (auxiliaryLiftFirstGas_exists_enlargedWindow U s' t β Y L hL R hR).choose_spec
  change enlarged'.map q = canonicalPatternTranslation v (enlarged.map p)
  by_cases high : (K.pattern X).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s X
  · have high' : (K'.pattern Y).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s' Y := by
      change (K'.pattern Y).card = (K.pattern X).card at hcard
      rw [hcard, hcost]
      exact high
    have hA : enlarged = base := by
      unfold enlarged base auxiliaryLiftFirstEnlargedTiles auxiliaryLiftFirstGasPatternTiles
      rw [auxiliaryLiftFirstEnlargedWindow, hspec.2.2.1 high]
    have hA' : enlarged' = base' := by
      unfold enlarged' base' auxiliaryLiftFirstEnlargedTiles auxiliaryLiftFirstGasPatternTiles
      rw [auxiliaryLiftFirstEnlargedWindow, hspec'.2.2.1 high']
    rw [hA, hA']
    exact hbase
  · have low : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s X < (K.pattern X).card :=
      lt_of_not_ge high
    have low' : interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s' Y < (K'.pattern Y).card := by
      change (K'.pattern Y).card = (K.pattern X).card at hcard
      rw [hcard, hcost]
      exact low
    obtain ⟨hI, J, f, hJ, hsmall⟩ := hspec.2.2.2 low
    obtain ⟨hI', J', f', hJ', hsmall'⟩ := hspec'.2.2.2 low'
    let I := AuxiliaryLiftFirstLongSlots U s t X L
    let I' := AuxiliaryLiftFirstLongSlots U s' t Y L
    let : Fintype I := hI
    let : Fintype I' := hI'
    have hJlen (k : I) : (L : ℝ) ≤ (J k).length := by
      exact_mod_cast (hJ k).1.1.symm ▸ k.2.2.property
    have hJ'len (k : I') : (L : ℝ) ≤ (J' k).length := by
      exact_mod_cast (hJ' k).1.1.symm ▸ k.2.2.property
    have hJφ (k : I) : ((J k).tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S) := by
      change U.sectorEquiv s = S at hs
      rw [← hs]
      exact (hJ k).2.1
    have hJ'φ (k : I') : ((J' k).tiles : Set _) ⊆ surfacePlaquetteImage (auxiliaryReference S') := by
      change U.sectorEquiv s' = S' at hs'
      rw [← hs']
      exact (hJ' k).2.1
    have read (k : I) :
        projectPeriodicTile n a b '' ((J' (E k)).tiles : Set (HexVertex × HexVertex)) =
          canonicalTileTranslation n a b v '' (projectPeriodicTile n a b '' ((J k).tiles : Set _)) := by
      have row := auxiliaryLiftFirst_rowReadsSlot_tileImage U s t X L k _ _ (hJ k).1
      have row' := auxiliaryLiftFirst_rowReadsSlot_tileImage U s' t Y L (E k) _ _ (hJ' (E k)).1
      have sh := hSlots k
      dsimp only at row row' sh
      have rebase := tileRebase_rowSet hs (J k)
      have rebase' := tileRebase_rowSet hs' (J' (E k))
      have source : (auxiliaryLiftFirstReferenceTileRebase hs) '' auxiliaryLiftFirstSlotTileImage (U.sectorEquiv s)
          (auxiliaryLiftFirstRetainedSlot k.1.val.val k.2.1 k.2.2.val) =
        projectPeriodicTile n a b '' ((J k).tiles : Set _) :=
        (congrArg (Set.image (auxiliaryLiftFirstReferenceTileRebase hs)) row).trans rebase
      have target : (auxiliaryLiftFirstReferenceTileRebase hs') '' auxiliaryLiftFirstSlotTileImage (U.sectorEquiv s')
          (auxiliaryLiftFirstRetainedSlot (E k).1.val.val (E k).2.1 (E k).2.2.val) =
        projectPeriodicTile n a b '' ((J' (E k)).tiles : Set _) :=
        (congrArg (Set.image (auxiliaryLiftFirstReferenceTileRebase hs')) row').trans rebase'
      exact target.symm.trans (sh.trans (congrArg (Set.image (canonicalTileTranslation n a b v)) source))
    have rowTiles (k : I) :
        (J' (E k)).tiles.image (projectPeriodicTile n a b) =
          canonicalPatternTranslation v ((J k).tiles.image (projectPeriodicTile n a b)) := by
      apply Finset.coe_injective
      change (((J' (E k)).tiles.image (projectPeriodicTile n a b)) : Set (PeriodicTile n a b)) =
        ((((J k).tiles.image (projectPeriodicTile n a b)).map (canonicalTileTranslation n a b v).toEmbedding) :
          Set (PeriodicTile n a b))
      rw [Finset.coe_map, Finset.coe_image, Finset.coe_image]
      exact read k
    have hs0 : ((enlarged.map p) : Set (PeriodicTile n a b)) =
        periodicStackEnlargement n a b (surfacePlaquetteImage (auxiliaryReference S))
          (base.map p) (fun k => .inr (J k)) L R :=
      (Finset.coe_map p enlarged).trans ((congrArg (Set.image (auxiliaryLiftFirstReferenceTileRebase hs)) hsmall).trans
        (tileRebase_stack hs base J L R))
    have hs1 : ((enlarged'.map q) : Set (PeriodicTile n a b)) =
        periodicStackEnlargement n a b (surfacePlaquetteImage (auxiliaryReference S'))
          (base'.map q) (fun k => .inr (J' k)) L R :=
      (Finset.coe_map q enlarged').trans ((congrArg (Set.image (auxiliaryLiftFirstReferenceTileRebase hs')) hsmall').trans
        (tileRebase_stack hs' base' J' L R))
    have hh : base'.map q = canonicalPatternTranslation v (base.map p) := hbase
    have stack := auxiliaryLiftFirst_torusStackEnlargement_translate_of_rowTiles hn v M E
      (base.map p) J J' L R hJlen hJ'len hJφ hJ'φ rowTiles
    apply Finset.coe_injective
    refine hs1.trans ?_
    rw [hh]
    exact stack.trans ((congrArg (Set.image (canonicalTileTranslation n a b v)) hs0.symm).trans
      (Finset.coe_map (canonicalTileTranslation n a b v).toEmbedding (enlarged.map p)).symm)

-- Statement (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Definition 4.3 [`def:rg-admissible`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]).
-- Actual raw groups on a window transport with their full enlargement,
-- even when individual row lifts differ and the pattern winds.
theorem auxiliaryLiftFirst_torusWindowEnlargedAtoms_translate
    (hn : 3 ≤ (n : ℕ)) (v : HexCoord) (M : HoneycombTorusMatching Λ)
    (P : TorusPartialMatching Λ) (root : P.liftSupport)
    (hP : ((quotientHoneycomb Λ).induce P.support).Connected)
    (root' : (auxiliaryLiftFirstTranslateTorusWindow v P).liftSupport)
    (t β : ℝ) (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let N := auxiliaryLiftFirstTranslateTorusMatching v M
    let Q := auxiliaryLiftFirstTranslateTorusWindow v P
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    let i := auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t
    let j := auxiliaryLiftFirstWindowObjectEmbedding U hn N Q root' t
    let p := (auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply S)).toEmbedding
    let q := (auxiliaryLiftFirstReferenceTileRebase (U.sectorEquiv.apply_symm_apply S')).toEmbedding
    let G := auxiliaryLiftFirstTorusWindowGas U hn M P root t
    let H := auxiliaryLiftFirstTorusWindowGas U hn N Q root' t
    let A := {g : G.Config // G.Valid g ∧ IsGroup G.ov g}
    let B := {g : H.Config // H.Valid g ∧ IsGroup H.ov g}
    ∃ F : A ≃ B, ∀ g, H.weight (F g).val = G.weight g.val ∧
      (auxiliaryLiftFirstGasPatternTiles U s' t ((F g).val.embDomain j)).map q =
        canonicalPatternTranslation v ((auxiliaryLiftFirstGasPatternTiles U s t (g.val.embDomain i)).map p) ∧
      (auxiliaryLiftFirstEnlargedTiles U s' t β L hL R hR ((F g).val.embDomain j)).map q =
        canonicalPatternTranslation v ((auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR (g.val.embDomain i)).map p) := by
  intro N Q S S' s s' i j p q G H A B
  let hs : U.sectorEquiv s = S := U.sectorEquiv.apply_symm_apply S
  let hs' : U.sectorEquiv s' = S' := U.sectorEquiv.apply_symm_apply S'
  obtain ⟨u, hu, href, hp, _, F, hF⟩ :=
    auxiliaryLiftFirst_torusWindowRawGroups_translate U hn v M P root hP root' t
  refine ⟨F, fun g => ⟨(hF g).2.2.1, ?_⟩⟩
  let X := g.val.embDomain i
  let Y := (F g).val.embDomain j
  let K := auxiliaryLiftFirstNormalizedGasData U s t
  let K' := auxiliaryLiftFirstNormalizedGasData U s' t
  have hpattern : K'.pattern Y = (K.pattern X).map
      (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding := by
    have hX : K.pattern X = G.pattern g.val :=
      (auxiliaryLiftFirstWindowConfiguration_inclusion U hn M P root t g.val).2.1
    have hY : K'.pattern Y = H.pattern (F g).val :=
      (auxiliaryLiftFirstWindowConfiguration_inclusion U hn N Q root' t (F g).val).2.1
    rw [hX, hY]
    exact (hF g).2.1
  let base := auxiliaryLiftFirstGasPatternTiles U s t X
  let base' := auxiliaryLiftFirstGasPatternTiles U s' t Y
  let enlarged := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR X
  let enlarged' := auxiliaryLiftFirstEnlargedTiles U s' t β L hL R hR Y
  have hbase : base'.map q = canonicalPatternTranslation v (base.map p) := by
    unfold base base' auxiliaryLiftFirstGasPatternTiles
    rw [Finset.map_map, Finset.map_map]
    exact auxiliaryLiftFirst_referenceTiles_translate_of_contactImage U hn v M u hu href hp _ _ hpattern
  refine ⟨hbase, ?_⟩
  change enlarged'.map q = canonicalPatternTranslation v (enlarged.map p)
  have hcard : (K'.pattern Y).card = (K.pattern X).card := by
    rw [hpattern, Finset.card_map]
  have hcost : auxiliaryLiftFirstGasCost U s' Y = auxiliaryLiftFirstGasCost U s X :=
    (hF g).2.2.2.1
  obtain ⟨E, hE⟩ := auxiliaryLiftFirst_windowAmbient_slotTileImage U hn M P root t g.val L
  obtain ⟨E', hE'⟩ := auxiliaryLiftFirst_windowAmbient_slotTileImage U hn N Q root' t (F g).val L
  obtain ⟨Rt, hRdata⟩ := (hF g).2.2.2.2 L (by omega)
  let I := AuxiliaryLiftFirstLongSlots U s t X L
  let I' := AuxiliaryLiftFirstLongSlots U s' t Y L
  let EE : I ≃ I' := E.symm.trans (Rt.trans E')
  apply rebaseEnlargedTiles_of_slotEquiv U hn v M s s' hs hs' t β L hL R hR X Y hcost hcard hbase EE
  intro k
  let h := E.symm k
  have hsrc := hE h
  have hdst := hE' (Rt h)
  have step := hRdata h
  dsimp only at hsrc hdst step
  have he : E h = k := E.apply_symm_apply k
  have eq := congrArg (fun j : I => auxiliaryLiftFirstReferenceTileRebase hs ''
    auxiliaryLiftFirstSlotTileImage (U.sectorEquiv s)
      (auxiliaryLiftFirstRetainedSlot j.1.val.val j.2.1 j.2.2.val)) he
  have hsource := hsrc.symm.trans eq
  exact hdst.trans (step.trans (congrArg (Set.image (canonicalTileTranslation n a b v)) hsource))

end
end TiltedIsing.Impl.RG
