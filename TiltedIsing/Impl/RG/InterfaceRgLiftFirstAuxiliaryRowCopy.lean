-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCopiedOwners

/-! # Reindexing the actual marked gas's retained rows -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s s' : U.family.Sector)
local notation "M" => U.sectorEquiv s
local notation "N" => U.sectorEquiv s'
local notation "RefM" => interfacePerturbedContactFaces U s (auxiliaryReference M)
local notation "RefN" => interfacePerturbedContactFaces U s' (auxiliaryReference N)
local notation "TilesM" => PeriodicTile (InterfaceMatchingSector.n M)
  (InterfaceMatchingSector.Θ₁ M) (InterfaceMatchingSector.Θ₂ M)
local notation "TilesN" => PeriodicTile (InterfaceMatchingSector.n N)
  (InterfaceMatchingSector.Θ₁ N) (InterfaceMatchingSector.Θ₂ N)

private theorem copySlotRow (p : TilesM ↪ TilesN)
    (hproj : ∀ e, p (projectPeriodicTile (M).n (M).Θ₁ (M).Θ₂ e) =
      projectPeriodicTile (N).n (N).Θ₁ (N).Θ₂ e)
    {A : Set (CylOrientedFace (auxiliaryPeriodMap M))}
    {D : Set (CylOrientedFace (auxiliaryPeriodMap N))}
    (F : A ≃ D) (a : A → ↥RefM) (b : D → ↥RefN)
    (ha : ∀ q, (a q).val = auxiliaryOldIncidenceContact U s q.val)
    (hb : ∀ q, (b q).val = auxiliaryOldIncidenceContact U s' q.val)
    (hab : ∀ q, p (auxiliaryContactReferenceTile U s (a q)) =
      auxiliaryContactReferenceTile U s' (b (F q)))
    (J : StraightRow) (f : Fin J.length ↪ ↥RefM)
    (hlen : J.length = A.ncard)
    (hrange : auxiliaryOldIncidenceContact U s '' A = Set.range (fun k => (f k).val))
    (hcode : ∀ k, auxiliaryContactReferenceTile U s (f k) =
      projectPeriodicTile (M).n (M).Θ₁ (M).Θ₂ (J.tile k.val)) :
    ∃ f' : Fin J.length ↪ ↥RefN, J.length = D.ncard ∧
      auxiliaryOldIncidenceContact U s' '' D = Set.range (fun k => (f' k).val) ∧
      ∀ k, auxiliaryContactReferenceTile U s' (f' k) =
        projectPeriodicTile (N).n (N).Θ₁ (N).Θ₂ (J.tile k.val) := by
  have read (k : Fin J.length) : ∃ q : A, a q = f k := by
    have hk : (f k).val ∈ auxiliaryOldIncidenceContact U s '' A :=
      hrange.symm ▸ Set.mem_range_self k
    obtain ⟨q, hq, he⟩ := hk
    exact ⟨⟨q, hq⟩, Subtype.ext ((ha ⟨q, hq⟩).trans he)⟩
  choose q hq using read
  let r (k : Fin J.length) := b (F (q k))
  have htile (k : Fin J.length) :
      auxiliaryContactReferenceTile U s' (r k) =
        projectPeriodicTile (N).n (N).Θ₁ (N).Θ₂ (J.tile k.val) :=
    (hab (q k)).symm.trans ((congrArg p ((congrArg (auxiliaryContactReferenceTile U s)
      (hq k)).trans (hcode k))).trans (hproj _))
  have hinj : Function.Injective r := by
    intro k l he
    apply f.injective
    apply (auxiliaryContactReferenceTile U s).injective
    apply p.injective
    exact ((congrArg (fun x => p (auxiliaryContactReferenceTile U s x)) (hq k)).symm.trans
      (hab (q k))).trans
      ((congrArg (auxiliaryContactReferenceTile U s') he).trans ((hab (q l)).symm.trans
        (congrArg (fun x => p (auxiliaryContactReferenceTile U s x)) (hq l))))
  refine ⟨⟨r, hinj⟩, hlen.trans (Set.ncard_congr' F), ?_, htile⟩
  change auxiliaryOldIncidenceContact U s' '' D = Set.range (fun k => (r k).val)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    let w := F.symm ⟨z, hz⟩
    have hw : (a w).val ∈ auxiliaryOldIncidenceContact U s '' A :=
      ⟨w.val, w.property, (ha w).symm⟩
    obtain ⟨k, hk⟩ := show (a w).val ∈ Set.range (fun k => (f k).val) from hrange ▸ hw
    have he : a (q k) = a w := (hq k).trans (Subtype.ext hk)
    have h : b (F (q k)) = b (F w) :=
      (auxiliaryContactReferenceTile U s').injective ((hab (q k)).symm.trans
        ((congrArg (fun v => p (auxiliaryContactReferenceTile U s v)) he).trans (hab w)))
    refine ⟨k, (congrArg Subtype.val h).trans ((hb (F w)).trans ?_)⟩
    change auxiliaryOldIncidenceContact U s' (F (F.symm ⟨z, hz⟩)).val = _
    rw [Equiv.apply_symm_apply]
  · rintro ⟨k, rfl⟩
    exact ⟨(F (q k)).val, (F (q k)).property, (hb (F (q k))).symm⟩

/-- Copies of the actual blocks induce an equivalence of the entire long-row
index, with the same straight row enumerating the corresponding contact slice. -/
theorem auxiliaryLiftFirst_longRows_copy_of_pairedBlocks
    (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (g' : (auxiliaryLiftFirstNormalizedGasData U s' t).Config)
    (p : TilesM ↪ TilesN)
    (hproj : ∀ e, p (projectPeriodicTile (M).n (M).Θ₁ (M).Θ₂ e) =
      projectPeriodicTile (N).n (N).Θ₁ (N).Θ₂ e)
    (block : ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn) ≃
      ↥(g'.support.preimage Sum.inl Sum.inl_injective.injOn))
    (owners : ∀ B, AuxiliaryLiftFirstOwnerTilesAgree B.val.val (block B).val.val p)
    (L : ℕ) (hL : 0 < L) :
    ∃ E : AuxiliaryLiftFirstLongSlots U s t g L ≃ AuxiliaryLiftFirstLongSlots U s' t g' L,
      ∀ i (J : StraightRow) (f : Fin J.length ↪ ↥RefM),
        AuxiliaryLiftFirstRowReadsSlot U s t g L i J f →
        ∃ f' : Fin J.length ↪ ↥RefN,
          AuxiliaryLiftFirstRowReadsSlot U s' t g' L (E i) J f' := by
  choose owner howner using owners
  have copy (B) (d : AuxiliaryLiftFirstRawOwner B.val.val) :=
    auxiliaryLiftFirst_ownerLongSlots_copy U s s' B.val.val (block B).val.val d (owner B d)
      p L hL _ rfl (howner B d).1 (howner B d).2.choose (howner B d).2.choose_spec
  choose slot hslot using copy
  let E : AuxiliaryLiftFirstLongSlots U s t g L ≃ AuxiliaryLiftFirstLongSlots U s' t g' L :=
    Equiv.sigmaCongr block (fun B => Equiv.sigmaCongr (owner B) (slot B))
  refine ⟨E, ?_⟩
  rintro ⟨B, d, j⟩ J f ⟨hlen, hrange, hcode⟩
  obtain ⟨F, a, b, ha, hb, hab⟩ := hslot B d j
  exact copySlotRow U s s' p hproj F a b ha hb hab J f hlen hrange hcode

private theorem projectTile_cast {A B : InterfaceMatchingSector} (h : A = B)
    (e : HexVertex × HexVertex) :
    (Equiv.cast (congrArg (fun S : InterfaceMatchingSector => PeriodicTile S.n S.Θ₁ S.Θ₂)
      h)) (projectPeriodicTile A.n A.Θ₁ A.Θ₂ e) = projectPeriodicTile B.n B.Θ₁ B.Θ₂ e := by
  subst B
  rfl

private theorem historyOf_castBlock {A B : InterfaceMatchingSector} (h : A = B)
    (X : AuxiliaryLiftFirstNormalizedBlock A) :
    (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) X).val =
      Equiv.cast (congrArg AuxiliaryInterfaceHistory h) X.val := by
  subst B
  rfl

/-- The long rows attached to a concrete support embedding are determined
by its block traces. This lets a single injective copy carry rows as well
as signed weights. -/
theorem auxiliaryLiftFirstGas_longRows_of_objectTrace (h₃ : AuxiliarySectorVerticalActive M)
    (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (P : TorusPartialMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (M).planeMatching)
    (hWin : (periodicPatternSupport (M).n (M).Θ₁ (M).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (matching : HoneycombTorusMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (hTiles : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles matching)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (M).n (M).Θ₁ (M).Θ₂ (M).localEmbedding matching))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (M).n (M).Θ₁ (M).Θ₂ (M).localEmbedding matching
    let s' := U.sectorEquiv.symm N₀
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let G' := auxiliaryLiftFirstNormalizedGasData U s' t
    let p : TilesM ↪ PeriodicTile (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ := (Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply N₀).symm)).toEmbedding
    let a := height - matchingHeight (M).planeMatching root.val.1
    let b := height - matchingHeight N₀.planeMatching root.val.1
    ∀ e : ↥g.support ↪ G'.Obj,
      let g' := (g.subtypeDomain (· ∈ g.support)).embDomain e
      (∀ (B : G.Comp) (hB : Sum.inl B ∈ g.support),
              ∃ B' : AuxiliaryLiftFirstNormalizedBlock N₀,
                let eB := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock
                  (U.sectorEquiv.apply_symm_apply N₀).symm)
                e ⟨Sum.inl B, hB⟩ = Sum.inl (eB B') ∧
                AuxiliaryStageCopySupport N₀.planeMatching (P.liftComponent root) (a, a, a) (b, b, b)
                  (auxiliaryReference M) B.val.history.interface B'.val.history.interface) →
      (∀ (B' : G'.Comp), Sum.inl B' ∈ g'.support →
              ∃ (B : G.Comp) (hB : Sum.inl B ∈ g.support), e ⟨Sum.inl B, hB⟩ = Sum.inl B') →
      ∀ L : ℕ, 0 < L →
          ∃ E : AuxiliaryLiftFirstLongSlots U s t g L ≃ AuxiliaryLiftFirstLongSlots U s' t g' L,
            ∀ i (J : StraightRow) (f : Fin J.length ↪ ↥RefM),
              AuxiliaryLiftFirstRowReadsSlot U s t g L i J f →
              ∃ f' : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s'
                (auxiliaryReference (U.sectorEquiv s'))),
                AuxiliaryLiftFirstRowReadsSlot U s' t g' L (E i) J f' := by
  intro N₀ s' G G' p a b e g' forth back
  let h := (U.sectorEquiv.apply_symm_apply N₀).symm
  let rebase := Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h)
  let D := ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)
  let D' := ↥(g'.support.preimage Sum.inl Sum.inl_injective.injOn)
  have copy (B : D) := forth B.val (Finset.mem_preimage.mp B.property)
  let pair (B : D) : G'.Comp := rebase (copy B).choose
  have eq_pair (B : D) : e ⟨Sum.inl B.val, Finset.mem_preimage.mp B.property⟩ =
      Sum.inl (pair B) := (copy B).choose_spec.1
  have hmem (B : D) : Sum.inl (pair B) ∈ g'.support := by
    rw [← eq_pair B, Finsupp.support_embDomain]
    apply Finset.mem_map_of_mem
    rw [Finsupp.support_subtypeDomain]
    exact Finset.mem_subtype.mpr (show Sum.inl B.val ∈ g.support from Finset.mem_preimage.mp B.property)
  let F (B : D) : D' := ⟨pair B, Finset.mem_preimage.mpr (hmem B)⟩
  have finj : Function.Injective F := by
    intro B C he
    have h' := e.injective ((eq_pair B).trans ((congrArg (fun d : D' => Sum.inl d.val) he).trans (eq_pair C).symm))
    exact Subtype.ext (Sum.inl.inj (congrArg Subtype.val h'))
  have fsurj : Function.Surjective F := by
    intro B'
    obtain ⟨B, hB, he⟩ := back B'.val (Finset.mem_preimage.mp B'.property)
    let x : D := ⟨B, Finset.mem_preimage.mpr hB⟩
    exact ⟨x, Subtype.ext (Sum.inl.inj ((eq_pair x).symm.trans he))⟩
  let block := Equiv.ofBijective F ⟨finj, fsurj⟩
  have owners (B : D) : AuxiliaryLiftFirstOwnerTilesAgree B.val.val (block B).val.val p := by
    have h₃N := auxiliaryLiftFirstGasPattern_verticalActive_of_block U s t h₃ g B.val
      (Finset.mem_preimage.mp B.property) matching hTiles
    have hW := auxiliaryLiftFirstGas_historyBlock_window_subset U s t g B.val
      (Finset.mem_preimage.mp B.property) P hWin
    have agree := auxiliaryLiftFirst_ownerTilesAgree_of_historyTrace B.val.val P hP root hM hW
      matching hN h₃ h₃N height (copy B).choose.val (copy B).choose_spec.2
    change AuxiliaryLiftFirstOwnerTilesAgree B.val.val (rebase (copy B).choose).val p
    rw [historyOf_castBlock h]
    exact auxiliaryLiftFirst_ownerTilesAgree_cast B.val.val _ h _ agree
  exact auxiliaryLiftFirst_longRows_copy_of_pairedBlocks U s s' t g g' p
    (projectTile_cast h) block owners

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). A valid marked term
-- has raw support in the connected partial matching of both references.
-- The root and height align the copy. The output uses the actual marked
-- configuration and retains its weight, cost, overlap test and every long row.
/-- Actual valid configurations copy across the common anchored pattern with
all their long rows, even when the two period maps differ. -/
theorem auxiliaryLiftFirstGas_config_copy_with_longRows (h₃ : AuxiliarySectorVerticalActive M)
    (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g)
    (P : TorusPartialMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (hP : ((quotientHoneycomb _).induce P.support).Connected) (root : P.liftSupport)
    (hM : P.ContainedIn (M).planeMatching)
    (hWin : (periodicPatternSupport (M).n (M).Θ₁ (M).Θ₂
      (auxiliaryLiftFirstGasPatternTiles U s t g) : Set _) ⊆ P.support)
    (matching : HoneycombTorusMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (hTiles : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles matching)
    (hN : P.ContainedIn (honeycombTorusMatchingEquiv (M).n (M).Θ₁ (M).Θ₂ (M).localEmbedding matching))
    (height : ℤ) :
    let N₀ := interfaceMatchingSectorOf (M).n (M).Θ₁ (M).Θ₂ (M).localEmbedding matching
    let s' := U.sectorEquiv.symm N₀
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    let G' := auxiliaryLiftFirstNormalizedGasData U s' t
    let p : TilesM ↪ PeriodicTile (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂ := (Equiv.cast (congrArg (fun S : InterfaceMatchingSector =>
      PeriodicTile S.n S.Θ₁ S.Θ₂) (U.sectorEquiv.apply_symm_apply N₀).symm)).toEmbedding
    ∃ e : ↥g.support ↪ G'.Obj,
      let g' := (g.subtypeDomain (· ∈ g.support)).embDomain e
      G'.Valid g' ∧ G'.weight g' = G.weight g ∧
        auxiliaryLiftFirstGasPatternTiles U s' t g' = (auxiliaryLiftFirstGasPatternTiles U s t g).map p ∧
        auxiliaryLiftFirstGasCost U s' g' = auxiliaryLiftFirstGasCost U s g ∧
        (IsGroup G.ov g → IsGroup G'.ov g') ∧
        ∀ L : ℕ, 0 < L →
          ∃ E : AuxiliaryLiftFirstLongSlots U s t g L ≃ AuxiliaryLiftFirstLongSlots U s' t g' L,
            ∀ i (J : StraightRow) (f : Fin J.length ↪ ↥RefM),
              AuxiliaryLiftFirstRowReadsSlot U s t g L i J f →
              ∃ f' : Fin J.length ↪ ↥(interfacePerturbedContactFaces U s'
                (auxiliaryReference (U.sectorEquiv s'))),
                AuxiliaryLiftFirstRowReadsSlot U s' t g' L (E i) J f' := by
  intro N₀ s' G G' p
  obtain ⟨e, hv, hw, ht, hc, hgroup, forth, back, _, _⟩ :=
    auxiliaryLiftFirstGas_config_copy_with_objectTraces U s h₃ t g hg
      P hP root hM hWin matching hTiles hN height
  exact ⟨e, hv, hw, ht, hc, hgroup,
    auxiliaryLiftFirstGas_longRows_of_objectTrace U s h₃ t g P hP root hM hWin matching
      hTiles hN height e forth back⟩

end
end TiltedIsing.Impl.RG
