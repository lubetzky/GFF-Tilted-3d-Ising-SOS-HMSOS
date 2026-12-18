-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusWindowDecorationTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstTorusRetainedSlotsTranslation
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarGroupSlots
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryWindowInclusion
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCost
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHistoryReadback

/-! # Actual torus-window raw-group translation, with signed weights -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set Relation TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem window_valid_of_reindex {F K : Type} (G : GasData F) (H : GasData K)
    (e : G.Comp ≃ H.Comp) (ℓ : G.Lab ≃ H.Lab) (d : ∀ m, G.Mk m ≃ H.Mk (ℓ m))
    (req : ∀ m k, H.req (ℓ m) (d m k) = (G.req m k).map e.toEmbedding)
    (compat : ∀ A B, H.compat (e A) (e B) ↔ G.compat A B) (c : G.Config) :
    let E := e.sumCongr (Equiv.sigmaCongr ℓ d)
    H.Valid (Finsupp.equivMapDomain E c) ↔ G.Valid c := by
  intro E
  let c' := Finsupp.equivMapDomain E c
  have comp (B : G.Comp) : c' (.inl (e B)) = c (.inl B) := by
    change c' (E (.inl B)) = _
    simp [c']
  have mark (m : Sigma G.Mk) : c' (.inr (Equiv.sigmaCongr ℓ d m)) = c (.inr m) := by
    change c' (E (.inr m)) = _
    simp [c']
  constructor
  · intro h
    refine ⟨fun B => comp B ▸ h.1 (e B), ?_, ?_⟩
    · intro A B hA hB hne
      apply (compat A B).mp
      exact h.2.1 _ _ (comp A ▸ hA) (comp B ▸ hB) (fun eq => hne (e.injective eq))
    · intro m hm B hB
      rcases m with ⟨x, k⟩
      have h := h.2.2 (Equiv.sigmaCongr ℓ d ⟨x, k⟩) (mark ⟨x, k⟩ ▸ hm) (e B)
      apply (comp B) ▸ h _
      change e B ∈ H.req (ℓ x) (d x k)
      rw [req x k]
      exact Finset.mem_map_of_mem e.toEmbedding hB
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro B
      obtain ⟨A, rfl⟩ := e.surjective B
      rw [comp]
      exact h.1 A
    · intro A B hA hB hne
      obtain ⟨A, rfl⟩ := e.surjective A
      obtain ⟨B, rfl⟩ := e.surjective B
      exact (compat A B).mpr (h.2.1 _ _ (comp A ▸ hA) (comp B ▸ hB) (fun eq => hne (congrArg e eq)))
    · intro m hm B hB
      obtain ⟨⟨x, k⟩, rfl⟩ := (Equiv.sigmaCongr ℓ d).surjective m
      change B ∈ H.req (ℓ x) (d x k) at hB
      rw [req x k] at hB
      obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hB
      exact comp A ▸ h.2.2 ⟨x, k⟩ (mark ⟨x, k⟩ ▸ hm) A hA

private theorem window_group_of_reindex {F K : Type} (G : GasData F) (H : GasData K)
    (E : G.Obj ≃ H.Obj) (ov : ∀ a b, H.ov (E a) (E b) ↔ G.ov a b) (c : G.Config) :
    IsGroup H.ov (Finsupp.equivMapDomain E c) ↔ IsGroup G.ov c := by
  let c' := Finsupp.equivMapDomain E c
  have hmem (a : G.Obj) : E a ∈ c'.support ↔ a ∈ c.support := by
    simp [c']
  have hz : c' ≠ 0 ↔ c ≠ 0 := by
    change Finsupp.equivCongrLeft E c ≠ Finsupp.equivCongrLeft E 0 ↔ c ≠ 0
    exact not_congr (Equiv.apply_eq_iff_eq _)
  have hr (a b : G.Obj) : SuppRel H.ov c' (E a) (E b) ↔ SuppRel G.ov c a b := by
    simp only [SuppRel, hmem, ov]
  refine ⟨fun h => ⟨hz.mp h.1, ?_⟩, fun h => ⟨hz.mpr h.1, ?_⟩⟩
  · intro a ha b hb
    have path := h.2 (E a) ((hmem a).mpr ha) (E b) ((hmem b).mpr hb)
    have step (x y : H.Obj) (hxy : SuppRel H.ov c' x y) :
        SuppRel G.ov c (E.symm x) (E.symm y) := (hr _ _).mp (by simpa using hxy)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using
      ReflTransGen.lift E.symm step _ _ path
  · intro a ha b hb
    obtain ⟨a, rfl⟩ := E.surjective a
    obtain ⟨b, rfl⟩ := E.surjective b
    exact ReflTransGen.lift E (fun x y => (hr x y).mpr) _ _ (h.2 a ((hmem a).mp ha) b ((hmem b).mp hb))

private theorem windowLongSlots_translate_of_reindex {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (v : HexCoord)
    (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
    (root' : (auxiliaryLiftFirstTranslateTorusWindow v P).liftSupport) (t : ℝ)
    (u : Cube) (hu : diagProj u = sortingTranslation v)
    (href : physicalInterfaceCubeTranslate u (auxiliaryReference (interfaceMatchingSectorOf n a b hn M)) =
      auxiliaryReference (interfaceMatchingSectorOf n a b hn (auxiliaryLiftFirstTranslateTorusMatching v M))) :
    let N := auxiliaryLiftFirstTranslateTorusMatching v M
    let Q := auxiliaryLiftFirstTranslateTorusWindow v P
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let G := auxiliaryLiftFirstTorusWindowGas U hn M P root t
    let H := auxiliaryLiftFirstTorusWindowGas U hn N Q root' t
    ∀ (E : G.Comp ≃ H.Comp) (e : G.Obj ≃ H.Obj)
      (_he : ∀ B, e (.inl B) = .inl (E B))
      (_hi : ∀ B, (E B).val.val.history.interface = physicalInterfaceCubeTranslate u B.val.val.history.interface)
      (g : G.Config) (L : ℕ), 0 < L →
      ∃ R : AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g L ≃
        AuxiliaryLiftFirstTorusWindowLongSlots U hn N Q root' t (g.equivMapDomain e) L,
        ∀ j, let k := R j
          auxiliaryLiftFirstSlotTileImage S'
            (auxiliaryLiftFirstRetainedSlot k.1.val.val.val k.2.1 k.2.2.val) =
            canonicalTileTranslation n a b v '' auxiliaryLiftFirstSlotTileImage S
              (auxiliaryLiftFirstRetainedSlot j.1.val.val.val j.2.1 j.2.2.val) := by
  intro N Q S S' G H E e he hi g L hL
  obtain ⟨u', hu', href', QH, hQH, allSlots⟩ := auxiliaryLiftFirst_torusHistoryLongSlotTiles_translate hn v M
  have heq := auxiliaryLiftFirst_referenceShift_unique S u u' (hu.trans hu'.symm) (href.trans href'.symm)
  subst u'
  let S₀ := ↥(g.support.preimage Sum.inl Sum.inl_injective.injOn)
  let S₁ := ↥((g.equivMapDomain e).support.preimage Sum.inl Sum.inl_injective.injOn)
  let block : S₀ ≃ S₁ := E.subtypeEquiv (fun B => by
    simp only [Finset.mem_preimage]
    rw [← he B]
    simp)
  have compatibleHistory (B : G.Comp) : QH B.val.val = (E B).val.val :=
    auxiliaryHistory_interface_injective S' ((hQH B.val.val).trans (hi B).symm)
  let slots (X : AuxiliaryInterfaceHistory S) :=
    Σ d : AuxiliaryLiftFirstRawOwner X,
      {j : AuxiliaryOldOwnerSlot X d // L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard}
  let slots' (X : AuxiliaryInterfaceHistory S') :=
    Σ d : AuxiliaryLiftFirstRawOwner X,
      {j : AuxiliaryOldOwnerSlot X d // L ≤ (auxiliaryLiftFirstRetainedSlot X d j).ncard}
  have perBlock (B : S₀) :
      ∃ F : slots B.val.val.val ≃ slots' (block B).val.val.val,
        ∀ j, auxiliaryLiftFirstSlotTileImage S'
            (auxiliaryLiftFirstRetainedSlot (block B).val.val.val (F j).1 (F j).2.val) =
          canonicalTileTranslation n a b v '' auxiliaryLiftFirstSlotTileImage S
            (auxiliaryLiftFirstRetainedSlot B.val.val.val j.1 j.2.val) := by
    have hB : QH B.val.val.val = (block B).val.val.val := compatibleHistory B.val
    rw [← hB]
    obtain ⟨O, hO⟩ := allSlots B.val.val.val L hL
    refine ⟨Equiv.sigmaCongr O (fun d => (hO d).choose), ?_⟩
    rintro ⟨d, j⟩
    exact (hO d).choose_spec j
  refine ⟨Equiv.sigmaCongr block (fun B => (perBlock B).choose), ?_⟩
  rintro ⟨B, j⟩
  exact (perBlock B).choose_spec j

private theorem windowBlockExcess_cast {S T : InterfaceMatchingSector} (h : S = T)
    (B : AuxiliaryLiftFirstNormalizedBlock S) :
    (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock h) B).val.history.excess =
      B.val.history.excess := by
  subst T
  rfl

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]).
-- Reindex all actual valid raw groups in the translated torus window.
-- The reindexing preserves exact contact footprints, every multiplicity,
-- and the complete tile set of each retained long row slot.
theorem auxiliaryLiftFirst_torusWindowRawGroups_translate {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ)) (v : HexCoord)
    (M : HoneycombTorusMatching (diagonalLattice n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (root : P.liftSupport) (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (root' : (auxiliaryLiftFirstTranslateTorusWindow v P).liftSupport) (t : ℝ) :
    let N := auxiliaryLiftFirstTranslateTorusMatching v M
    let Q := auxiliaryLiftFirstTranslateTorusWindow v P
    let S := interfaceMatchingSectorOf n a b hn M
    let S' := interfaceMatchingSectorOf n a b hn N
    let s := U.sectorEquiv.symm S
    let s' := U.sectorEquiv.symm S'
    let G := auxiliaryLiftFirstTorusWindowGas U hn M P root t
    let H := auxiliaryLiftFirstTorusWindowGas U hn N Q root' t
    let A := {g : G.Config // G.Valid g ∧ IsGroup G.ov g}
    let B := {g : H.Config // H.Valid g ∧ IsGroup H.ov g}
    ∃ u : Cube, diagProj u = sortingTranslation v ∧
      physicalInterfaceCubeTranslate u (auxiliaryReference S) = auxiliaryReference S' ∧
      ∃ hp : (U.sectorEquiv s).periodLattice = (U.sectorEquiv s').periodLattice,
      ∃ e : G.Obj ≃ H.Obj, ∃ F : A ≃ B,
        ∀ g, (F g).val = g.val.equivMapDomain e ∧
          H.pattern (F g).val = (G.pattern g.val).map
            (auxiliaryLiftFirst_contactFaceShift U s s' hp u).toEmbedding ∧
          H.weight (F g).val = G.weight g.val ∧
          auxiliaryLiftFirstGasCost U s'
            ((F g).val.embDomain (auxiliaryLiftFirstWindowObjectEmbedding U hn N Q root' t)) =
          auxiliaryLiftFirstGasCost U s
            (g.val.embDomain (auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t)) ∧
          ∀ L : ℕ, 0 < L →
            ∃ R : AuxiliaryLiftFirstTorusWindowLongSlots U hn M P root t g.val L ≃
              AuxiliaryLiftFirstTorusWindowLongSlots U hn N Q root' t (F g).val L,
              ∀ j, let k := R j
                auxiliaryLiftFirstSlotTileImage S'
                  (auxiliaryLiftFirstRetainedSlot k.1.val.val.val k.2.1 k.2.2.val) =
                  canonicalTileTranslation n a b v '' auxiliaryLiftFirstSlotTileImage S
                  (auxiliaryLiftFirstRetainedSlot j.1.val.val.val j.2.1 j.2.2.val) := by
  intro N Q S S' s s' G H A B
  obtain ⟨u, hu, href, hp, E, L, D, hI, hcf, hlf, hcompat, hcw, hmass, hreq, hmw⟩ :=
    auxiliaryLiftFirst_torusWindowDecorations_translate U hn v M P root hP root'
  let f := auxiliaryLiftFirst_contactFaceShift U s s' hp u
  let e : G.Obj ≃ H.Obj := E.sumCongr (Equiv.sigmaCongr L D)
  have foot (o : G.Obj) : H.foot (e o) = (G.foot o).map f.toEmbedding := by
    rcases o with B | ⟨m, k⟩
    · exact hcf B
    · exact hlf m
  have weight (o : G.Obj) (l : ℕ) : H.objWeight (e o) l = G.objWeight o l := by
    rcases o with B | ⟨m, k⟩
    · exact congrArg (· ^ l) (hcw t B)
    · exact congrArg (fun w : ℝ => w ^ l / (l.factorial : ℝ)) (hmw t m k)
  let i := auxiliaryLiftFirstWindowObjectEmbedding U hn M P root t
  let j := auxiliaryLiftFirstWindowObjectEmbedding U hn N Q root' t
  have cost (o : G.Obj) :
      auxiliaryLiftFirstGasObjectCost U s' (j (e o)) = auxiliaryLiftFirstGasObjectCost U s (i o) := by
    rcases o with B | ⟨m, k⟩
    · have hexcess : (E B).val.val.history.excess = B.val.val.history.excess := by
        have h := hcw 1 B
        change Real.exp (-(1 : ℝ) * (E B).val.val.history.excess) =
          Real.exp (-(1 : ℝ) * B.val.val.history.excess) at h
        have h' := Real.exp_injective h
        linarith
      let hS : S = U.sectorEquiv s := (U.sectorEquiv.apply_symm_apply S).symm
      let hS' : S' = U.sectorEquiv s' := (U.sectorEquiv.apply_symm_apply S').symm
      exact (windowBlockExcess_cast hS' (E B).val).trans
        (hexcess.trans (windowBlockExcess_cast hS B.val).symm)
    · have read (x : G.Lab) (d : G.Mk x) :
          auxiliaryLiftFirstGasObjectCost U s (i (.inr ⟨x, d⟩)) =
            (U.family.mass (some s) (x.elim (fun r => r.1.val) Subtype.val) : ℝ) := by
        cases x <;> rfl
      have read' (x : H.Lab) (d : H.Mk x) :
          auxiliaryLiftFirstGasObjectCost U s' (j (.inr ⟨x, d⟩)) =
            (U.family.mass (some s') (x.elim (fun r => r.1.val) Subtype.val) : ℝ) := by
        cases x <;> rfl
      change auxiliaryLiftFirstGasObjectCost U s' (j (.inr ⟨L m, D m k⟩)) = _
      exact (read' (L m) (D m k)).trans ((congrArg (fun x : ℕ => (x : ℝ)) (hmass m)).trans
        (read m k).symm)
  have overlap (a b : G.Obj) : H.ov (e a) (e b) ↔ G.ov a b := by
    unfold GasData.ov
    rw [foot, foot]
    exact not_congr (Finset.disjoint_map _)
  have valid (g : G.Config) : H.Valid (g.equivMapDomain e) ↔ G.Valid g :=
    window_valid_of_reindex G H E L D hreq hcompat g
  let R := (Finsupp.domCongr (M := ℕ) e).toEquiv
  let F : A ≃ B := R.subtypeEquiv (fun g =>
    and_congr (valid g).symm (window_group_of_reindex G H e overlap g).symm)
  refine ⟨u, hu, href, hp, e, F, fun g => ⟨rfl, ?_, ?_, ?_, ?_⟩⟩
  · change H.pattern (g.val.equivMapDomain e) = (G.pattern g.val).map f.toEmbedding
    apply Finset.ext
    intro p'
    obtain ⟨p, rfl⟩ := f.surjective p'
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [GasData.pattern, Finset.mem_biUnion]
    constructor
    · rintro ⟨o, ho, h⟩
      obtain ⟨a, rfl⟩ := e.surjective o
      rw [foot, Finset.mem_map_equiv, Equiv.symm_apply_apply] at h
      exact ⟨a, by simpa using ho, h⟩
    · rintro ⟨a, ha, h⟩
      exact ⟨e a, by simpa using ha, (foot a).symm ▸ Finset.mem_map_of_mem _ h⟩
  · change H.weight (g.val.equivMapDomain e) = G.weight g.val
    simp only [GasData.weight, valid, Finsupp.prod_equivMapDomain]
    congr 1
    exact Finsupp.prod_congr (fun o _ => weight o (g.val o))
  · change ((g.val.equivMapDomain e).embDomain j).sum
        (fun o k => (k : ℝ) * auxiliaryLiftFirstGasObjectCost U s' o) =
      (g.val.embDomain i).sum (fun o k => (k : ℝ) * auxiliaryLiftFirstGasObjectCost U s o)
    rw [Finsupp.sum_embDomain, Finsupp.sum_embDomain, Finsupp.sum_equivMapDomain]
    exact Finset.sum_congr rfl (fun o _ => congrArg (fun x : ℝ => (g.val o : ℝ) * x) (cost o))
  · exact windowLongSlots_translate_of_reindex U hn v M P root root' t u hu href E e (fun _ => rfl) hI g.val

end
end TiltedIsing.Impl.RG
