-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarFrozenGroups
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarCoefficientAgreement

/-! # Exact planar and torus coefficients in a vertically frozen sector -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

private theorem isGroup_embDomain_iff {A B : Type*} (j : A ↪ B)
    (relA : A → A → Prop) (relB : B → B → Prop)
    (hrel : ∀ a b, relB (j a) (j b) ↔ relA a b) (g : A →₀ ℕ) :
    IsGroup relB (g.embDomain j) ↔ IsGroup relA g := by
  have hsup (a : A) : j a ∈ (g.embDomain j).support ↔ a ∈ g.support := by
    simp only [Finsupp.mem_support_iff, Finsupp.embDomain_apply_self]
  have hmem (b : B) (hb : b ∈ (g.embDomain j).support) : ∃ a ∈ g.support, j a = b := by
    rw [Finsupp.support_embDomain] at hb
    exact Finset.mem_map.mp hb
  have hzero : g.embDomain j ≠ 0 ↔ g ≠ 0 := not_congr Finsupp.embDomain_eq_zero
  constructor
  · intro h
    refine ⟨hzero.mp h.1, ?_⟩
    intro a ha b hb
    let _ : Nonempty A := ⟨a⟩
    let p := Function.invFun j
    have hp : Function.LeftInverse p j := Function.leftInverse_invFun j.injective
    have hstep (r s : B) (hrs : SuppRel relB (g.embDomain j) r s) :
        SuppRel relA g (p r) (p s) := by
      obtain ⟨x, hx, rfl⟩ := hmem r hrs.1
      obtain ⟨y, hy, rfl⟩ := hmem s hrs.2.1
      rw [hp x, hp y]
      exact ⟨hx, hy, (hrel x y).mp hrs.2.2⟩
    have hr := (h.2 (j a) ((hsup a).mpr ha) (j b) ((hsup b).mpr hb)).lift p hstep
    change Relation.ReflTransGen (SuppRel relA g) (p (j a)) (p (j b)) at hr
    rwa [hp a, hp b] at hr
  · intro h
    refine ⟨hzero.mpr h.1, ?_⟩
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := hmem a ha
    obtain ⟨s, hs, rfl⟩ := hmem b hb
    have hstep (x y : A) (hxy : SuppRel relA g x y) :
        SuppRel relB (g.embDomain j) (j x) (j y) := by
      obtain ⟨hx, hy, hxy⟩ := hxy
      exact ⟨(hsup x).mpr hx, (hsup y).mpr hy, (hrel x y).mpr hxy⟩
    exact (h.2 r hr s hs).lift j hstep

section Reindex

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
  (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))

local notation "Sector" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
local notation "A" => AuxiliaryReferenceMark U s₀
private def referenceClosure (m : A) : Finset (PeriodicTile n a b) :=
  auxiliaryLabelClosureTiles U hn M m.1

private theorem referenceDisjoint_iff (m m' : A) :
    Disjoint (referenceClosure U hn M m) (referenceClosure U hn M m') ↔
      Disjoint (auxiliaryReferenceMarkFootprint U s₀ m) (auxiliaryReferenceMarkFootprint U s₀ m') := by
  let ref := interfacePerturbedContactFaces U s₀ (auxiliaryReference (U.sectorEquiv s₀))
  let p (x : A) := interfaceContactClosurePattern U (some s₀) ref x.1
  let f := auxiliaryContactReferenceTile U s₀
  change Disjoint ((referenceWindowCoordinates U hn M) ((p m).map f))
      ((referenceWindowCoordinates U hn M) ((p m').map f)) ↔ _
  have hcast (S R : InterfaceMatchingSector) (h : S = R)
      (X Y : Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)) :
      Disjoint (cast (congrArg (fun T : InterfaceMatchingSector =>
        Finset (PeriodicTile T.n T.Θ₁ T.Θ₂)) h) X)
        (cast (congrArg (fun T : InterfaceMatchingSector =>
          Finset (PeriodicTile T.n T.Θ₁ T.Θ₂)) h) Y) ↔ Disjoint X Y := by
    subst R
    rfl
  have hc := hcast (U.sectorEquiv s₀) Sector (U.sectorEquiv.apply_symm_apply Sector)
    ((p m).map f) ((p m').map f)
  refine hc.trans ((Finset.disjoint_map f).trans ?_)
  change Disjoint (p m) (p m') ↔ Disjoint ((p m).image Subtype.val) ((p m').image Subtype.val)
  exact (Finset.disjoint_image Subtype.val_injective).symm

private theorem referenceConfigTiles_coords (g : A →₀ ℕ) :
    referenceWindowCoordinates U hn M (auxiliaryReferenceGasTiles U s₀ g) =
      g.support.biUnion (referenceClosure U hn M) := by
  let F (S : InterfaceMatchingSector) := Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)
  have hcast (S R : InterfaceMatchingSector) (h : S = R) (G : A → F S) :
      cast (congrArg F h) (g.support.biUnion G) =
        g.support.biUnion (fun x => cast (congrArg F h) (G x)) := by
    subst R
    rfl
  exact hcast (U.sectorEquiv s₀) Sector (U.sectorEquiv.apply_symm_apply Sector)
    (auxiliaryReferenceMarkTiles U s₀)

private def windowMarkEmbedding (P : TorusPartialMatching (diagonalLattice n a b))
    (root : P.liftSupport) : AuxiliaryWindowReferenceMark U hn M P root ↪ A where
  toFun m := ⟨m.1.val, m.2⟩
  inj' := by
    rintro ⟨x, p⟩ ⟨y, q⟩ h
    have he : x = y := Subtype.ext (congrArg Sigma.fst h)
    subst y
    have hp : p = q := eq_of_heq (Sigma.ext_iff.mp h).2
    subst q
    rfl

private theorem auxiliaryReferenceSummands_equiv_local
    (t : ℝ) (W : Finset (PeriodicTile n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hW : P.support = (periodicPatternSupport n a b W : Set _))
    (hP : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (root : P.liftSupport) :
    let Local := AuxiliaryWindowReferenceMark U hn M P root
    let f : Local → Finset (PeriodicTile n a b) := fun m => auxiliaryLabelClosureTiles U hn M m.1.val
    let w : Local → ℝ := fun m => auxiliaryReferenceMarkWeight U s₀ t ⟨m.1.val, m.2⟩
    let Q := {g : Local →₀ ℕ // IsGroup (fun m m' => ¬ Disjoint (f m) (f m')) g ∧
      g.support.biUnion f = W}
    let B := {g : {g : A →₀ ℕ // IsGroup (AuxiliaryReferenceMarkOverlap U s₀) g} //
      auxiliaryReferenceGasTiles U s₀ g.val = (referenceWindowCoordinates U hn M).symm W}
    ∃ e : Q ≃ B, ∀ g, auxiliaryReferenceConfigWeight U s₀ t (e g).val.val =
      g.val.prod (fun m l => w m ^ l / (l.factorial : ℝ)) := by
  intro Local f w Q B
  let E := referenceWindowCoordinates U hn M
  let j := windowMarkEmbedding U hn M P root
  let ov := AuxiliaryReferenceMarkOverlap U s₀
  let rel : Local → Local → Prop := fun m m' => ¬ Disjoint (f m) (f m')
  have hrel (m m' : Local) : ov (j m) (j m') ↔ rel m m' :=
    not_congr (referenceDisjoint_iff U hn M (j m) (j m')).symm
  have htiles (g : Local →₀ ℕ) :
      E (auxiliaryReferenceGasTiles U s₀ (g.embDomain j)) = g.support.biUnion f := by
    rw [referenceConfigTiles_coords, Finsupp.support_embDomain]
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_map, f, j]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, h⟩
      exact ⟨m, hm, h⟩
    · rintro ⟨m, hm, h⟩
      exact ⟨_, ⟨m, hm, rfl⟩, h⟩
  let k (g : Q) : B := ⟨⟨g.val.embDomain j,
      (isGroup_embDomain_iff j rel ov hrel g.val).mpr g.property.1⟩,
    E.eq_symm_apply.mpr ((htiles g.val).trans g.property.2)⟩
  have hk : Function.Bijective k := by
    constructor
    · intro g h e
      exact Subtype.ext (Finsupp.embDomain_injective j (congrArg (fun z : B => z.val.val) e))
    · intro g
      have hu : g.val.val.support.biUnion (referenceClosure U hn M) = W :=
        (referenceConfigTiles_coords U hn M g.val.val).symm.trans
          ((congrArg E g.property).trans (E.apply_symm_apply _))
      obtain ⟨c, hc⟩ : g.val.val ∈ Set.range (Finsupp.embDomain j) := by
        apply (Finsupp.mem_range_embDomain_iff j g.val.val).mpr
        intro m hm
        have h : auxiliaryLabelClosureTiles U hn M m.1 ⊆ W := by
          rw [← hu]
          exact fun q hq => Finset.mem_biUnion.mpr ⟨m, hm, hq⟩
        let x : InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root :=
          ⟨m.1, auxiliaryLabelOverPattern_of_closureTiles_subset U hn M W P hW hP root m.1 h⟩
        exact ⟨⟨x, m.2⟩, rfl⟩
      have hgroup := (isGroup_embDomain_iff j rel ov hrel c).mp (hc.symm ▸ g.val.property)
      have hpat : c.support.biUnion f = W := (htiles c).symm.trans
        ((congrArg (fun d => E (auxiliaryReferenceGasTiles U s₀ d)) hc).trans
          ((congrArg E g.property).trans (E.apply_symm_apply _)))
      exact ⟨⟨c, hgroup, hpat⟩, Subtype.ext (Subtype.ext hc)⟩
  exact ⟨Equiv.ofBijective k hk, fun _ => Finsupp.prod_embDomain⟩

end Reindex

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)
variable (φ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))

local notation "H" => auxiliaryLiftFirstPlanarWindowGas U φ T
local notation "π" => projectPeriodicTile n a b
local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm S₀

/-- The embedded planar summands over a vertically frozen reference are
in weighted bijection with the exact reference-only torus groups. -/
theorem auxiliaryLiftFirst_planarSummand_equiv_frozenTile
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (hz : lozengeCount n a b M 2 = 0)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    let B := {g : {g : AuxiliaryReferenceMark U s₀ →₀ ℕ //
      IsGroup (AuxiliaryReferenceMarkOverlap U s₀) g} //
      auxiliaryReferenceGasTiles U s₀ g.val = (referenceWindowCoordinates U hn M).symm (T.image π)}
    ∃ e : AuxiliaryLiftFirstPlanarSummand U φ T t β L R ≃ B,
      ∀ g, auxiliaryReferenceConfigWeight U s₀ t (e g).val.val =
        ∏ a ∈ g.val, (H t).weight a.val.val := by
  intro B
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarReferenceMarkEquiv U hn M P hP hM root ht
    φ T hT hedge hmatch hφ
  obtain ⟨f, hf⟩ := auxiliaryLiftFirst_planarFrozenSummand_equiv_referenceMarks U φ T
    (S := S₀) hz P root hφ hT t β L R
  let A := AuxiliaryWindowReferenceMark U hn M P root
  let B := AuxiliaryLiftFirstPlanarWindowReferenceMark U φ T
  let j := auxiliaryLiftFirstPlanarReferenceMarkEmbedding U φ T
  let pf (b : B) := auxiliaryLiftFirstPlanarMarkFootprint U φ T (.inl b)
  let tf (m : A) := auxiliaryLabelClosureTiles U hn M m.1.val
  let w (m : A) := auxiliaryReferenceMarkWeight U s₀ t ⟨m.1.val, m.2⟩
  have hj (b : B) : (H t).foot (j b) = pf b := rfl
  have hpf (b : B) : pf b ⊆ T := Finset.filter_subset _ _
  have hproject (m : A) : (pf (e m)).image π = tf m := (he m).1
  have hov (m m' : A) :
      (¬ Disjoint (tf m) (tf m')) ↔ (H t).ov (j (e m)) (j (e m')) := by
    change (¬ Disjoint (tf m) (tf m')) ↔
      ¬ Disjoint ((H t).foot (j (e m))) ((H t).foot (j (e m')))
    rw [hj, hj, ← hproject m, ← hproject m']
    apply not_congr
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro h x hx hx'
      exact h (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hx')
    · intro h y hy hy'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x', hx', heq⟩ := Finset.mem_image.mp hy'
      obtain rfl := hinj (hpf _ hx') (hpf _ hx) heq
      exact h hx hx'
  let E := (Finsupp.domCongr (M := ℕ) e).toEquiv
  have hE (g : A →₀ ℕ) : E g = g.embDomain e.toEmbedding := by
    change g.equivMapDomain e = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]
    rfl
  have hg (g : A →₀ ℕ) :
      IsGroup (H t).ov ((E g).embDomain j) ↔ IsGroup (fun m m' => ¬ Disjoint (tf m) (tf m')) g := by
    rw [hE, ← Finsupp.embDomain_trans_apply]
    exact isGroup_embDomain_iff (e.toEmbedding.trans j) _ _ (fun m m' => (hov m m').symm) g
  have hp (g : A →₀ ℕ) :
      ((H t).pattern ((E g).embDomain j)).image π = g.support.biUnion tf := by
    rw [hE, ← Finsupp.embDomain_trans_apply]
    ext q
    simp only [GasData.pattern, Finsupp.support_embDomain, Finset.mem_image,
      Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨x, ⟨_, ⟨m, hm, rfl⟩, hx⟩, hq⟩
      exact ⟨m, hm, hproject m ▸ Finset.mem_image.mpr ⟨x, hx, hq⟩⟩
    · rintro ⟨m, hm, hq⟩
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp ((hproject m).symm ▸ hq)
      exact ⟨x, ⟨j (e m), ⟨m, hm, rfl⟩, hx⟩, heq⟩
  have hpattern (g : A →₀ ℕ) :
      (H t).pattern ((E g).embDomain j) = T ↔ g.support.biUnion tf = T.image π := by
    rw [← hp]
    refine ⟨congrArg (Finset.image π), fun h => ?_⟩
    have hsub : (H t).pattern ((E g).embDomain j) ⊆ T := by
      intro q hq
      simp only [GasData.pattern, Finset.mem_biUnion] at hq
      obtain ⟨o, ho, hqo⟩ := hq
      rw [Finsupp.support_embDomain] at ho
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ho
      exact hpf b hqo
    apply Finset.Subset.antisymm hsub
    intro q hq
    have hi := Finset.mem_image_of_mem π hq
    rw [← h] at hi
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hi
    exact hinj (hsub hp) hq heq ▸ hp
  let D := {g : A →₀ ℕ // IsGroup (fun m m' => ¬ Disjoint (tf m) (tf m')) g ∧
    g.support.biUnion tf = T.image π}
  let F := {g : B →₀ ℕ // IsGroup (H t).ov (g.embDomain j) ∧ (H t).pattern (g.embDomain j) = T}
  let re : D ≃ F := E.subtypeEquiv (fun g => and_congr (hg g).symm (hpattern g).symm)
  let k := re.trans f
  obtain ⟨eTor, hTor⟩ := auxiliaryReferenceSummands_equiv_local U hn M t _ P hQ hP root
  have hweight (g : D) :
      (∏ a ∈ (k g).val, (H t).weight a.val.val) =
        g.val.prod (fun m l => w m ^ l / (l.factorial : ℝ)) := by
    rw [show k g = f (re g) from rfl, hf]
    change (H t).weight ((E g.val).embDomain j) = _
    have noBlock : IsEmpty (H 0).Comp := by
      have hempty := auxiliaryLiftFirst_planarNormalizedBlock_empty_of_vertical_count_zero
        (S := S₀) hz P root hφ
      exact ⟨fun b => hempty.false ⟨b.val, fun C => hT ▸ b.property C⟩⟩
    have valid (g : (H t).Config) : (H t).Valid g :=
      ⟨fun B => (noBlock.false B).elim, fun B => (noBlock.false B).elim,
        fun _ _ B => (noBlock.false B).elim⟩
    rw [hE, GasData.weight, ite_eq_left (valid _), Finsupp.prod_embDomain, Finsupp.prod_embDomain]
    exact Finset.prod_congr rfl fun m _ => (he m).2 t (g.val m)
  refine ⟨k.symm.trans eTor, fun g => ?_⟩
  change auxiliaryReferenceConfigWeight U s₀ t (eTor (k.symm g)).val.val = _
  rw [hTor, ← hweight (k.symm g), Equiv.apply_symm_apply]

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]).
-- A connected embedded sheet over a vertically frozen reference
-- has the same signed coefficient as every containing torus matching.
theorem auxiliaryLiftFirst_planarCoefficient_eq_on_matching_of_frozenReference
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (hz : lozengeCount n a b M 2 = 0)
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (N : HoneycombTorusMatching (diagonalLattice n a b))
    (hN : T.image π ⊆ canonicalMatchingTiles N) :
    auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
      auxiliaryLiftFirstCoefficientOnTorus U hn N t β L hL R hR (T.image π) := by
  have hc : ((honeycombTorus n a b).induce
      (periodicPatternSupport n a b (T.image π) : Set _)).Connected := by
    rw [← hQ]
    exact hP
  rw [← auxiliaryLiftFirstCoefficientOnTorus_eq_of_commonWindow U hn M N t β hβ L hL R hR
    (T.image π) hmatch hN hc]
  have frozen : ¬ AuxiliarySectorVerticalActive (U.sectorEquiv s₀) := by
    rw [U.sectorEquiv.apply_symm_apply S₀]
    change ¬ 0 < lozengeCount n a b M 2
    rw [hz]
    exact Nat.lt_irrefl 0
  unfold auxiliaryLiftFirstCoefficientOnTorus
  dsimp only
  rw [ite_eq_right frozen, auxiliaryReferenceCoefficientOnTorus, auxiliaryReferenceTileCoefficient_eq_groupSum]
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarSummand_equiv_frozenTile U hn M P root φ T
    hP hM ht hT hedge hmatch hinj hφ hQ hz t β L R
  unfold auxiliaryLiftFirstPlanarCoefficient
  rw [← e.tsum_eq]
  exact tsum_congr fun g => (he g).symm

/-- The frozen reference reindexing preserves the absolute weights of
individual labelled groups, including their multiplicity factorials. -/
theorem auxiliaryLiftFirst_planarAbsoluteSum_eq_frozenTile
    (hP : ((quotientHoneycomb _).induce P.support).Connected)
    (hM : P.ContainedIn (honeycombTorusMatchingEquiv n a b hn M))
    (ht : P.componentStabilizer root = ⊥)
    (hT : (triangleSupport T : Set HexVertex) = P.liftComponent root)
    (hedge : ∀ e ∈ T, honeycomb.Adj e.1 e.2)
    (hmatch : T.image π ⊆ canonicalMatchingTiles M)
    (hinj : Set.InjOn π (T : Set _))
    (hφ : ∀ c, MeetsW (P.liftComponent root) c → φ.spin c = auxiliaryReference S₀ c)
    (hQ : P.support = periodicPatternSupport n a b (T.image π))
    (hz : lozengeCount n a b M 2 = 0)
    (t β : ℝ) (L : ℕ) (R : ℝ) :
    let B := {g : {g : AuxiliaryReferenceMark U s₀ →₀ ℕ //
      IsGroup (AuxiliaryReferenceMarkOverlap U s₀) g} //
      auxiliaryReferenceGasTiles U s₀ g.val = (referenceWindowCoordinates U hn M).symm (T.image π)}
    auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R =
      ∑' g : B, ENNReal.ofReal |auxiliaryReferenceConfigWeight U s₀ t g.val.val| := by
  intro B
  obtain ⟨e, he⟩ := auxiliaryLiftFirst_planarSummand_equiv_frozenTile U hn M P root φ T
    hP hM ht hT hedge hmatch hinj hφ hQ hz t β L R
  unfold auxiliaryLiftFirstPlanarAbsoluteSum
  rw [← e.tsum_eq]
  exact tsum_congr fun g => congrArg (fun r : ℝ => ENNReal.ofReal |r|) (he g).symm

end
end TiltedIsing.Impl.RG
