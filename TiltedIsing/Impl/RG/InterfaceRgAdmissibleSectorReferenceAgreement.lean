-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCommonWindow
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorReferenceCoefficient

/-! # Agreement of the signed reference-only coefficient on a common window -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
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
    letI : Nonempty A := ⟨a⟩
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

/-- Change the tile coordinates of the sector named by the actual matching. -/
def referenceWindowCoordinates :
    Finset (PeriodicTile (U.sectorEquiv s₀).n (U.sectorEquiv s₀).Θ₁ (U.sectorEquiv s₀).Θ₂) ≃
      Finset (PeriodicTile n a b) :=
  let F (S : InterfaceMatchingSector) := Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)
  let h : F (U.sectorEquiv s₀) = F Sector := congrArg F (U.sectorEquiv.apply_symm_apply Sector)
  Equiv.cast h

/-- The reference-only coefficient on the actual matching, using the
fixed common quotient-tile coordinates. -/
def auxiliaryReferenceCoefficientOnTorus (t : ℝ) (W : Finset (PeriodicTile n a b)) : ℝ :=
  auxiliaryReferenceTileCoefficient U s₀ t ((referenceWindowCoordinates U hn M).symm W)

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

private theorem auxiliaryReferenceCoefficientOnTorus_eq_local
    (t : ℝ) (W : Finset (PeriodicTile n a b))
    (P : TorusPartialMatching (diagonalLattice n a b))
    (hW : P.support = (periodicPatternSupport n a b W : Set _))
    (hP : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected)
    (root : P.liftSupport) :
    let Local := AuxiliaryWindowReferenceMark U hn M P root
    let f : Local → Finset (PeriodicTile n a b) := fun m => auxiliaryLabelClosureTiles U hn M m.1.val
    let w : Local → ℝ := fun m => auxiliaryReferenceMarkWeight U s₀ t ⟨m.1.val, m.2⟩
    auxiliaryReferenceCoefficientOnTorus U hn M t W =
      ∑' g : {g : Local →₀ ℕ // IsGroup (fun m m' => ¬ Disjoint (f m) (f m')) g ∧
        g.support.biUnion f = W}, g.val.prod (fun m l => w m ^ l / (l.factorial : ℝ)) := by
  intro Local f w
  let E := referenceWindowCoordinates U hn M
  let j := windowMarkEmbedding U hn M P root
  let ov := AuxiliaryReferenceMarkOverlap U s₀
  let rel : Local → Local → Prop := fun m m' => ¬ Disjoint (f m) (f m')
  let Q := {g : Local →₀ ℕ // IsGroup rel g ∧ g.support.biUnion f = W}
  let B := {g : {g : A →₀ ℕ // IsGroup ov g} // auxiliaryReferenceGasTiles U s₀ g.val = E.symm W}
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
  let e := Equiv.ofBijective k hk
  rw [auxiliaryReferenceCoefficientOnTorus, auxiliaryReferenceTileCoefficient_eq_groupSum]
  change (∑' g : B, auxiliaryReferenceConfigWeight U s₀ t g.val.val) = _
  rw [← e.tsum_eq (fun g : B => auxiliaryReferenceConfigWeight U s₀ t g.val.val)]
  exact tsum_congr fun g => Finsupp.prod_embDomain

end Reindex

/-- All actual reference-only coefficients agree across matchings containing
the same connected diagonal pattern, with arbitrary signed contacts.
The reindexing carries the natural multiplicity of every mark and the
corresponding factorial in the group activity (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem auxiliaryReferenceCoefficientOnTorus_eq_of_commonWindow {C₀ : ℕ} (U : InterfacePerturbation C₀)
    {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (W : Finset (PeriodicTile n a b))
    (hM : W ⊆ canonicalMatchingTiles M) (hN : W ⊆ canonicalMatchingTiles N)
    (hconn : ((honeycombTorus n a b).induce (periodicPatternSupport n a b W : Set _)).Connected)
    (t : ℝ) :
    auxiliaryReferenceCoefficientOnTorus U hn M t W = auxiliaryReferenceCoefficientOnTorus U hn N t W := by
  obtain ⟨P, root, hW, e, he⟩ := auxiliaryCommonWindow_referenceMarkReindex U hn M N W hM hN hconn t
  have hP : ((quotientHoneycomb (diagonalLattice n a b)).induce P.support).Connected := hW.symm ▸ hconn
  rw [auxiliaryReferenceCoefficientOnTorus_eq_local U hn M t W P hW hP root,
    auxiliaryReferenceCoefficientOnTorus_eq_local U hn N t W P hW hP root]
  dsimp only
  let s (A : HoneycombTorusMatching (diagonalLattice n a b)) :=
    U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn A)
  let L (A : HoneycombTorusMatching (diagonalLattice n a b)) := AuxiliaryWindowReferenceMark U hn A P root
  let f (A) (m : L A) := auxiliaryLabelClosureTiles U hn A m.1.val
  let w (A) (m : L A) := auxiliaryReferenceMarkWeight U (s A) t ⟨m.1.val, m.2⟩
  let F A := {g : L A →₀ ℕ // IsGroup (fun m m' => ¬ Disjoint (f A m) (f A m')) g ∧
    g.support.biUnion (f A) = W}
  have hf (m : L M) : f N (e m) = f M m := (he m).1
  have hw (m : L M) : w N (e m) = w M m := (he m).2
  have hm (g : L M →₀ ℕ) : (g.embDomain e.toEmbedding).support.biUnion (f N) =
      g.support.biUnion (f M) := by
    rw [Finsupp.support_embDomain]
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, h⟩
      exact ⟨m, hm, hf m ▸ h⟩
    · rintro ⟨m, hm, h⟩
      exact ⟨e m, ⟨m, hm, rfl⟩, (hf m).symm ▸ h⟩
  have hgroup (g : L M →₀ ℕ) :
      IsGroup (fun m m' => ¬ Disjoint (f N m) (f N m')) (g.embDomain e.toEmbedding) ↔
        IsGroup (fun m m' => ¬ Disjoint (f M m) (f M m')) g :=
    isGroup_embDomain_iff e.toEmbedding _ _ (fun m m' => by
      change (¬ Disjoint (f N (e m)) (f N (e m'))) ↔ _
      rw [hf m, hf m']) g
  let E := (Finsupp.domCongr (M := ℕ) e).toEquiv
  have hE (g : L M →₀ ℕ) : E g = g.embDomain e.toEmbedding := by
    change g.equivMapDomain e = _
    rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain]
    rfl
  let re : F M ≃ F N := E.subtypeEquiv fun g => by
    change (IsGroup _ g ∧ g.support.biUnion (f M) = W) ↔
      IsGroup _ (E g) ∧ (E g).support.biUnion (f N) = W
    rw [hE, hgroup, hm]
  change (∑' g : F M, g.val.prod (fun m l => w M m ^ l / (l.factorial : ℝ))) =
    ∑' g : F N, g.val.prod (fun m l => w N m ^ l / (l.factorial : ℝ))
  rw [← re.tsum_eq (fun g : F N => g.val.prod (fun m l => w N m ^ l / (l.factorial : ℝ)))]
  apply tsum_congr
  intro g
  change _ = (E g.val).prod _
  rw [hE, Finsupp.prod_embDomain]
  exact Finset.prod_congr rfl fun m _ => by
    change w M m ^ (g.val m) / ((g.val m).factorial : ℝ) =
      w N (e m) ^ (g.val m) / ((g.val m).factorial : ℝ)
    rw [hw m]

/-- On a common pattern without horizontal tiles, the actual signed
auxiliary RG coefficients agree across all containing matchings. In
particular this compares the active inverse-step sector with the
reference-only sector on patterns that occur in both. -/
theorem auxiliaryRgSectorCoefficient_eq_of_no_horizontalTile {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b))
    (β : ℝ) (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) :
    let W := hmsosRgPattern T n a b hΛ P.val
    let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
    let s' := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn N)
    W ⊆ canonicalMatchingTiles M → W ⊆ canonicalMatchingTiles N → (∀ q ∈ W, q.2 ≠ 2) →
    ∀ (hM : rgPeriodLattice T.basis =
      diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂)
      (hN : rgPeriodLattice T.basis =
      diagonalLattice (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂),
    auxiliaryRgSectorCoefficient U s β L hL R hR t T hM P =
      auxiliaryRgSectorCoefficient U s' β L hL R hR t T hN P := by
  intro W s s' hWM hWN hno hM hN
  have compare (A : HoneycombTorusMatching (diagonalLattice n a b))
      (hA : W ⊆ canonicalMatchingTiles A)
      : let q := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn A)
        ∀ (he : rgPeriodLattice T.basis =
          diagonalLattice (U.sectorEquiv q).n (U.sectorEquiv q).Θ₁ (U.sectorEquiv q).Θ₂),
        auxiliaryRgSectorCoefficient U q β L hL R hR t T he P =
          auxiliaryReferenceCoefficientOnTorus U hn A t W := by
    intro q he
    let F (S : InterfaceMatchingSector) := Finset (PeriodicTile S.n S.Θ₁ S.Θ₂)
    let S := interfaceMatchingSectorOf n a b hn A
    have hcast (Q : InterfaceMatchingSector) (eq : Q = S)
        (hq : rgPeriodLattice T.basis = diagonalLattice Q.n Q.Θ₁ Q.Θ₂) :
        let X := hmsosRgPattern T Q.n Q.Θ₁ Q.Θ₂ hq P.val
        X ⊆ canonicalMatchingTiles Q.matching ∧ (∀ r ∈ X, r.2 ≠ 2) ∧
          cast (congrArg F eq) X = W := by
      subst Q
      exact ⟨hA, hno, rfl⟩
    obtain ⟨hWA, hnoA, hc⟩ := hcast (U.sectorEquiv q) (U.sectorEquiv.apply_symm_apply S) he
    rw [auxiliaryRgSectorCoefficient_eq_reference_of_no_horizontalTile U q β hB L hL R hR
      t T he P hWA hnoA]
    unfold auxiliaryReferenceCoefficientOnTorus
    congr 1
    exact (referenceWindowCoordinates U hn A).eq_symm_apply.mpr hc
  rw [compare M hWM hM, compare N hWN hN]
  exact auxiliaryReferenceCoefficientOnTorus_eq_of_commonWindow U hn M N W hWM hWN
    (hmsosRgPattern_connected T n a b hΛ P) t

/-- The actual auxiliary coefficients agree on every pattern shared with
a zero-vertical matching. The absence of a horizontal tile is derived from
membership in that matching (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem auxiliaryRgSectorCoefficient_eq_of_noVertical {C₀ : ℕ}
    (U : InterfacePerturbation C₀) {n a b : ℕ+} (hn : 3 ≤ (n : ℕ))
    (M N : HoneycombTorusMatching (diagonalLattice n a b)) (hz : lozengeCount n a b N 2 = 0)
    (β : ℝ) (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (T : RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
    (P : RGTorusPattern T) :
    let W := hmsosRgPattern T n a b hΛ P.val
    let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
    let s' := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn N)
    W ⊆ canonicalMatchingTiles M → W ⊆ canonicalMatchingTiles N →
    ∀ (hM : rgPeriodLattice T.basis =
      diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂)
      (hN : rgPeriodLattice T.basis =
      diagonalLattice (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂),
    auxiliaryRgSectorCoefficient U s β L hL R hR t T hM P =
      auxiliaryRgSectorCoefficient U s' β L hL R hR t T hN P := by
  intro W s s' hWM hWN hM hN
  apply auxiliaryRgSectorCoefficient_eq_of_no_horizontalTile U hn M N β hB L hL R hR t T hΛ P
    hWM hWN _ hM hN
  intro q hq hor
  obtain ⟨hc, ho⟩ := canonicalMatchingTiles_spec N q (hWN hq)
  have he : q.1 = (q.1.1, true) := Prod.ext rfl hc
  exact lozengeCount_zero_no_label n a b N 2 hz q.1.1
    ((congrArg N.orientation he).symm.trans (ho.symm.trans hor))

/-! ## Zero-vertical branch of auxiliary coefficient agreement

```lean
theorem auxiliaryRgSectorCoefficient_eq_of_noVertical {C₀ : ℕ}
 (U: InterfacePerturbation C₀) {n a b: ℕ+} (hn: 3 ≤ (n: ℕ))
 (M N: HoneycombTorusMatching (diagonalLattice n a b)) (hz: lozengeCount n a b N 2 = 0)
 (β : ℝ) (hB: 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
 (L: ℕ) (hL: 2 ≤ L) (R: ℝ) (hR: 2 ≤ R) (t: ℝ)
 (T: RGTorusShape) (hΛ : rgPeriodLattice T.basis = diagonalLattice n a b)
 (P: RGTorusPattern T):
 let W := hmsosRgPattern T n a b hΛ P.val
 let s := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
 let s' := U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn N)
 W ⊆ canonicalMatchingTiles M → W ⊆ canonicalMatchingTiles N →
 ∀ (hM: rgPeriodLattice T.basis =
 diagonalLattice (U.sectorEquiv s).n (U.sectorEquiv s).Θ₁ (U.sectorEquiv s).Θ₂)
 (hN: rgPeriodLattice T.basis =
 diagonalLattice (U.sectorEquiv s').n (U.sectorEquiv s').Θ₁ (U.sectorEquiv s').Θ₂),
 auxiliaryRgSectorCoefficient U s β L hL R hR t T hM P =
 auxiliaryRgSectorCoefficient U s' β L hL R hR t T hN P
```

* Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] quantifies over a connected partial matching and two
 matchings containing it. Here `P` is a connected `RGTorusPattern`, the
 two matchings are `M` and `N`, and each containment is imposed on its
 actual quotient tile window `W`.
* the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`] gives the inactive-step convention. The branch hypothesis
 `hz` is the vanishing count of orientation 2 of `N`.
* Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`] and fix the interface history budget. This branch
 comparison is in the large-β regime `2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β`,
 at arbitrary admitted enlargement scales `L` and `R` and weight
 temperature `t`.
* Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`] identifies the signed sums. The equality compares the
 actual `auxiliaryRgSectorCoefficient` in the two matching sectors.
 Both periods are identified with the same diagonal torus through
 `hΛ`, `hM`, and `hN`.
-/

end
end TiltedIsing.Impl.RG
