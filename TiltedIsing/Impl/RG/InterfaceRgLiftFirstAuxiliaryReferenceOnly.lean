-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryCoefficientCoordinates
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorReferenceCoefficient
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkCover

/-! # Reference-only configurations of the revised auxiliary gas -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Filter Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- A reference mark has one object in the normalized gas, with its original label
and incidence. The map keeps multiplicities when extended by `Finsupp.embDomain`. -/
def auxiliaryLiftFirstReferenceMarkEmbedding :
    AuxiliaryReferenceMark U s ↪ (auxiliaryLiftFirstNormalizedGasData U s 0).Obj where
  toFun m := Sum.inr ⟨Sum.inl m, PUnit.unit⟩
  inj' := by
    intro a b h
    exact Sum.inl.inj (congrArg Sigma.fst (Sum.inr.inj h))

/-- The inclusion of the reference-only configurations preserves their
actual activity, including the incidence denominator and multiplicity factorial. -/
theorem auxiliaryLiftFirstReferenceMarkEmbedding_valid_weight
    (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    let e := auxiliaryLiftFirstReferenceMarkEmbedding U s
    (auxiliaryLiftFirstNormalizedGasData U s t).Valid (c.embDomain e) ∧
      (auxiliaryLiftFirstNormalizedGasData U s t).weight (c.embDomain e) = auxiliaryReferenceConfigWeight U s t c := by
  intro e
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  have hzero (B : G.Comp) : c.embDomain e (Sum.inl B) = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨m, h⟩
    change (Sum.inr ⟨Sum.inl m, PUnit.unit⟩ : G.Obj) = Sum.inl B at h
    cases h
  have hv : G.Valid (c.embDomain e) := by
    refine ⟨fun B => by simp [hzero B], fun B _ h => (h (hzero B)).elim, ?_⟩
    rintro ⟨m | x, d⟩ h B hB
    · exact (Finset.notMem_empty _ hB).elim
    · have hz : c.embDomain e (Sum.inr ⟨Sum.inr x, d⟩) = 0 := by
        apply Finsupp.embDomain_of_notMem_range
        rintro ⟨m, h⟩
        change (Sum.inr ⟨Sum.inl m, PUnit.unit⟩ : G.Obj) = Sum.inr ⟨Sum.inr x, d⟩ at h
        have he := Sum.inr.inj h
        have hf : (Sum.inl m : G.Lab) = Sum.inr x := congrArg Sigma.fst he
        cases hf
      exact (h hz).elim
  refine ⟨hv, ?_⟩
  change G.weight (c.embDomain e) = _
  rw [GasData.weight, ite_eq_left hv, Finsupp.prod_embDomain]
  rfl

/-- Inclusion of reference-only configurations preserves the group condition:
the original relation is the restriction of actual normalized-gas overlap
to the included marks (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryLiftFirstReferenceMarkEmbedding_isGroup_iff
    (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    IsGroup (auxiliaryLiftFirstNormalizedGasData U s t).ov
      (c.embDomain (auxiliaryLiftFirstReferenceMarkEmbedding U s)) ↔
        IsGroup (AuxiliaryReferenceMarkOverlap U s) c := by
  let e := auxiliaryLiftFirstReferenceMarkEmbedding U s
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let d := c.embDomain e
  have hsupport (m : AuxiliaryReferenceMark U s) : e m ∈ d.support ↔ m ∈ c.support := by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    rw [show d (e m) = c m from Finsupp.embDomain_apply_self e c m]
  have horbit (o : G.Obj) (ho : o ∈ d.support) : ∃ m ∈ c.support, e m = o := by
    have h : d.support = c.support.map e := Finsupp.support_embDomain e c
    rw [h] at ho
    exact Finset.mem_map.mp ho
  have hnonzero : d ≠ 0 ↔ c ≠ 0 := not_congr Finsupp.embDomain_eq_zero
  constructor
  · intro hd
    refine ⟨hnonzero.mp hd.1, ?_⟩
    intro a ha b hb
    letI : Nonempty (AuxiliaryReferenceMark U s) := ⟨a⟩
    let p := Function.invFun e
    have hp : Function.LeftInverse p e := Function.leftInverse_invFun e.injective
    have hre (o₁ o₂ : G.Obj) (h : SuppRel G.ov d o₁ o₂) :
        SuppRel (AuxiliaryReferenceMarkOverlap U s) c (p o₁) (p o₂) := by
      obtain ⟨m, hm, rfl⟩ := horbit o₁ h.1
      obtain ⟨m', hm', rfl⟩ := horbit o₂ h.2.1
      rw [hp m, hp m']
      exact ⟨hm, hm', h.2.2⟩
    have h := (hd.2 (e a) ((hsupport a).mpr ha) (e b) ((hsupport b).mpr hb)).lift p hre
    change Relation.ReflTransGen (SuppRel (AuxiliaryReferenceMarkOverlap U s) c)
      (p (e a)) (p (e b)) at h
    rwa [hp a, hp b] at h
  · intro hc
    refine ⟨hnonzero.mpr hc.1, ?_⟩
    intro a ha b hb
    obtain ⟨m, hm, rfl⟩ := horbit a ha
    obtain ⟨m', hm', rfl⟩ := horbit b hb
    have hre (r r' : AuxiliaryReferenceMark U s)
        (h : SuppRel (AuxiliaryReferenceMarkOverlap U s) c r r') :
        SuppRel G.ov d (e r) (e r') :=
      ⟨(hsupport r).mpr h.1, (hsupport r').mpr h.2.1, h.2.2⟩
    exact (hc.2 m hm m' hm').lift e hre

/-- Inclusion of a reference configuration preserves its actual quotient
tile pattern, including the closure of each mark's projected carrier. -/
theorem auxiliaryLiftFirstReferenceMarkEmbedding_tiles
    (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    auxiliaryLiftFirstGasPatternTiles U s t (c.embDomain (auxiliaryLiftFirstReferenceMarkEmbedding U s)) =
      auxiliaryReferenceGasTiles U s c := by
  let e := auxiliaryLiftFirstReferenceMarkEmbedding U s
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let ref := interfacePerturbedContactFaces U s (auxiliaryReference (U.sectorEquiv s))
  let A (m : AuxiliaryReferenceMark U s) := interfaceContactClosurePattern U (some s) ref m.1
  let tile := auxiliaryContactReferenceTile U s
  have hp : G.pattern (c.embDomain e) = c.support.biUnion (fun m => (A m).image Subtype.val) := by
    unfold GasData.pattern
    rw [Finsupp.support_embDomain]
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hq⟩
      exact ⟨m, hm, hq⟩
    · rintro ⟨m, hm, hq⟩
      exact ⟨e m, ⟨m, hm, rfl⟩, hq⟩
  unfold auxiliaryLiftFirstGasPatternTiles auxiliaryReferenceGasTiles
  change ((G.pattern (c.embDomain e)).subtype (· ∈ ref)).map tile =
    c.support.biUnion (fun m => (A m).map tile)
  rw [hp]
  ext q
  simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨p, ⟨m, hm, r, hr, he⟩, rfl⟩
    exact ⟨m, hm, r, hr, congrArg tile (Subtype.ext he)⟩
  · rintro ⟨m, hm, r, hr, rfl⟩
    exact ⟨r, ⟨m, hm, r, hr, rfl⟩, rfl⟩

private theorem refMark_cost_and_pattern (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    let e := auxiliaryLiftFirstReferenceMarkEmbedding U s
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    G.pattern (c.embDomain e) = c.support.biUnion (auxiliaryReferenceMarkFootprint U s) ∧
      auxiliaryLiftFirstGasCost U s (c.embDomain e) =
        ∑ m ∈ c.support, (c m : ℝ) * U.family.mass (some s) m.1 := by
  intro e G
  refine ⟨?_, ?_⟩
  · unfold GasData.pattern
    rw [Finsupp.support_embDomain]
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, hq⟩
      exact ⟨m, hm, hq⟩
    · rintro ⟨m, hm, hq⟩
      exact ⟨e m, ⟨m, hm, rfl⟩, hq⟩
  · unfold auxiliaryLiftFirstGasCost
    rw [Finsupp.support_embDomain, Finset.sum_map]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [Finsupp.embDomain_apply_self]
    rfl

local notation "M" => U.sectorEquiv s
local notation "Tiles" => PeriodicTile (InterfaceMatchingSector.n M)
  (InterfaceMatchingSector.Θ₁ M) (InterfaceMatchingSector.Θ₂ M)

/-- When the history budget dominates the mark carrier bound, the source
high-cost test leaves every reference-mark configuration unchanged. -/
theorem auxiliaryLiftFirstReferenceMarks_enlargedTiles_eq
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR
      (c.embDomain (auxiliaryLiftFirstReferenceMarkEmbedding U s)) =
    auxiliaryReferenceGasTiles U s c := by
  let g := c.embDomain (auxiliaryLiftFirstReferenceMarkEmbedding U s)
  obtain ⟨hp, hc⟩ := refMark_cost_and_pattern U s t c
  have high : (((auxiliaryLiftFirstNormalizedGasData U s t).pattern g).card : ℝ) ≤
      interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g := by
    change _ ≤ _
    rw [hp, hc]
    calc
      _ ≤ ∑ m ∈ c.support, ((auxiliaryReferenceMarkFootprint U s m).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ m ∈ c.support, interfaceHistoryBudget β *
          ((c m : ℝ) * U.family.mass (some s) m.1) := by
        apply Finset.sum_le_sum
        intro m hm
        have hcard : (auxiliaryReferenceMarkFootprint U s m).card ≤
            2 * C₀ * U.family.mass (some s) m.1 :=
          Finset.card_image_le.trans (auxiliaryContactClosurePattern_card_le U s m.1)
        have hmul : (U.family.mass (some s) m.1 : ℝ) ≤
            (c m : ℝ) * U.family.mass (some s) m.1 := by
          have h : (1 : ℝ) ≤ c m := by
            exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)
        exact (by exact_mod_cast hcard : ((auxiliaryReferenceMarkFootprint U s m).card : ℝ) ≤
          2 * (C₀ : ℝ) * U.family.mass (some s) m.1).trans
          (mul_le_mul hβ hmul (Nat.cast_nonneg _) (interfaceHistoryBudget_nonneg β))
      _ = _ := (Finset.mul_sum ..).symm
  have he : auxiliaryLiftFirstEnlargedWindow U s t β L hL R hR g =
      (auxiliaryLiftFirstNormalizedGasData U s t).pattern g :=
    (auxiliaryLiftFirstGas_exists_enlargedWindow U s t β g L hL R hR).choose_spec.2.2.1 high
  unfold auxiliaryLiftFirstEnlargedTiles
  rw [he]
  exact auxiliaryLiftFirstReferenceMarkEmbedding_tiles U s t c

private theorem only_reference_of_supported_on_frozen
    (t : ℝ) (hM : AuxiliarySectorVerticalActive M)
    (N : HoneycombTorusMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (hz : lozengeCount (M).n (M).Θ₁ (M).Θ₂ N 2 = 0)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (hg : (auxiliaryLiftFirstNormalizedGasData U s t).Valid g)
    (hw : auxiliaryLiftFirstGasPatternTiles U s t g ⊆ canonicalMatchingTiles N) :
    ∃ c : AuxiliaryReferenceMark U s →₀ ℕ,
      c.embDomain (auxiliaryLiftFirstReferenceMarkEmbedding U s) = g := by
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let e := auxiliaryLiftFirstReferenceMarkEmbedding U s
  have hblock (B : G.Comp) : Sum.inl B ∉ g.support := fun hB =>
    (auxiliaryLiftFirstGasPattern_verticalActive_of_block U s t hM g B hB N hw).ne' hz
  have hrange : ↑g.support ⊆ Set.range e := by
    rintro (B | ⟨m | x, J⟩) ho
    · exact (hblock B ho).elim
    · cases J
      exact ⟨m, rfl⟩
    · obtain ⟨B, hB⟩ := J.property.1
      exact (hblock B (Finsupp.mem_support_iff.mpr
        (hg.2.2 ⟨Sum.inr x, J⟩ (Finsupp.mem_support_iff.mp ho) B hB))).elim
  exact ⟨Finsupp.comapDomain e g e.injective.injOn, Finsupp.embDomain_comapDomain hrange⟩

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). At large geometry
-- temperature, a pattern contained in a frozen-vertical matching has only
-- reference-mark summands on the active matching. The bijection keeps the
-- complete reference-mark configuration and its signed weight.
theorem auxiliaryLiftFirstTileSummand_equiv_reference_of_noVertical
    (t β : ℝ) (hβ : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (active : AuxiliarySectorVerticalActive M)
    (N : HoneycombTorusMatching (diagonalLattice (M).n (M).Θ₁ (M).Θ₂))
    (hz : lozengeCount (M).n (M).Θ₁ (M).Θ₂ N 2 = 0)
    (P : Finset Tiles) (hP : P ⊆ canonicalMatchingTiles N) :
    let C := {c : AuxiliaryReferenceMark U s →₀ ℕ //
      IsGroup (AuxiliaryReferenceMarkOverlap U s) c ∧ auxiliaryReferenceGasTiles U s c = P}
    ∃ e : C ≃ AuxiliaryLiftFirstTileSummand U s t β L hL R hR P,
      ∀ c, auxiliaryLiftFirstTileSummandWeight U s t β L hL R hR P (e c) =
        auxiliaryReferenceConfigWeight U s t c.val := by
  intro C
  have hwin := auxiliaryLiftFirstReferenceMarks_enlargedTiles_eq U s t β hβ L hL R hR
  let G := auxiliaryLiftFirstNormalizedGasData U s t
  let A := {g : {c : G.Config // IsGroup G.ov c} // G.Valid g.val}
  let D := AuxiliaryLiftFirstTileSummand U s t β L hL R hR P
  let emb := auxiliaryLiftFirstReferenceMarkEmbedding U s
  let base (a : A) := auxiliaryLiftFirstGasPatternTiles U s t a.val.val
  let window (a : A) := auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR a.val.val
  let atom (c : C) : A :=
    ⟨⟨c.val.embDomain emb, (auxiliaryLiftFirstReferenceMarkEmbedding_isGroup_iff U s t c.val).mpr
      c.property.1⟩, (auxiliaryLiftFirstReferenceMarkEmbedding_valid_weight U s t c.val).1⟩
  let singleton (c : C) : D := by
    refine ⟨{atom c}, ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · intro a ha b hb hn
      exact (hn ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim
    · letI : Subsingleton ↥(({atom c} : Finset A) : Set A) :=
        ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.property).trans
          (Finset.mem_singleton.mp b.property).symm)⟩
      letI : Nonempty ↥(({atom c} : Finset A) : Set A) := ⟨⟨atom c, Finset.mem_singleton_self _⟩⟩
      exact SimpleGraph.Connected.of_subsingleton
    · change Sos.EnlargedGas.mixedFamilyPattern window {atom c} = P
      rw [Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion]
      exact (hwin c.val).trans c.property.2
  have hinj : Function.Injective singleton := by
    intro a b he
    have hab : atom a = atom b := Finset.singleton_inj.mp (congrArg (fun B : D => B.val) he)
    apply Subtype.ext
    exact Finsupp.embDomain_injective emb (congrArg (fun a : A => a.val.val) hab)
  have hsurj : Function.Surjective singleton := by
    intro F
    have read (a : A) (ha : a ∈ F.val) :
        ∃ c : AuxiliaryReferenceMark U s →₀ ℕ, c.embDomain emb = a.val.val := by
      have hW : window a ⊆ P := fun q hq => F.property.2 ▸ Finset.mem_biUnion.mpr ⟨a, ha, hq⟩
      exact only_reference_of_supported_on_frozen U s t active N hz a.val.val a.property
        ((auxiliaryLiftFirstGasPatternTiles_subset_enlarged U s t β L hL R hR a.val.val).trans
          (hW.trans hP))
    have raw (a : A) (ha : a ∈ F.val) : window a = base a := by
      obtain ⟨c, hc⟩ := read a ha
      change auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR a.val.val =
        auxiliaryLiftFirstGasPatternTiles U s t a.val.val
      rw [← hc]
      exact (hwin c).trans (auxiliaryLiftFirstReferenceMarkEmbedding_tiles U s t c).symm
    let graph := (overlapGraph window).induce (F.val : Set A)
    have hbot : graph = ⊥ := by
      ext a b
      change (a.val ≠ b.val ∧ ¬ Disjoint (window a.val) (window b.val)) ↔ False
      refine ⟨fun h => h.2 ?_, False.elim⟩
      rw [raw a.val a.property, raw b.val b.property]
      exact F.property.1.2.1 a.property b.property h.1
    have hsub : Subsingleton ↥(F.val : Set A) :=
      (SimpleGraph.connected_bot_iff.mp (hbot ▸ F.property.1.2.2)).1
    obtain ⟨a, ha⟩ := F.property.1.1
    have hF : F.val = {a} := by
      ext b
      rw [Finset.mem_singleton]
      exact ⟨fun hb => congrArg (fun q : ↥(F.val : Set A) => q.val)
        (hsub.elim ⟨b, hb⟩ ⟨a, ha⟩), fun he => he.symm ▸ ha⟩
    obtain ⟨c, hc⟩ := read a ha
    have htile : window a = P := by
      have h := F.property.2
      change Sos.EnlargedGas.mixedFamilyPattern window F.val = P at h
      rwa [hF, Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion] at h
    have htile' : auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR (c.embDomain emb) = P :=
      (congrArg (auxiliaryLiftFirstEnlargedTiles U s t β L hL R hR) hc).trans htile
    let c' : C := ⟨c, (auxiliaryLiftFirstReferenceMarkEmbedding_isGroup_iff U s t c).mp
      (hc.symm ▸ a.val.property), (hwin c).symm.trans htile'⟩
    have he : atom c' = a := Subtype.ext (Subtype.ext hc)
    exact ⟨c', Subtype.ext ((congrArg (fun a : A => ({a} : Finset A)) he).trans hF.symm)⟩
  refine ⟨Equiv.ofBijective singleton ⟨hinj, hsurj⟩, fun c => ?_⟩
  change (∏ a ∈ ({atom c} : Finset A), G.weight a.val.val) = _
  rw [Finset.prod_singleton]
  exact (auxiliaryLiftFirstReferenceMarkEmbedding_valid_weight U s t c.val).2

end
end TiltedIsing.Impl.RG
