-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCanonicalSum
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorReferenceProjection
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorCoefficientEnvelope

/-! # The reference-only coefficient as one group per connected window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

local notation "S₀" => U.sectorEquiv s

/-- The reference-only coefficient is the sum of reference-mark activities
at the given quotient pattern. The base and selected windows coincide, so a
connected summand consists of one compatible group (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryReferenceTileCoefficient_eq_groupSum (t : ℝ)
    (P : Finset (PeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂)) :
    let A := {g : AuxiliaryReferenceMark U s →₀ ℕ // IsGroup (AuxiliaryReferenceMarkOverlap U s) g}
    let base := fun a : A => auxiliaryReferenceGasTiles U s a.val
    auxiliaryReferenceTileCoefficient U s t P =
      ∑' a : {a : A // base a = P}, auxiliaryReferenceConfigWeight U s t a.val.val := by
  intro A base
  let B := SummandFiber base base P
  let f (a : {a : A // base a = P}) : B := by
    refine ⟨{a.val}, ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · intro x hx y hy hne
      exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    · letI : Subsingleton ↥(({a.val} : Finset A) : Set A) :=
        ⟨fun x y => Subtype.ext
          ((Finset.mem_singleton.mp x.property).trans (Finset.mem_singleton.mp y.property).symm)⟩
      letI : Nonempty ↥(({a.val} : Finset A) : Set A) := ⟨⟨a.val, Finset.mem_singleton_self _⟩⟩
      exact SimpleGraph.Connected.of_subsingleton
    · simpa only [Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion] using a.property
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      apply Subtype.ext
      exact Finset.singleton_inj.mp (congrArg (fun x : B => x.val) he)
    · intro F
      have hbot : (overlapGraph base).induce (F.val : Set A) = ⊥ := by
        ext x y
        change (x.val ≠ y.val ∧ ¬ Disjoint (base x.val) (base y.val)) ↔ False
        exact ⟨fun h => h.2 (F.property.1.2.1 x.property y.property h.1), False.elim⟩
      have hs : Subsingleton ↥(F.val : Set A) :=
        (SimpleGraph.connected_bot_iff.mp (hbot ▸ F.property.1.2.2)).1
      obtain ⟨a, ha⟩ := F.property.1.1
      have hF : F.val = {a} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨ha, fun x hx => congrArg (fun z : ↥(F.val : Set A) => z.val)
          (hs.elim ⟨x, hx⟩ ⟨a, ha⟩)⟩
      have hp := F.property.2
      rw [hF, Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion] at hp
      exact ⟨⟨a, hp⟩, Subtype.ext hF.symm⟩
  let e := Equiv.ofBijective f hf
  change (∑' F : B, ∏ a ∈ F.val, auxiliaryReferenceConfigWeight U s t a.val) = _
  rw [← e.tsum_eq (fun F : B => ∏ a ∈ F.val, auxiliaryReferenceConfigWeight U s t a.val)]
  exact tsum_congr fun a => Finset.prod_singleton _ _

/-- On an actual reference window with no horizontal tile, the active
auxiliary coefficient reduces exactly to the reference-only coefficient.
The identities carry the original mark multiplicities and real weights
(the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; Step 4 of the proof of Proposition 4.15 [`st:interface-completion-canonical`]). -/
theorem auxiliaryGasActiveContactCoefficient_eq_reference_of_no_horizontalTile
    (h₃ : AuxiliarySectorVerticalActive S₀) (β : ℝ)
    (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (P : Finset (U.family.Plaquette (some s)))
    (hP : P ⊆ interfacePerturbedContactFaces U s (auxiliaryReference S₀)) :
    let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S₀)
    let tiles := (P.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)
    (∀ q ∈ tiles, q.2 ≠ 2) →
    auxiliaryGasActiveContactCoefficient U s h₃ β L hL R hR t P =
      auxiliaryReferenceTileCoefficient U s t tiles := by
  intro Ref tiles hno
  let D := auxiliaryNormalizedGasData U s 0
  let G := auxiliaryNormalizedGasData U s t
  let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
  let hQ := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1
  let A := {g : AuxiliaryReferenceMark U s →₀ ℕ // IsGroup (AuxiliaryReferenceMarkOverlap U s) g}
  let C := {a : A // auxiliaryReferenceGasTiles U s a.val = tiles}
  let Atom := {g : G.Config // IsGroup G.ov g}
  let base (a : Atom) := G.pattern a.val
  let window (a : Atom) := Q a.val
  let B := SummandFiber base window P
  let emb := auxiliaryGasReferenceMarkEmbedding U s
  let enc (V : Finset (U.family.Plaquette (some s))) :=
    (V.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)
  have henc {V W : Finset (U.family.Plaquette (some s))}
      (hV : V ⊆ Ref) (hW : W ⊆ Ref) (he : enc V = enc W) : V = W := by
    have h := Finset.map_injective (auxiliaryContactReferenceTile U s) he
    have h' := congrArg (Finset.map (Function.Embedding.subtype (· ∈ Ref))) h
    rwa [Finset.subtype_map_of_mem hV, Finset.subtype_map_of_mem hW] at h'
  have hemb (c : AuxiliaryReferenceMark U s →₀ ℕ) : Q (c.embDomain emb) = D.pattern (c.embDomain emb) := by
    apply auxiliaryGasEnlargedWindow_eq_raw_of_markSupport U s h₃ β hB L hL R hR
    intro B h
    rw [Finsupp.support_embDomain] at h
    obtain ⟨m, _, hm⟩ := Finset.mem_map.mp h
    change (Sum.inr ⟨Sum.inl m, PUnit.unit⟩ : D.Obj) = Sum.inl B at hm
    cases hm
  let e (a : A) : Atom := ⟨a.val.embDomain emb,
    (auxiliaryGasReferenceMarkEmbedding_isGroup_iff U s t a.val).mpr a.property⟩
  let f (a : C) : B := by
    let b := e a.val
    refine ⟨{b}, ⟨Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩
    · intro x hx y hy hne
      exact (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
    · letI : Subsingleton ↥(({b} : Finset Atom) : Set Atom) :=
        ⟨fun x y => Subtype.ext
          ((Finset.mem_singleton.mp x.property).trans (Finset.mem_singleton.mp y.property).symm)⟩
      letI : Nonempty ↥(({b} : Finset Atom) : Set Atom) := ⟨⟨b, Finset.mem_singleton_self _⟩⟩
      exact SimpleGraph.Connected.of_subsingleton
    · rw [Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion]
      change Q b.val = P
      apply henc (hQ b.val).2.1 hP
      change enc (Q (a.val.val.embDomain emb)) = tiles
      rw [hemb]
      exact (auxiliaryGasReferenceMarkEmbedding_tiles U s 0 a.val.val).trans a.property
  let w (b : B) := ∏ d ∈ b.val, G.weight d.val
  let z (a : C) := auxiliaryReferenceConfigWeight U s t a.val.val
  have hw (a : C) : w (f a) = z a := by
    change (∏ d ∈ {e a.val}, G.weight d.val) = _
    rw [Finset.prod_singleton]
    exact auxiliaryGasReferenceMarkEmbedding_weight U s t a.val.val
  have hinj : Function.Injective f := by
    intro a b he
    have h' : e a.val = e b.val := Finset.singleton_inj.mp (congrArg (fun b : B => b.val) he)
    exact Subtype.ext (Subtype.ext (Finsupp.embDomain_injective emb (congrArg Subtype.val h')))
  obtain ⟨j, hj⟩ := auxiliaryGasSummand_familyEmbedding U s h₃ β L hL R hR t P
  let val : Atom ↪ G.Config := Function.Embedding.subtype _
  have hcover (b : B) (hb : w b ≠ 0) : ∃ a : C, f a = b ∧ z a ≠ 0 := by
    have hweight : G.weight (familyConfig (j b).val) = w b := by
      rw [familyConfig_prod G.ov G.weight (fun _ _ hs => GasData.weight_add hs)
        G.weight_zero _ (j b).property, (hj b).1, Finset.prod_map]
      rfl
    have hno' : ∀ q ∈ enc (Sos.EnlargedGas.mixedFamilyPattern Q (j b).val), q.2 ≠ 2 := by
      rw [(hj b).2.2]
      exact hno
    obtain ⟨c, hF, hraw, _⟩ := auxiliaryGasSingleReferenceGroup_of_no_horizontalTile U s h₃ β hB
      L hL R hR t (j b).val (j b).property (hj b).2.1 hno'
      (fun h => hb (hweight.symm.trans h))
    let g := c.embDomain emb
    have hFg : (j b).val = {g} := hF
    have hQg : Q g = P := by
      have h := (hj b).2.2
      rwa [hFg, Sos.EnlargedGas.mixedFamilyPattern, Finset.singleton_biUnion] at h
    have hm : g ∈ b.val.map val := by
      rw [← (hj b).1, hFg]
      exact Finset.mem_singleton_self _
    obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hm
    have hag' : a.val = g := hag
    have hx : IsGroup G.ov g := by
      rw [← hag']
      exact a.property
    have hc : IsGroup (AuxiliaryReferenceMarkOverlap U s) c :=
      (auxiliaryGasReferenceMarkEmbedding_isGroup_iff U s t c).mp hx
    let c' : A := ⟨c, hc⟩
    have htiles : auxiliaryReferenceGasTiles U s c = tiles := by
      rw [← auxiliaryGasReferenceMarkEmbedding_tiles U s 0 c]
      change enc (D.pattern g) = enc P
      have hraw' : Q g = D.pattern g := hraw
      exact congrArg enc (hraw'.symm.trans hQg)
    let v : C := ⟨c', htiles⟩
    have hv : f v = b := by
      apply Subtype.ext
      apply Finset.map_injective val
      rw [← (hj b).1, hFg]
      change ({e c'} : Finset Atom).map val = {g}
      simp only [Finset.map_singleton]
      rfl
    exact ⟨v, hv, fun h => hb (hv ▸ ((hw v).trans h))⟩
  rw [auxiliaryReferenceTileCoefficient_eq_groupSum]
  change (∑' b : B, w b) = ∑' a : C, z a
  apply tsum_eq_tsum_of_ne_zero_bij (fun a : Function.support z => f a.val)
  · intro a b h
    exact Subtype.ext (hinj h)
  · intro b hb
    obtain ⟨a, ha, hza⟩ := hcover b hb
    exact ⟨⟨a, hza⟩, ha⟩
  · intro a
    exact hw a.val

/-- On a contained pattern with no horizontal tile, the signed RG coefficient
of either auxiliary sector branch is precisely its reference-mark coefficient.
The comparison holds in every RG basis of the actual diagonal torus. -/
theorem auxiliaryRgSectorCoefficient_eq_reference_of_no_horizontalTile
    (β : ℝ) (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (T : RGTorusShape) (hperiod : rgPeriodLattice T.basis =
      diagonalLattice (S₀).n (S₀).Θ₁ (S₀).Θ₂)
    (P : RGTorusPattern T) :
    let S := S₀
    let W := hmsosRgPattern T S.n S.Θ₁ S.Θ₂ hperiod P.val
    W ⊆ canonicalMatchingTiles S.matching →
    (∀ q ∈ W, q.2 ≠ 2) →
    auxiliaryRgSectorCoefficient U s β L hL R hR t T hperiod P =
      auxiliaryReferenceTileCoefficient U s t W := by
  intro S W hW hno
  unfold auxiliaryRgSectorCoefficient
  dsimp only
  split_ifs with h₃
  · change auxiliaryGasActiveTileCoefficient U s h₃ β L hL R hR t W = _
    unfold auxiliaryGasActiveTileCoefficient
    rw [dite_eq_left hW]
    let E := auxiliaryReferencePatternTileEquiv U s
    let A := E.symm ⟨W, hW⟩
    let Ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    have he (B : {B : Finset (U.family.Plaquette (some s)) // B ⊆ Ref}) :
        (E B).val = (B.val.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) := by
      change (((B.val.subtype (· ∈ Ref)).map (auxiliaryReferenceContactTileEquiv U s).toEmbedding).map
        (Function.Embedding.subtype _)) = _
      rw [Finset.map_map]
      rfl
    have hc : (A.val.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s) = W :=
      (he A).symm.trans (congrArg Subtype.val (E.apply_symm_apply ⟨W, hW⟩))
    have h := auxiliaryGasActiveContactCoefficient_eq_reference_of_no_horizontalTile U s h₃ β hB
      L hL R hR t A.val A.property
    dsimp only at h
    rw [hc] at h
    exact h hno
  · rfl

end
end TiltedIsing.Impl.RG
