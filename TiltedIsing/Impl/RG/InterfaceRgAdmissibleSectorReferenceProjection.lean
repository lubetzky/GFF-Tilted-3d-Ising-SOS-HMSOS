-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorHorizontalSupport
public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkConnectivity

/-! # Reference-only groups in the two auxiliary gas presentations -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- Inclusion of reference-only configurations preserves the group condition:
the original relation is the restriction of actual normalized-gas overlap
to the included marks (Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`]). -/
theorem auxiliaryGasReferenceMarkEmbedding_isGroup_iff
    (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    IsGroup (auxiliaryNormalizedGasData U s t).ov
      (c.embDomain (auxiliaryGasReferenceMarkEmbedding U s)) ↔
        IsGroup (AuxiliaryReferenceMarkOverlap U s) c := by
  let e := auxiliaryGasReferenceMarkEmbedding U s
  let G := auxiliaryNormalizedGasData U s t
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
theorem auxiliaryGasReferenceMarkEmbedding_tiles
    (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    auxiliaryGasPatternTiles U s t (c.embDomain (auxiliaryGasReferenceMarkEmbedding U s)) =
      auxiliaryReferenceGasTiles U s c := by
  let e := auxiliaryGasReferenceMarkEmbedding U s
  let G := auxiliaryNormalizedGasData U s t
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
  unfold auxiliaryGasPatternTiles auxiliaryReferenceGasTiles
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

end
end TiltedIsing.Impl.RG
