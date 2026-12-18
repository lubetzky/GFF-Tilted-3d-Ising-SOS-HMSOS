-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCommonReference
public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryProjection

/-! # Coherent complete SOS column lists on the actual Palm limit -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A complete query for the horizontal reference face of a column. -/
def sosCommonLiftColumnWindow (φ : PlanarFootprintReference) (z : Square) : Finset HexVertex :=
  {(SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z)).1}

/-- Retain the normalized code of an entire component on the common lift. -/
def sosCommonLiftComponentCode {φ : PlanarFootprintReference} {β : ℝ}
    (d : SosCommonLiftComponent φ β) : SosPlanarHistoryCode :=
  (sosPlanarHistoryCode d.1 d.2.val).normalize φ

theorem sosCommonLiftComponentCode_pattern {φ : PlanarFootprintReference} {β : ℝ}
    (d : SosCommonLiftComponent φ β) : (sosCommonLiftComponentCode d).pattern = d.1 :=
  SosPlanarHistoryCode.normalize_pattern _ _

theorem sosCommonLiftComponentCode_injective {φ : PlanarFootprintReference} {β : ℝ} :
    Function.Injective (sosCommonLiftComponentCode (φ := φ) (β := β)) := by
  rintro ⟨P,h⟩ ⟨R,k⟩ he
  have hP : P = R := by
    simpa only [sosCommonLiftComponentCode_pattern] using congrArg SosPlanarHistoryCode.pattern he
  subst R
  have hh : h.val = k.val := sosPlanarNormalizedHistoryCode_injective φ P he
  rw [Subtype.ext hh]

/-- Consistent triangle windows give complete lists at all physical
columns on the same proper lift. A component that carries another
column's reference face is present in that column's query as well. -/
theorem sosHistoryJointRecord_completeColumnLists
    {β : ℝ} (x : SosHistoryJointRecord) (hx : x.HasCoherentLists β) (φ : PlanarFootprintReference)
    (hreal : ∀ (A : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
      x (Sum.inr A) = SosPlanarHistoryObservation.ofCodes F →
      ∀ d ∈ F, ∃! h : SosPlanarContributingHistory φ β d.pattern,
        (sosPlanarHistoryCode d.pattern h.val).normalize φ = d) :
    ∃ lists : Square → Finset (SosCommonLiftComponent φ β),
      (∀ z, x (Sum.inr (sosCommonLiftColumnWindow φ z)) =
        SosPlanarHistoryObservation.ofCodes ((lists z).image sosCommonLiftComponentCode)) ∧
      (∀ z w, ∀ d ∈ lists z, ∀ e ∈ lists w, d ≠ e → Disjoint d.1 e.1) ∧
      ∀ z w, ∀ d ∈ lists z,
        SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin w) ∈ d.1 → d ∈ lists w := by
  let A := sosCommonLiftColumnWindow φ
  have hcodes (W : Finset HexVertex) :
      ∃ F : Finset SosPlanarHistoryCode, x (Sum.inr W) = SosPlanarHistoryObservation.ofCodes F := by
    have hn := (hx.1 W).1
    cases h : x (Sum.inr W) with
    | none => exact (hn h).elim
    | some F => exact ⟨F,rfl⟩
  choose F hF using fun z : Square => hcodes (A z)
  let lift (z : Square) (d : ↥(F z)) : SosCommonLiftComponent φ β :=
    ⟨d.val.pattern, (hreal (A z) (F z) (hF z) d.val d.property).exists.choose⟩
  have hl (z : Square) (d : ↥(F z)) : sosCommonLiftComponentCode (lift z d) = d.val :=
    (hreal (A z) (F z) (hF z) d.val d.property).exists.choose_spec
  let lists (z : Square) := (Finset.univ : Finset ↥(F z)).image (lift z)
  have he (z : Square) : (lists z).image sosCommonLiftComponentCode = F z := by
    ext d
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp ha
      rw [hl]
      exact b.property
    · intro hd
      let b : ↥(F z) := ⟨d,hd⟩
      exact ⟨lift z b, Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩, hl z b⟩
  refine ⟨lists, fun z => (hF z).trans (congrArg SosPlanarHistoryObservation.ofCodes (he z).symm), ?_, ?_⟩
  · intro z w d hd e hE hne
    have hd' : sosCommonLiftComponentCode d ∈ F z := he z ▸ Finset.mem_image_of_mem _ hd
    have he' : sosCommonLiftComponentCode e ∈ F w := he w ▸ Finset.mem_image_of_mem _ hE
    have h := hx.disjoint (hF z) (hF w) hd' he'
      (fun heq => hne (sosCommonLiftComponentCode_injective heq))
    rw [sosCommonLiftComponentCode_pattern, sosCommonLiftComponentCode_pattern] at h
    apply Finset.disjoint_left.mpr
    intro t htD htE
    have hD : t.1 ∈ triangleSupport d.1 := (mem_triangleSupport_iff _ _).mpr ⟨t,htD,Or.inl rfl⟩
    have hE : t.1 ∈ triangleSupport e.1 := (mem_triangleSupport_iff _ _).mpr ⟨t,htE,Or.inl rfl⟩
    exact Finset.disjoint_left.mp h hD hE
  · intro z w d hd ht
    obtain ⟨G,hG⟩ := hcodes (A z ∪ A w)
    have hz := hx.2 (A z) (A z ∪ A w) Finset.subset_union_left
    have hw := hx.2 (A w) (A z ∪ A w) Finset.subset_union_right
    rw [hG, hF z] at hz
    rw [hG, hF w] at hw
    have hzr : sosRestrictPlanarHistoryCodes (A z) G = F z := Option.some.inj hz
    have hwr : sosRestrictPlanarHistoryCodes (A w) G = F w := Option.some.inj hw
    let code := sosCommonLiftComponentCode d
    have hcode : code ∈ F z := he z ▸ Finset.mem_image_of_mem _ hd
    rw [← hzr] at hcode
    have hg : code ∈ G := (Finset.mem_filter.mp hcode).1
    let t := SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin w)
    have hw' : code ∈ F w := by
      rw [← hwr]
      refine Finset.mem_filter.mpr ⟨hg, fun h => Finset.disjoint_left.mp h
        (Finset.mem_singleton_self t.1) ?_⟩
      apply (mem_triangleSupport_iff _ _).mpr
      refine ⟨t, ?_, Or.inl rfl⟩
      change t ∈ (sosCommonLiftComponentCode d).pattern
      rwa [sosCommonLiftComponentCode_pattern]
    rw [← he w] at hw'
    obtain ⟨e,he,equal⟩ := Finset.mem_image.mp hw'
    exact (sosCommonLiftComponentCode_injective equal) ▸ he

end
end TiltedIsing.Impl.Transfer
end
