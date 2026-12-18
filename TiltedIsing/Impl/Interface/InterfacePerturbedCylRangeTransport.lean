-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
public import TiltedIsing.Impl.Interface.InterfacePerturbedCylVerticalGas

/-! # Histories on the cylinder depend on the period map only through its range

If two period maps `P : Λ →+ ℤ³`, `P' : Λ' →+ ℤ³` have the same range `Γ`, the carriers
`CylAxisDefect`, `CylTwoStepHistory`, `CylCompleteHistory` of `P` and `P'` correspond bijectively,
preserving every surface, every defect configuration and the energy. This is the identification of
Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`] ("on `M_Γ` they give exactly the original interface histories")
between the cylinder of the matching period map `g_M` (domain `Λ = Υ Γ`) and the physical cylinder
`ℤ³/Γ` (domain `ℤ²`), whose period maps have the same range in the physical sector. -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
noncomputable section
open scoped Classical

section Transport

variable {Λ Λ' : Type} [AddCommGroup Λ] [AddCommGroup Λ'] {P : Λ →+ Cube} {P' : Λ' →+ Cube}

/-- Period maps with equal range have equal transverse period lattices. -/
theorem cylAxisPeriods_congr (h : P.range = P'.range) (i : Fin 3) :
    CylAxisPeriods P i = CylAxisPeriods P' i := by
  unfold CylAxisPeriods
  rw [AddMonoidHom.range_comp, AddMonoidHom.range_comp, h]

/-- The identification of the transverse quotient tori of two period maps with equal range. -/
def cylTorusEquiv (h : P.range = P'.range) (i : Fin 3) :
    CylAxisSquareTorus P i ≃ CylAxisSquareTorus P' i :=
  (QuotientAddGroup.quotientAddEquivOfEq (cylAxisPeriods_congr h i)).toEquiv

@[simp] theorem cylTorusEquiv_mk (h : P.range = P'.range) (i : Fin 3) (x : Square) :
    cylTorusEquiv h i (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := rfl

theorem cylTorusEquiv_symm_mk (h : P.range = P'.range) (i : Fin 3) (x : Square) :
    (cylTorusEquiv h i).symm (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := by
  apply (cylTorusEquiv h i).injective
  simp

theorem cylTorusEquiv_symm (h : P.range = P'.range) (i : Fin 3)
    (q : CylAxisSquareTorus P' i) :
    (cylTorusEquiv h i).symm q = cylTorusEquiv h.symm i q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [cylTorusEquiv_symm_mk]
  rfl

theorem cylPeriodic_congr (h : P.range = P'.range) (σ : Cube → Bool) :
    CylPeriodic P σ ↔ CylPeriodic P' σ := by
  constructor
  · intro hσ t c
    have : P' t ∈ P.range := h ▸ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := this
    rw [← hs]
    exact hσ s c
  · intro hσ t c
    have : P t ∈ P'.range := h ▸ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := this
    rw [← hs]
    exact hσ s c

theorem cylSurface_congr (h : P.range = P'.range) (σ : Cube → Bool) :
    CylSurface P σ ↔ CylSurface P' σ :=
  and_congr_left' (cylPeriodic_congr h σ)

theorem cylInterface_congr (h : P.range = P'.range) (σ : Cube → Bool) :
    CylInterface P σ ↔ CylInterface P' σ :=
  and_congr_left' (cylPeriodic_congr h σ)

theorem cylEnergy_congr (h : P.range = P'.range) (σ : Cube → Bool) :
    cylEnergy P σ = cylEnergy P' σ := by
  unfold cylEnergy
  rw [h]

theorem cylAxisQuotientSqStarAdj_congr (h : P.range = P'.range) (i : Fin 3)
    (q r : CylAxisSquareTorus P i) :
    CylAxisQuotientSqStarAdj P i q r ↔
      CylAxisQuotientSqStarAdj P' i (cylTorusEquiv h i q) (cylTorusEquiv h i r) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨x, y, ?_, ?_, hxy⟩
    · rw [← hx]; rfl
    · rw [← hy]; rfl
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine ⟨x, y, ?_, ?_, hxy⟩
    · apply (cylTorusEquiv h i).injective
      rw [← hx]; rfl
    · apply (cylTorusEquiv h i).injective
      rw [← hy]; rfl

theorem cylAxisQuotientSqStarConnected_image (h : P.range = P'.range) (i : Fin 3)
    {D : Set (CylAxisSquareTorus P i)} (hD : CylAxisQuotientSqStarConnected P i D) :
    CylAxisQuotientSqStarConnected P' i (cylTorusEquiv h i '' D) := by
  rintro _ _ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩
  have := hD q r hq hr
  induction this with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.tail (ih hbc.1) ⟨⟨b, hbc.1, rfl⟩, ⟨c, hbc.2.1, rfl⟩, ?_⟩
    exact (cylAxisQuotientSqStarAdj_congr h i b c).mp hbc.2.2

theorem cylAxisSupportLift_image (h : P.range = P'.range) (i : Fin 3)
    (D : Set (CylAxisSquareTorus P i)) :
    cylAxisSupportLift P' i (cylTorusEquiv h i '' D) = cylAxisSupportLift P i D := by
  ext x
  simp only [cylAxisSupportLift, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨q, hq, hqx⟩
    have : q = QuotientAddGroup.mk x := (cylTorusEquiv h i).injective hqx
    exact this ▸ hq
  · intro hx
    exact ⟨_, hx, rfl⟩

/-- Transport of a one-step defect along equality of ranges. -/
def CylAxisDefect.transport (h : P.range = P'.range) {i : Fin 3} {φ : Cube → Bool}
    (d : CylAxisDefect P i φ) : CylAxisDefect P' i φ where
  configuration := d.configuration
  support := cylTorusEquiv h i '' d.support
  periodicBubbleFree := (cylInterface_congr h _).mp d.periodicBubbleFree
  tetrisImage := d.tetrisImage
  supportLiftEq := by rw [cylAxisSupportLift_image]; exact d.supportLiftEq
  connected := cylAxisQuotientSqStarConnected_image h i d.connected

theorem CylAxisDefect.transport_transport (h : P.range = P'.range) {i : Fin 3}
    {φ : Cube → Bool} (d : CylAxisDefect P i φ) :
    (d.transport h).transport h.symm = d := by
  apply CylAxisDefect.ext_of_configuration_support
  · rfl
  change cylTorusEquiv h.symm i '' (cylTorusEquiv h i '' d.support) = d.support
  ext q
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective r
    simpa using hr
  · intro hq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨_, ⟨_, hq, rfl⟩, rfl⟩

/-- Defects of ranges-equal period maps correspond bijectively. -/
def cylAxisDefectTransportEquiv (h : P.range = P'.range) (i : Fin 3) (φ : Cube → Bool) :
    CylAxisDefect P i φ ≃ CylAxisDefect P' i φ where
  toFun := CylAxisDefect.transport h
  invFun := CylAxisDefect.transport h.symm
  left_inv d := CylAxisDefect.transport_transport h d
  right_inv d := CylAxisDefect.transport_transport h.symm d

@[simp] theorem cylAxisDefectTransportEquiv_configuration (h : P.range = P'.range) {i : Fin 3}
    {φ : Cube → Bool} (d : CylAxisDefect P i φ) :
    (cylAxisDefectTransportEquiv h i φ d).configuration = d.configuration := rfl

theorem cylAxisDefectTransportEquiv_support_nonempty (h : P.range = P'.range) {i : Fin 3}
    {φ : Cube → Bool} (d : CylAxisDefect P i φ) :
    (cylAxisDefectTransportEquiv h i φ d).support.Nonempty ↔ d.support.Nonempty := by
  change (cylTorusEquiv h i '' d.support).Nonempty ↔ _
  exact Set.image_nonempty

theorem cylAxisDefectFamilySeparated_transport (h : P.range = P'.range) {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F) :
    CylAxisDefectFamilySeparated (F.map (cylAxisDefectTransportEquiv h i φ).toEmbedding) := by
  intro d hd e he hne q hq r hr
  obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
  obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
  have hne' : d' ≠ e' := fun hh => hne (by rw [hh])
  obtain ⟨q₀, hq₀, rfl⟩ := hq
  obtain ⟨r₀, hr₀, rfl⟩ := hr
  rintro (hqr | hadj)
  · exact hF d' hd' e' he' hne' q₀ hq₀ r₀ hr₀ (Or.inl ((cylTorusEquiv h i).injective hqr))
  · exact hF d' hd' e' he' hne' q₀ hq₀ r₀ hr₀
      (Or.inr ((cylAxisQuotientSqStarAdj_congr h i q₀ r₀).mpr hadj))

/-- The patch combination is unchanged by transport of the family. -/
theorem combineCylAxisDefectFamily_transport (h : P.range = P'.range) {i : Fin 3}
    {φ : Cube → Bool} (F : Finset (CylAxisDefect P i φ)) (hF : CylAxisDefectFamilySeparated F)
    (c : Cube) :
    combineCylAxisDefectFamily P' i φ (F.map (cylAxisDefectTransportEquiv h i φ).toEmbedding)
      (cylAxisDefectFamilySeparated_transport h F hF) c =
      combineCylAxisDefectFamily P i φ F hF c := by
  by_cases hc : ∃ d ∈ F, axisPlanePoint i c ∈ cylAxisSupportLift P i d.support
  · obtain ⟨d, hd, hdc⟩ := hc
    rw [combineCylAxisDefectFamily_eq_on_support F hF d hd c hdc,
      combineCylAxisDefectFamily_eq_on_support _ _ (cylAxisDefectTransportEquiv h i φ d)
        (Finset.mem_map_of_mem _ hd) c]
    · rfl
    · change axisPlanePoint i c ∈ cylAxisSupportLift P' i (cylTorusEquiv h i '' d.support)
      rw [cylAxisSupportLift_image]
      exact hdc
  · push_neg at hc
    rw [combineCylAxisDefectFamily_eq_off_support F hF c hc]
    apply combineCylAxisDefectFamily_eq_off_support
    intro d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hd'
    change axisPlanePoint i c ∉ cylAxisSupportLift P' i (cylTorusEquiv h i '' d.support)
    rw [cylAxisSupportLift_image]
    exact hc d hd

theorem map_cylAxisDefectTransport_symm {i : Fin 3} {φ : Cube → Bool} (h : P.range = P'.range)
    (F : Finset (CylAxisDefect P i φ)) :
    (F.map (cylAxisDefectTransportEquiv h i φ).toEmbedding).map
      (cylAxisDefectTransportEquiv h.symm i φ).toEmbedding = F := by
  ext d
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have : cylAxisDefectTransportEquiv h.symm i φ (cylAxisDefectTransportEquiv h i φ a) = a :=
      CylAxisDefect.transport_transport h a
    rw [this]
    exact ha
  · intro hd
    refine ⟨cylAxisDefectTransportEquiv h i φ d, ⟨d, hd, rfl⟩, ?_⟩
    exact CylAxisDefect.transport_transport h d

theorem CylTwoStepHistory.ext' {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}
    {a b : CylTwoStepHistory P φ hφ} (h1 : a.outerDefects = b.outerDefects)
    (h2 : a.intermediate = b.intermediate) (h3 : HEq a.innerDefects b.innerDefects)
    (h4 : a.finalSurface = b.finalSurface) : a = b := by
  cases a
  cases b
  simp only at h1 h2 h3 h4
  subst h1 h2 h4
  obtain rfl := eq_of_heq h3
  rfl

theorem CylCompleteHistory.ext' {φ : Cube → Bool} {hφ : IsMonotoneSurface φ}
    {a b : CylCompleteHistory P φ hφ} (h1 : a.lower = b.lower)
    (h2 : HEq a.verticalDefects b.verticalDefects) (h3 : a.interface = b.interface) : a = b := by
  cases a
  cases b
  simp only at h1 h2 h3
  subst h1 h3
  obtain rfl := eq_of_heq h2
  rfl

/-- Transport of a lower history along equality of ranges. -/
@[reducible] def CylTwoStepHistory.transport (h : P.range = P'.range) {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} (X : CylTwoStepHistory P φ hφ) : CylTwoStepHistory P' φ hφ where
  outerDefects := X.outerDefects.map (cylAxisDefectTransportEquiv h 0 φ).toEmbedding
  outerSupportsNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact (cylAxisDefectTransportEquiv_support_nonempty h d').mpr (X.outerSupportsNonempty d' hd')
  outerSeparated := cylAxisDefectFamilySeparated_transport h _ X.outerSeparated
  intermediate := X.intermediate
  intermediatePeriodic := (cylSurface_congr h _).mp X.intermediatePeriodic
  intermediateHmsos := X.intermediateHmsos
  intermediateIsPatch := by
    funext c
    rw [combineCylAxisDefectFamily_transport h _ X.outerSeparated c]
    exact congrFun X.intermediateIsPatch c
  outerTetris := X.outerTetris
  innerDefects := X.innerDefects.map (cylAxisDefectTransportEquiv h 1 X.intermediate).toEmbedding
  innerSupportsNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact (cylAxisDefectTransportEquiv_support_nonempty h d').mpr (X.innerSupportsNonempty d' hd')
  innerSeparated := cylAxisDefectFamilySeparated_transport h _ X.innerSeparated
  finalSurface := X.finalSurface
  finalPeriodic := (cylSurface_congr h _).mp X.finalPeriodic
  finalSos := X.finalSos
  finalIsPatch := by
    funext c
    rw [combineCylAxisDefectFamily_transport h _ X.innerSeparated c]
    exact congrFun X.finalIsPatch c
  innerTetris := X.innerTetris

theorem CylTwoStepHistory.transport_transport (h : P.range = P'.range) {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} (X : CylTwoStepHistory P φ hφ) :
    (X.transport h).transport h.symm = X := by
  apply CylTwoStepHistory.ext'
  · exact map_cylAxisDefectTransport_symm h _
  · rfl
  · exact heq_of_eq (map_cylAxisDefectTransport_symm h _)
  · rfl

theorem CylTwoStepHistory.transport_finalSurface (h : P.range = P'.range) {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} (X : CylTwoStepHistory P φ hφ) :
    (X.transport h).finalSurface = X.finalSurface := rfl

/-- Transport of a complete history along equality of ranges. -/
def CylCompleteHistory.transport (h : P.range = P'.range) {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} (X : CylCompleteHistory P φ hφ) : CylCompleteHistory P' φ hφ where
  lower := X.lower.transport h
  verticalDefects := (X.verticalDefects.map
    (cylAxisDefectTransportEquiv h 2 X.lower.finalSurface).toEmbedding :
      Finset (CylAxisDefect P' 2 X.lower.finalSurface))
  verticalNonempty := by
    intro d hd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hd
    exact (cylAxisDefectTransportEquiv_support_nonempty h d').mpr (X.verticalNonempty d' hd')
  verticalSeparated := cylAxisDefectFamilySeparated_transport h _ X.verticalSeparated
  interface := X.interface
  interfaceAdmissible := (cylInterface_congr h _).mp X.interfaceAdmissible
  interfaceIsPatch := by
    funext c
    rw [combineCylAxisDefectFamily_transport h _ X.verticalSeparated c]
    exact congrFun X.interfaceIsPatch c
  verticalTetris := X.verticalTetris

theorem CylCompleteHistory.transport_transport (h : P.range = P'.range) {φ : Cube → Bool}
    {hφ : IsMonotoneSurface φ} (X : CylCompleteHistory P φ hφ) :
    (X.transport h).transport h.symm = X := by
  apply CylCompleteHistory.ext'
  · exact CylTwoStepHistory.transport_transport h X.lower
  · exact heq_of_eq (map_cylAxisDefectTransport_symm h _)
  · rfl

/-- Complete histories of period maps with equal range correspond bijectively; every surface,
defect configuration and the interface are unchanged. -/
def cylCompleteHistoryTransportEquiv (h : P.range = P'.range) (φ : Cube → Bool)
    (hφ : IsMonotoneSurface φ) : CylCompleteHistory P φ hφ ≃ CylCompleteHistory P' φ hφ where
  toFun := CylCompleteHistory.transport h
  invFun := CylCompleteHistory.transport h.symm
  left_inv X := CylCompleteHistory.transport_transport h X
  right_inv X := CylCompleteHistory.transport_transport h.symm X

theorem cylCompleteHistoryTransportEquiv_excess (h : P.range = P'.range) (φ : Cube → Bool)
    (hφ : IsMonotoneSurface φ) (X : CylCompleteHistory P φ hφ) :
    (cylCompleteHistoryTransportEquiv h φ hφ X).excess = X.excess := by
  change (cylEnergy P' X.interface : ℝ) - cylEnergy P' φ = (cylEnergy P X.interface : ℝ) - cylEnergy P φ
  rw [cylEnergy_congr h X.interface, cylEnergy_congr h φ]

end Transport

end
end TiltedIsing.Impl.Interface
end

/-!
## Cylinder histories depend on the period map only through its range
(Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; supporting, not a source display)

```lean
def cylCompleteHistoryTransportEquiv (h : P.range = P'.range) (φ : Cube → Bool)
    (hφ : IsMonotoneSurface φ) : CylCompleteHistory P φ hφ ≃ CylCompleteHistory P' φ hφ

theorem cylCompleteHistoryTransportEquiv_excess (h : P.range = P'.range) (φ) (hφ)
    (X : CylCompleteHistory P φ hφ) :
    (cylCompleteHistoryTransportEquiv h φ hφ X).excess = X.excess
```

Premise: `P : Λ →+ ℤ³`, `P' : Λ' →+ ℤ³` with equal range `Γ` (a hypothesis of the transport only;
discharged for the physical sector by `physicalSector_range`). The equivalence keeps every
surface, every defect configuration and the interface (the fields are definitionally unchanged);
only the supports are transported along the identification of the transverse quotient tori
`cylTorusEquiv` (equal transverse period lattices, `cylAxisPeriods_congr`). Constants: none.
-/
