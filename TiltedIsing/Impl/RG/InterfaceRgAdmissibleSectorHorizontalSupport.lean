-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorEnlargedGroups
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryHorizontalDot
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorMarkCover
import TiltedIsing.Impl.Interface.InterfaceMarkedGasPatternSeparation
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryCost

/-! # Reference-only support on windows with no horizontal tiles -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)

/-- Every actual history block in a gas group contributes a horizontal
tile, which survives in its chosen enlarged window (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGasEnlargedWindow_contains_horizontalTile
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryNormalizedGasData U s 0).Config)
    (B : (auxiliaryNormalizedGasData U s 0).Comp) (hB : Sum.inl B ∈ g.support) :
    let S := U.sectorEquiv s
    let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    ∃ q ∈ ((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s), q.2 = 2 := by
  intro S ref Q
  let X := B.val
  have hK : (Finset.univ : Finset (AuxiliaryHistoryBaseComponent X)) ∈
      auxiliaryHistoryExpandedComponents X := B.property.symm ▸ Finset.mem_singleton_self _
  obtain ⟨A, _⟩ := ((auxiliaryHistoryExpandedComponents_isOverlapPartition X).2.1 _ hK).1
  obtain ⟨z, hz⟩ := auxiliaryHistoryExpandedFootprint_contains_horizontalDot X h₃ A
  let q := cylOrientedFace (auxiliaryPeriodMap S) (columnReferenceFace (auxiliaryReference S) z)
  have hq : q ∈ auxiliaryHistoryExpandedFaces X :=
    Finset.mem_biUnion.mpr ⟨A, Finset.mem_univ _, hz⟩
  let p := (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S q.1)
  have hp : p ∈ (auxiliaryNormalizedGasData U s 0).pattern g :=
    Finset.mem_biUnion.mpr ⟨Sum.inl B, hB, Finset.mem_image_of_mem _ hq⟩
  have hwin := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1 g
  have hpQ : p ∈ Q g := hwin.1 hp
  let p' : ↥ref := ⟨p, hwin.2.1 hpQ⟩
  refine ⟨auxiliaryContactReferenceTile U s p',
    Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr hpQ), ?_⟩
  change (U.auxiliaryPlaquetteEquiv s p).1 = 2
  rw [show U.auxiliaryPlaquetteEquiv s p = auxiliaryBondOrbitEquiv S q.1 from
    Equiv.apply_symm_apply _ _]
  rfl

/-- A group supported on marks stays at its original window when the
interface budget dominates the mark carrier bound. -/
theorem auxiliaryGasEnlargedWindow_eq_raw_of_markSupport
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryNormalizedGasData U s 0).Config)
    (hno : ∀ B : (auxiliaryNormalizedGasData U s 0).Comp, Sum.inl B ∉ g.support) :
    (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose g =
      (auxiliaryNormalizedGasData U s 0).pattern g := by
  have hmass := auxiliaryGas_markUnion_card_le U s g
  let D := auxiliaryNormalizedGasData U s 0
  let F := g.support.filter fun o => match o with
    | .inl _ => False
    | .inr _ => True
  change ((F.biUnion D.foot).card : ℝ) ≤
    2 * (C₀ : ℝ) * ∑ o ∈ F, (g o : ℝ) * auxiliaryGasObjectCost U s o at hmass
  have hF : F = g.support := by
    apply Finset.filter_eq_self.mpr
    rintro (B | _) ho
    · exact (hno B ho).elim
    · trivial
  rw [hF] at hmass
  have hcost : 0 ≤ auxiliaryGasCost U s g := by
    unfold auxiliaryGasCost
    apply Finset.sum_nonneg
    rintro (B | ⟨m | x, d⟩) ho
    · exact (hno B ho).elim
    · change 0 ≤ (g _ : ℝ) * (U.family.mass (some s) m.1 : ℝ)
      positivity
    · change 0 ≤ (g _ : ℝ) * (U.family.mass (some s) x : ℝ)
      positivity
  exact ((auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose_spec.1 g).2.2.1
    (hmass.trans (mul_le_mul_of_nonneg_right hB hcost))

/-- A valid group whose actual enlarged window has no horizontal tiles has
only reference marks. This removes histories and attached interaction
marks before applying the period-lattice transport (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGasEnlargedWindow_referenceOnly_of_no_horizontalTile
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R)
    (g : (auxiliaryNormalizedGasData U s 0).Config)
    (hg : (auxiliaryNormalizedGasData U s 0).Valid g) :
    let S := U.sectorEquiv s
    let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    (∀ q ∈ ((Q g).subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s), q.2 ≠ 2) →
    (∀ o ∈ g.support, ∃ m : AuxiliaryReferenceMark U s, o = Sum.inr ⟨Sum.inl m, PUnit.unit⟩) ∧
      (2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β →
        Q g = (auxiliaryNormalizedGasData U s 0).pattern g) := by
  intro S ref Q hno
  have hblock (B : (auxiliaryNormalizedGasData U s 0).Comp) : Sum.inl B ∉ g.support := by
    intro hB
    obtain ⟨q, hq, hn⟩ := auxiliaryGasEnlargedWindow_contains_horizontalTile U s h₃ β L hL R hR g B hB
    exact hno q hq hn
  have honly : ∀ o ∈ g.support, ∃ m : AuxiliaryReferenceMark U s,
      o = Sum.inr ⟨Sum.inl m, PUnit.unit⟩ := by
    rintro (B | ⟨m | x, d⟩) ho
    · exact (hblock B ho).elim
    · change PUnit at d
      cases d
      exact ⟨m, rfl⟩
    · obtain ⟨B, hB⟩ := d.property.1
      exact (hblock B (Finsupp.mem_support_iff.mpr
        (hg.2.2 ⟨Sum.inr x, d⟩ (Finsupp.mem_support_iff.mp ho) B hB))).elim
  exact ⟨honly, fun hB => auxiliaryGasEnlargedWindow_eq_raw_of_markSupport
    U s h₃ β hB L hL R hR g hblock⟩

/-- A reference mark has one object in the normalized gas, with its original label
and incidence. The map keeps multiplicities when extended by `Finsupp.embDomain`. -/
def auxiliaryGasReferenceMarkEmbedding :
    AuxiliaryReferenceMark U s ↪ (auxiliaryNormalizedGasData U s 0).Obj where
  toFun m := Sum.inr ⟨Sum.inl m, PUnit.unit⟩
  inj' := by
    intro a b h
    exact Sum.inl.inj (congrArg Sigma.fst (Sum.inr.inj h))

/-- The inclusion of the reference-only configurations preserves their
actual activity, including the incidence denominator and multiplicity factorial. -/
theorem auxiliaryGasReferenceMarkEmbedding_weight
    (t : ℝ) (c : AuxiliaryReferenceMark U s →₀ ℕ) :
    let e := auxiliaryGasReferenceMarkEmbedding U s
    (auxiliaryNormalizedGasData U s t).weight (c.embDomain e) = auxiliaryReferenceConfigWeight U s t c := by
  intro e
  let G := auxiliaryNormalizedGasData U s t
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
  change G.weight (c.embDomain e) = _
  rw [GasData.weight, ite_eq_left hv, Finsupp.prod_embDomain]
  rfl

/-- A contributing regrouped block on a window without horizontal tiles
is a single reference-mark group. Above the carrier threshold it has no
enlargement. This is the geometric reduction to the reference-only gas
for windows shared with zero-vertical sectors (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
theorem auxiliaryGasSingleReferenceGroup_of_no_horizontalTile
    (h₃ : AuxiliarySectorVerticalActive (U.sectorEquiv s)) (β : ℝ)
    (hB : 2 * (C₀ : ℝ) ≤ interfaceHistoryBudget β)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) (t : ℝ)
    (F : Finset (auxiliaryNormalizedGasData U s t).Config)
    (hF : ValidFamily (auxiliaryNormalizedGasData U s t).ov F) :
    let S := U.sectorEquiv s
    let ref := interfacePerturbedContactFaces U s (auxiliaryReference S)
    let Q := (auxiliaryGas_exists_enlargedGroupWindows U s h₃ β L hL R hR).choose
    let P := mixedFamilyPattern Q F
    mixedComponents Q F = {F} →
    (∀ q ∈ (P.subtype (· ∈ ref)).map (auxiliaryContactReferenceTile U s), q.2 ≠ 2) →
    (auxiliaryNormalizedGasData U s t).weight (familyConfig F) ≠ 0 →
    ∃ c : AuxiliaryReferenceMark U s →₀ ℕ,
      let g := c.embDomain (auxiliaryGasReferenceMarkEmbedding U s)
      F = {g} ∧ Q g = (auxiliaryNormalizedGasData U s 0).pattern g ∧
        (auxiliaryNormalizedGasData U s t).weight (familyConfig F) = auxiliaryReferenceConfigWeight U s t c := by
  intro S ref Q P hblock hno hw
  let G := auxiliaryNormalizedGasData U s t
  let D := auxiliaryNormalizedGasData U s 0
  have hv (g : G.Config) (hg : g ∈ F) : D.Valid g := by
    have ht := familyConfig_prod G.ov G.weight
      (fun _ _ hs => GasData.weight_add hs) G.weight_zero F hF
    have hn : G.weight g ≠ 0 := fun hz => hw (ht.trans (Finset.prod_eq_zero hg hz))
    by_contra h
    exact hn (by simp [GasData.weight, show ¬ G.Valid g from h])
  have hgroup (g : G.Config) (hg : g ∈ F) :
      (∀ o ∈ g.support, ∃ m : AuxiliaryReferenceMark U s, o = Sum.inr ⟨Sum.inl m, PUnit.unit⟩) ∧
        Q g = D.pattern g := by
    obtain ⟨hm, he⟩ := auxiliaryGasEnlargedWindow_referenceOnly_of_no_horizontalTile U s h₃ β L hL R hR
      g (hv g hg) (fun q hq => hno q (by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
        exact Finset.mem_map_of_mem _ (Finset.mem_subtype.mpr
          (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_subtype.mp hp⟩))))
    exact ⟨hm, he hB⟩
  obtain ⟨hFne, hconn⟩ := (mixedComponents_isOverlapPartition Q F).2.1 F
    (hblock.symm ▸ Finset.mem_singleton_self F)
  let graph := (overlapGraph Q).induce (F : Set G.Config)
  have he : graph = ⊥ := by
    ext x y
    change (x.val ≠ y.val ∧ ¬ Disjoint (Q x.val) (Q y.val)) ↔ False
    refine ⟨fun h => h.2 ?_, False.elim⟩
    rw [(hgroup x.val x.property).2, (hgroup y.val y.property).2]
    have hp := pattern_disjoint_of_separated G (hF.2 x.val x.property y.val y.property h.1)
    unfold GasData.pattern at hp ⊢
    rwa [auxiliaryGas_foot_eq U s t 0] at hp
  have hsub : Subsingleton ↥(F : Set G.Config) :=
    (SimpleGraph.connected_bot_iff.mp (he ▸ hconn)).1
  obtain ⟨g, hg⟩ := hFne
  have huniq : F = {g} := by
    ext x
    rw [Finset.mem_singleton]
    exact ⟨fun hx => congrArg (fun q : ↥(F : Set G.Config) => q.val)
      (hsub.elim ⟨x, hx⟩ ⟨g, hg⟩), fun eq => eq.symm ▸ hg⟩
  let e := auxiliaryGasReferenceMarkEmbedding U s
  have hrange : ↑g.support ⊆ Set.range e := by
    intro o ho
    obtain ⟨m, hm⟩ := (hgroup g hg).1 o ho
    exact ⟨m, hm.symm⟩
  let c := Finsupp.comapDomain e g e.injective.injOn
  have hc : c.embDomain e = g := Finsupp.embDomain_comapDomain hrange
  refine ⟨c, ?_⟩
  dsimp only
  have hwt := auxiliaryGasReferenceMarkEmbedding_weight U s t c
  change G.weight (c.embDomain e) = _ at hwt
  change F = {c.embDomain e} ∧ Q (c.embDomain e) = D.pattern (c.embDomain e) ∧ _
  rw [hc] at hwt ⊢
  exact ⟨huniq, (hgroup g hg).2, by simpa only [huniq, familyConfig, Finset.sum_singleton] using hwt⟩

end
end TiltedIsing.Impl.RG
