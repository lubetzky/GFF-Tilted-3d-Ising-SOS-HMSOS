-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryGasIdentity
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPatternFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryAllSectors

/-! # Transport of the absolute budget to actual normalized gas patterns -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Interface.MarkedGas TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector) (t : ℝ)

local notation "S₀" => U.sectorEquiv s
local notation "gas" => auxiliaryNormalizedGasData U s t
local notation "ref" => auxiliaryReference S₀
local notation "Face" => U.family.Plaquette (some s)
local notation "Orbit" => CylOrientedFace (auxiliaryPeriodMap S₀)

/-- The normalized mark has exactly the same reference footprint as its original mark. -/
theorem auxiliaryEligibleMarkEquiv_footprint
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))
    (m : {m : AuxiliaryReferenceMark U s ⊕ AuxiliaryInteractionMark U s X //
      AuxiliaryActualMarkEligible U s hS X m}) :
    (gas).lf ((auxiliaryEligibleMarkEquiv U s t hS X m).val.1) =
      auxiliaryMarkFootprint U s X m.val := by
  rcases m with ⟨m | m, hm⟩ <;> rfl

/-- Normalizing each block and its marks preserves the complete reference pattern of a term. -/
theorem auxiliaryJointGasEquiv_pattern
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (p : {p : AuxiliaryJointMarkConfig U s // AuxiliaryJointEligible U s hS p}) :
    (gas).pattern (auxiliaryJointGasEquiv U s t hS p).val =
      auxiliaryWindowContactFaces U s (auxiliaryHistoryExpandedFaces p.val.1) ∪
        p.val.2.support.biUnion (auxiliaryMarkFootprint U s p.val.1) := by
  let X := p.val.1
  let e := auxiliaryEligibleMarkEquiv U s t hS X
  let a := p.val.2.subtypeDomain (AuxiliaryActualMarkEligible U s hS X)
  let b := Finsupp.domCongr e a
  let F := auxiliaryNormalizedBlocks (S := U.sectorEquiv s) hS X
  have hb : b = a.embDomain e.toEmbedding := by
    rw [Finsupp.embDomain_eq_mapDomain]
    exact Finsupp.equivMapDomain_eq_mapDomain e a
  have hMark (m : Σ x : (gas).Lab, (gas).Mk x) :
      m ∈ b.extendDomain.support ↔ ∃ r : {m // AuxiliaryActualMarkEligible U s hS X m},
        r.val ∈ p.val.2.support ∧ (e r).val = m := by
    rw [Finsupp.extendDomain_eq_embDomain_subtype, hb, Finsupp.support_embDomain, Finsupp.support_embDomain]
    simp only [Finset.mem_map, Finsupp.support_subtypeDomain, Finset.mem_subtype,
      Function.Embedding.subtype_apply, Equiv.coe_toEmbedding, a]
    exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, he⟩ => ⟨r, hr, he⟩,
      fun ⟨r, hr, he⟩ => ⟨e r, ⟨r, hr, rfl⟩, he⟩⟩
  have hBlock : F.biUnion (auxiliaryNormalizedBlockFootprint U s) =
      auxiliaryWindowContactFaces U s (auxiliaryHistoryExpandedFaces X) := by
    rw [← auxiliaryNormalizedBlocks_window hS X]
    ext q
    simp only [auxiliaryNormalizedBlockFootprint, auxiliaryWindowContactFaces, Finset.mem_biUnion,
      Finset.mem_image]
    exact ⟨fun ⟨B, hB, r, hr, he⟩ => ⟨r, ⟨B, hB, hr⟩, he⟩,
      fun ⟨r, ⟨B, hB, hr⟩, he⟩ => ⟨B, hB, r, hr, he⟩⟩
  change (gas).pattern ((auxiliaryGasBlocksCounts F).sumElim b.extendDomain) = _
  unfold GasData.pattern
  rw [Finsupp.sumElim_support, auxiliaryGasBlocksCounts_support, ← hBlock]
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨o, ho, hq⟩
    rcases o with B | m
    · exact Or.inl ⟨B, Finset.inl_mem_disjSum.mp ho, hq⟩
    · obtain ⟨r, hr, rfl⟩ := (hMark m).mp (Finset.inr_mem_disjSum.mp ho)
      exact Or.inr ⟨r.val, hr, (auxiliaryEligibleMarkEquiv_footprint U s t hS X r) ▸ hq⟩
  · rintro (⟨B, hB, hq⟩ | ⟨m, hm, hq⟩)
    · exact ⟨.inl B, Finset.inl_mem_disjSum.mpr hB, hq⟩
    · let r : {m // AuxiliaryActualMarkEligible U s hS X m} := ⟨m, p.2 m hm⟩
      refine ⟨.inr (e r).val, Finset.inr_mem_disjSum.mpr ((hMark _).mpr ⟨r, hm, rfl⟩), ?_⟩
      change q ∈ (gas).lf (e r).val.1
      exact (auxiliaryEligibleMarkEquiv_footprint U s t hS X r).symm ▸ hq

/-- A cylinder face in any expanded history window is a reference face orbit. -/
theorem auxiliaryHistoryExpandedFaces_subset_reference (X : AuxiliaryInterfaceHistory S₀) :
    (auxiliaryHistoryExpandedFaces X : Set Orbit) ⊆
      cylOrientedFace (auxiliaryPeriodMap S₀) '' orientedReferenceFaces ref := by
  intro q hq
  obtain ⟨C, _, hc⟩ := Finset.mem_biUnion.mp hq
  rw [← Finset.mem_coe, auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset] at hc
  obtain ⟨p, hp, rfl⟩ := hc
  exact ⟨p, hp.1, rfl⟩

/-- An auxiliary history lies in a reference window exactly when its entire expanded
window lies in it. -/
theorem auxiliaryHistoryExpandedFaces_subset_iff (X : AuxiliaryInterfaceHistory S₀)
    (W : Finset Orbit) :
    auxiliaryHistoryExpandedFaces X ⊆ W ↔ X.history.ExpandedFootprintsIn (W : Set Orbit) := by
  have hC (C : AuxiliaryHistoryBaseComponent X) :
      (auxiliaryHistoryExpandedFootprint X C : Set Orbit) =
      cylOrientedFace (auxiliaryPeriodMap S₀) '' cylInterfaceExpandedFootprint X.history C := by
    rw [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
  constructor
  · intro h C q hq
    have hm : q ∈ (auxiliaryHistoryExpandedFootprint X C : Set Orbit) := (hC C).symm ▸ hq
    exact h (Finset.mem_biUnion.mpr ⟨C, Finset.mem_univ _, hm⟩)
  · intro h q hq
    obtain ⟨C, _, hq⟩ := Finset.mem_biUnion.mp hq
    exact h C (hC C ▸ (show q ∈ (auxiliaryHistoryExpandedFootprint X C : Set Orbit) from hq))

/-- The contact coordinates reflect containment of actual expanded windows in a given
reference window. The occupied-side tag is determined throughout the reference. -/
theorem auxiliaryHistoryContactWindow_subset_iff (X : AuxiliaryInterfaceHistory S₀)
    (W : Finset Orbit)
    (hW : (W : Set Orbit) ⊆ cylOrientedFace (auxiliaryPeriodMap S₀) '' orientedReferenceFaces ref) :
    auxiliaryWindowContactFaces U s (auxiliaryHistoryExpandedFaces X) ⊆ auxiliaryWindowContactFaces U s W ↔
      X.history.ExpandedFootprintsIn (W : Set Orbit) := by
  rw [← auxiliaryHistoryExpandedFaces_subset_iff U s X W]
  let e (q : Orbit) := (U.auxiliaryPlaquetteEquiv s).symm (auxiliaryBondOrbitEquiv S₀ q.1)
  have htag {q : Orbit}
      (hq : q ∈ cylOrientedFace (auxiliaryPeriodMap S₀) '' orientedReferenceFaces ref) : q.2 = true := by
    obtain ⟨p, hp, rfl⟩ := hq
    exact (orientedReferenceFace_positive_of_monotone ref (auxiliaryReference_isMonotone S₀) p hp).1
  constructor
  · intro h q hq
    have he : e q ∈ auxiliaryWindowContactFaces U s W :=
      h (Finset.mem_image_of_mem e hq)
    obtain ⟨r, hr, hqr⟩ := Finset.mem_image.mp he
    have hs : r.1 = q.1 :=
      (auxiliaryBondOrbitEquiv S₀).injective ((U.auxiliaryPlaquetteEquiv s).symm.injective hqr)
    have ht : r.2 = q.2 := (htag (hW hr)).trans
      (htag (auxiliaryHistoryExpandedFaces_subset_reference U s X hq)).symm
    exact Prod.ext hs ht ▸ hr
  · exact Finset.image_subset_image

/-- The gas pattern in the contact window tests exactly the original stage footprints
and the footprints of every mark with positive multiplicity. -/
theorem auxiliaryJointGasEquiv_pattern_subset_iff
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (p : {p : AuxiliaryJointMarkConfig U s // AuxiliaryJointEligible U s hS p})
    (W : Finset Orbit)
    (hW : (W : Set Orbit) ⊆ cylOrientedFace (auxiliaryPeriodMap S₀) '' orientedReferenceFaces ref) :
    (gas).pattern (auxiliaryJointGasEquiv U s t hS p).val ⊆ auxiliaryWindowContactFaces U s W ↔
      p.val.1.history.ExpandedFootprintsIn (W : Set Orbit) ∧
      ∀ m ∈ p.val.2.support, auxiliaryMarkFootprint U s p.val.1 m ⊆ auxiliaryWindowContactFaces U s W := by
  rw [auxiliaryJointGasEquiv_pattern, Finset.union_subset_iff,
    auxiliaryHistoryContactWindow_subset_iff U s p.val.1 W hW]
  exact and_congr_right fun _ => Finset.biUnion_subset

/-- The absolute local series of the normalized gas is the original
labelled-series absolute sum on the same matching cylinder. -/
theorem auxiliaryGasWindowAbsSum_eq
    (hS : AuxiliarySectorVerticalActive (U.sectorEquiv s))
    (W : Finset Orbit)
    (hW : (W : Set Orbit) ⊆ cylOrientedFace (auxiliaryPeriodMap S₀) '' orientedReferenceFaces ref) :
    (∑' g : (gas).Config, if (gas).pattern g ⊆ auxiliaryWindowContactFaces U s W then
        (gas).absWeight g else 0) =
      interfaceAuxiliaryMarkedWindowAbsSum U s t W := by
  let D := auxiliaryWindowContactFaces U s W
  let βg (g : (gas).Config) : ℝ≥0∞ := if (gas).pattern g ⊆ D then (gas).absWeight g else 0
  let βh (p : AuxiliaryJointMarkConfig U s) : ℝ≥0∞ :=
    if p.1.history.ExpandedFootprintsIn (W : Set Orbit) ∧
        (∀ m ∈ p.2.support, auxiliaryMarkFootprint U s p.1 m ⊆ D)
    then ENNReal.ofReal |auxiliaryHistoryMarkedConfigWeight U s t p.1 p.2| else 0
  have hg : Function.support βg ⊆ {g | (gas).Valid g} := by
    intro g h
    by_contra hn
    change ¬ (gas).Valid g at hn
    exact h (by simp [βg, GasData.absWeight, GasData.weight, hn])
  have hh : Function.support βh ⊆ {p | AuxiliaryJointEligible U s hS p} := by
    intro p h
    by_contra hp
    exact h (by simp [βh, auxiliaryJointWeight_zero_of_ineligible U s t hS p hp])
  let e := auxiliaryJointGasEquiv U s t hS
  have he (p : {p : AuxiliaryJointMarkConfig U s // AuxiliaryJointEligible U s hS p}) :
      βg (e p).val = βh p.val := by
    change (if (gas).pattern (e p).val ⊆ D then (gas).absWeight (e p).val else 0) = _
    have htest := auxiliaryJointGasEquiv_pattern_subset_iff U s t hS p W hW
    have hweight : (gas).absWeight (e p).val =
        ENNReal.ofReal |auxiliaryHistoryMarkedConfigWeight U s t p.val.1 p.val.2| :=
      congrArg (fun z : ℝ => ENNReal.ofReal |z|) (auxiliaryJointGasEquiv_weight U s t hS p)
    unfold βh
    by_cases hw : (gas).pattern (e p).val ⊆ auxiliaryWindowContactFaces U s W
    · rw [ite_eq_left hw, ite_eq_left (htest.mp hw)]
      exact hweight
    · rw [ite_eq_right hw, ite_eq_right (fun h => hw (htest.mpr h))]
  change (∑' g, βg g) = _
  calc
    (∑' g, βg g) = ∑' p, βh p := by
      rw [← tsum_subtype_eq_of_support_subset hg, ← tsum_subtype_eq_of_support_subset hh]
      exact (e.tsum_eq (fun g => βg g.val)).symm.trans (tsum_congr he)
    _ = interfaceAuxiliaryMarkedWindowAbsSum U s t W := by
      unfold interfaceAuxiliaryMarkedWindowAbsSum
      let Ω : Set (AuxiliaryInterfaceHistory S₀) := {X | X.history.ExpandedFootprintsIn (W : Set Orbit)}
      let z (X : AuxiliaryInterfaceHistory S₀) :=
        ∑' m : AuxiliaryHistoryMarkConfig U s X,
          if ∀ a ∈ m.support, auxiliaryMarkFootprint U s X a ⊆ D
          then ENNReal.ofReal |auxiliaryHistoryMarkedConfigWeight U s t X m| else 0
      rw [ite_eq_left hS, ENNReal.tsum_sigma']
      change (∑' X : AuxiliaryInterfaceHistory S₀, ∑' m, βh ⟨X, m⟩) =
        ∑' X : Ω, z X.val
      refine Eq.trans ?_ (tsum_subtype Ω z).symm
      apply tsum_congr
      intro X
      by_cases hx : X ∈ Ω
      · rw [Set.indicator_of_mem hx]
        apply tsum_congr
        intro m
        have hx' : X.history.ExpandedFootprintsIn (W : Set Orbit) := hx
        simp only [βh, hx', true_and]
      · rw [Set.indicator_of_notMem hx]
        have hx' : ¬ X.history.ExpandedFootprintsIn (W : Set Orbit) := hx
        simp [βh, hx']

/-- Any one raw group-pattern envelope is bounded by the absolute gas sum in its window. -/
theorem auxiliaryGasEnvelope_le_window (P : Finset Face) (W : Finset Orbit)
    (hP : P ⊆ auxiliaryWindowContactFaces U s W) :
    (gas).envelope P ≤ ∑' g : (gas).Config,
      if (gas).pattern g ⊆ auxiliaryWindowContactFaces U s W then (gas).absWeight g else 0 := by
  let f (g : (gas).Config) := if (gas).pattern g ⊆ auxiliaryWindowContactFaces U s W then (gas).absWeight g else 0
  change (∑' g : (gas).GroupsAt P, (gas).absWeight g.val) ≤ ∑' g, f g
  calc
    (∑' g : (gas).GroupsAt P, (gas).absWeight g.val) =
        ∑' g : (gas).GroupsAt P, f g.val := by
      apply tsum_congr
      intro g
      have hg : (gas).pattern g.val ⊆ auxiliaryWindowContactFaces U s W := g.2.2.symm ▸ hP
      exact (ite_eq_left hg).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective f

/-- The all-sector finite-window absolute budget bounds the actual normalized gas
envelope on every active matching cylinder. -/
theorem auxiliaryGasEnvelope_absBudget {C₀ : ℕ} (V : InterfacePerturbation C₀) :
    ∃ C c t₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ u ≥ t₀, ∀ (w : V.family.Sector)
      (_hS : AuxiliarySectorVerticalActive (V.sectorEquiv w))
      (W : Finset (CylOrientedFace (auxiliaryPeriodMap (V.sectorEquiv w)))),
      (W : Set _) ⊆ cylOrientedFace (auxiliaryPeriodMap (V.sectorEquiv w)) ''
        orientedReferenceFaces (auxiliaryReference (V.sectorEquiv w)) →
      ∀ P : Finset (V.family.Plaquette (some w)), P ⊆ auxiliaryWindowContactFaces V w W →
      (auxiliaryNormalizedGasData V w u).envelope P ≤
        ENNReal.ofReal (Real.exp ((3 * (V.normC * Real.exp (-V.normc * u)) +
          C * Real.exp (-c * (u - V.normC * Real.exp (-V.normc * u)))) * (W.card : ℝ))) := by
  obtain ⟨C, c, t₀, hC, hc, hBudget⟩ := interfaceAuxiliaryMarkedAllSectors_absBudget V
  refine ⟨C, c, t₀, hC, hc, ?_⟩
  intro u hu w hS W hW P hP
  exact (auxiliaryGasEnvelope_le_window V w u P W hP).trans
    ((auxiliaryGasWindowAbsSum_eq V w u hS W hW).le.trans (hBudget u hu w W hW))

end
end TiltedIsing.Impl.Interface
