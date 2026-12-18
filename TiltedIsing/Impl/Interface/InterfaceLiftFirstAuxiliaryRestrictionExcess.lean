-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryIsolatedBlocks
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryOldCover
import TiltedIsing.Impl.Interface.InterfacePerturbedCylReplacementPatch
import TiltedIsing.Impl.Interface.InterfacePerturbedCylRemovedFaces
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryExcess

import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryInnerNeighborhood
import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryVerticalNeighborhood

/-! # Excess preservation of each revised retained defect -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}

local notation "Pₛ" => auxiliaryPeriodMap S

/-- The base component containing an original owner. -/
def auxiliaryLiftFirstOwnerComponent (X : AuxiliaryInterfaceHistory S) (d : AuxiliaryOldOwner X) : AuxiliaryLiftFirstBaseComponent X :=
  (cylLiftFirstInterfaceBaseOverlapGraph (X.history.lower) (X.history.verticalDefects)).connectedComponentMk
    (d.elim (cylLiftFirstInterfaceLowerBaseObject (X.history.lower) (X.history.verticalDefects)) Sum.inr)

/-- Allocate every original owner's excess once to the actual expanded overlap
block that contains its base component (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirst_blockExcess_eq_ownerSum (X : AuxiliaryInterfaceHistory S)
    (K : Finset (AuxiliaryLiftFirstBaseComponent X)) :
    (∑ B ∈ K, (cylLiftFirstInterfaceBaseFootprintComponents (X.history.lower) (X.history.verticalDefects) B).2) =
      ∑ d : AuxiliaryOldOwner X, if auxiliaryLiftFirstOwnerComponent X d ∈ K
        then auxiliaryOldOwnerExcess X d else 0 := by
  have hbase (B : AuxiliaryLiftFirstBaseComponent X) :
      (cylLiftFirstInterfaceBaseFootprintComponents (X.history.lower) (X.history.verticalDefects) B).2 =
        ∑ d : AuxiliaryOldOwner X, if auxiliaryLiftFirstOwnerComponent X d = B
          then auxiliaryOldOwnerExcess X d else 0 := by
    unfold cylLiftFirstInterfaceBaseFootprintComponents
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [auxiliaryLiftFirstOwnerComponent, auxiliaryOldOwnerExcess, Sum.elim_inl, Sum.elim_inr,
      cylLiftFirstInterfaceBaseObjectExcess, SimpleGraph.ConnectedComponent.mem_supp_iff]
    congr 1
    unfold cylLiftFirstHistoryComponentExcess
    simp only [Finset.ite_sum_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [Fintype.sum_eq_single ((cylLiftFirstHistoryOverlapGraph X.history.lower).connectedComponentMk d)]
    · simp only [cylLiftFirstInterfaceLowerBaseObject, ite_true]
      rfl
    · intro a ha
      by_cases h : (cylLiftFirstInterfaceBaseOverlapGraph (X.history.lower) (X.history.verticalDefects)).connectedComponentMk (Sum.inl a) = B
      · simp [h, Ne.symm ha]
      · simp [h]
  simp_rw [hbase]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]

private theorem cylDefect_excess_eq_of_nbhd2
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    {i : Fin 3} {a b : Cube → Bool} (u : CylAxisDefect Pₛ i a) (v : CylAxisDefect Pₛ i b)
    (ha : CylPeriodic Pₛ a ∧ HasVerticalEnds a) (hb : CylPeriodic Pₛ b ∧ HasVerticalEnds b)
    (hs : u.support = v.support)
    (href : ∀ c, axisPlanePoint i c ∈ nbhd2 (cylAxisSupportLift Pₛ i u.support) → a c = b c)
    (hspin : ∀ c, axisPlanePoint i c ∈ cylAxisSupportLift Pₛ i u.support →
      u.configuration c = v.configuration c) :
    (cylEnergy Pₛ u.configuration : ℝ) - cylEnergy Pₛ a =
      (cylEnergy Pₛ v.configuration : ℝ) - cylEnergy Pₛ b := by
  let hinj := cylNoVerticalPeriod_auxiliary S hS
  let hfin := cylFiniteIndex_auxiliary S hS
  let Q := cylQuotient Pₛ hinj hfin
  let A := TransverseQuotientSites Q × Fin 3 × ℤ
  let e (σ : Cube → Bool) (x : A) : ℤ :=
    let c := cylRepCube hinj hfin x.1 x.2.2
    if σ c ≠ σ (c + TiltedIsing.unitVec x.2.1) then 1 else 0
  have he (σ : Cube → Bool) : Function.support (e σ) = cylParamBonds hinj hfin σ := by
    ext x
    change e σ x ≠ 0 ↔ _
    by_cases hx : x ∈ cylParamBonds hinj hfin σ
    · refine iff_of_true ?_ hx
      change (if _ then (1 : ℤ) else 0) ≠ 0
      rw [ite_eq_left (show σ _ ≠ σ (_ + TiltedIsing.unitVec x.2.1) from hx)]
      decide
    · refine iff_of_false ?_ hx
      change ¬ (if _ then (1 : ℤ) else 0) ≠ 0
      rw [ite_eq_right (show ¬ (σ _ ≠ σ (_ + TiltedIsing.unitVec x.2.1)) from hx)]
      intro h
      exact h rfl
  have hf {σ : Cube → Bool} (h : HasVerticalEnds σ) : Function.HasFiniteSupport (e σ) := by
    rw [Function.HasFiniteSupport, he]
    exact cylParamBonds_finite h
  have heSum {σ : Cube → Bool} (hp : CylPeriodic Pₛ σ) (hd : HasVerticalEnds σ) :
      (∑ᶠ x, e σ x) = (cylEnergy Pₛ σ : ℤ) := by
    let W := cylParamBonds_finite (hinj := hinj) (hfin := hfin) hd
    rw [finsum_eq_sum_of_support_subset _ (s := W.toFinset)]
    · calc
        _ = ∑ _x ∈ W.toFinset, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro x hx
          have h : σ (cylRepCube hinj hfin x.1 x.2.2) ≠
              σ (cylRepCube hinj hfin x.1 x.2.2 + TiltedIsing.unitVec x.2.1) :=
            W.mem_toFinset.mp hx
          exact ite_eq_left h
        _ = (_ : ℤ) := by
          have hW : W.toFinset.card = cylEnergy Pₛ σ := by
            rw [← Set.ncard_eq_toFinset_card _ W, cylEnergy, cylBondOrbits_eq hinj hfin hp,
              Set.ncard_image_of_injective _ (cylParamMap_injective hinj hfin)]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hW]
    · rw [he, W.coe_toFinset]
  have hpoint (x : A) : e u.configuration x - e a x = e v.configuration x - e b x := by
    let c := cylRepCube hinj hfin x.1 x.2.2
    let d := c + TiltedIsing.unitVec x.2.1
    let D := cylAxisSupportLift Pₛ i u.support
    have hD : D = cylAxisSupportLift Pₛ i v.support := congrArg (cylAxisSupportLift Pₛ i) hs
    have hrelative := axisBondColumns_related i (c, x.2.1)
    have hdist {y z : Square} (h : y = z ∨ SqStarAdj y z) : sqStarDist y z ≤ 2 := by
      rcases h with rfl | h
      · simp [sqStarDist_eq_supDist]
      · rw [sqStarDist_eq_supDist, h.2]
        decide
    have hlocal {z : Cube} (hz : axisPlanePoint i z ∈ nbhd2 D) :
        u.configuration z = v.configuration z := by
      by_cases hk : axisPlanePoint i z ∈ D
      · exact hspin z hk
      · rw [cylDefect_eq_off_support u z hk, cylDefect_eq_off_support v z (hD ▸ hk)]
        exact href z hz
    change ((if u.configuration c ≠ u.configuration d then 1 else 0) -
      (if a c ≠ a d then 1 else 0) : ℤ) =
      (if v.configuration c ≠ v.configuration d then 1 else 0) -
      (if b c ≠ b d then 1 else 0)
    by_cases h : axisPlanePoint i c ∈ D ∨ axisPlanePoint i d ∈ D
    · have hn : axisPlanePoint i c ∈ nbhd2 D ∧ axisPlanePoint i d ∈ nbhd2 D := by
        rcases h with hc | hd
        · exact ⟨mem_nbhd2_of_sqStarDist_le hc (hdist (Or.inl rfl)),
            mem_nbhd2_of_sqStarDist_le hc
              (hdist (hrelative.imp Eq.symm fun h => sqStarGraph.adj_symm h))⟩
        · exact ⟨mem_nbhd2_of_sqStarDist_le hd (hdist hrelative),
            mem_nbhd2_of_sqStarDist_le hd (hdist (Or.inl rfl))⟩
      rw [hlocal hn.1, hlocal hn.2, href c hn.1, href d hn.2]
    · have hn := not_or.mp h
      rw [cylDefect_eq_off_support u c hn.1, cylDefect_eq_off_support u d hn.2,
        cylDefect_eq_off_support v c (hD ▸ hn.1), cylDefect_eq_off_support v d (hD ▸ hn.2)]
      simp only [sub_self]
  have h := congrArg (fun g : A → ℤ => ∑ᶠ x, g x) (funext hpoint)
  change (∑ᶠ x, (e u.configuration x - e a x)) =
    (∑ᶠ x, (e v.configuration x - e b x)) at h
  rw [finsum_sub_distrib (hf u.periodicBubbleFree.2.1) (hf ha.2),
    finsum_sub_distrib (hf v.periodicBubbleFree.2.1) (hf hb.2),
    heSum u.periodicBubbleFree.1 u.periodicBubbleFree.2.1, heSum ha.1 ha.2,
    heSum v.periodicBubbleFree.1 v.periodicBubbleFree.2.1, heSum hb.1 hb.2] at h
  exact_mod_cast h

variable (X : AuxiliaryInterfaceHistory S) (keep : AuxiliaryLiftFirstBaseComponent X → Prop)
  (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)

local notation "Yₛ" => auxiliaryLiftFirstRestrictedHistory X keep hS

/-- The actual retained inner defect and its original state have equal stage
excess, by matching the reference on every bond that meets the defect. -/
theorem auxiliaryLiftFirstRestrictedInnerIndex_excess (d : CylHistoryInnerDefect (Yₛ).history.lower) :
    cylHistoryDefectExcess (Yₛ).history.lower (Sum.inr d) =
      cylHistoryDefectExcess X.history.lower
        (Sum.inr (auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS d).val) := by
  let g := auxiliaryLiftFirstRestrictedInnerIndexEquiv X keep hS d
  obtain ⟨hs, hspin⟩ := auxiliaryLiftFirstRestrictedInnerIndex_on_support X keep hS d
  apply cylDefect_excess_eq_of_nbhd2 hS d.val g.val.val
    (Yₛ).history.lower.intermediatePeriodic X.history.lower.intermediatePeriodic hs _ hspin
  intro c hc
  apply auxiliaryLiftFirstRestrictedIntermediate_innerNeighborhood_eq X keep g.val g.property c
  rwa [hs] at hc

/-- The actual retained vertical defect has the same stage excess as its
original copy, using the recomputed lower reference on the defect collar. -/
theorem auxiliaryLiftFirstRestrictedVerticalIndex_excess (d : ↥(Yₛ).history.verticalDefects) :
    cylLiftFirstInterfaceBaseObjectExcess (Yₛ).history.lower (Yₛ).history.verticalDefects (Sum.inr d) =
      cylLiftFirstInterfaceBaseObjectExcess X.history.lower X.history.verticalDefects
        (Sum.inr (auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS d).val) := by
  let g := auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS d
  obtain ⟨hs, hspin⟩ := auxiliaryLiftFirstRestrictedVerticalIndex_on_support X keep hS d
  apply cylDefect_excess_eq_of_nbhd2 hS d.val g.val.val
    (Yₛ).history.lower.finalPeriodic X.history.lower.finalPeriodic hs _ hspin
  intro c hc
  rw [hs] at hc
  exact (auxiliaryLiftFirstRestrictedLower_neighborhood_eq X hS keep g.val g.property
    (axisPlanePoint 2 c) hc c.2.2).2

/-- The exact stage allocations of the selected base components add to
the excess of the reconstructed auxiliary restriction (the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). In particular this applies to a single base component
even if its expanded footprint meets another component's expansion. -/
theorem auxiliaryLiftFirstRestrictedHistory_excess_eq (K : Finset (AuxiliaryLiftFirstBaseComponent X)) :
    (auxiliaryLiftFirstRestrictedHistory X (· ∈ K) hS).history.excess =
      ∑ B ∈ K, (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).2 := by
  let keep := fun d => d ∈ K
  let Y := auxiliaryLiftFirstRestrictedHistory X keep hS
  let eLower := auxiliaryLiftFirstRestrictedLowerIndexEquiv X keep hS
  let eVert := auxiliaryLiftFirstRestrictedVerticalIndexEquiv X keep hS
  let e : AuxiliaryOldOwner Y ≃
      {d : AuxiliaryOldOwner X // auxiliaryLiftFirstOwnerComponent X d ∈ K} :=
    (Equiv.sumCongr eLower eVert).trans
      (Equiv.subtypeSum (p := fun d : AuxiliaryOldOwner X =>
        auxiliaryLiftFirstOwnerComponent X d ∈ K)).symm
  have hD (d : AuxiliaryOldOwner Y) :
      auxiliaryOldOwnerExcess Y d = auxiliaryOldOwnerExcess X (e d).val := by
    rcases d with (d | d) | d
    · rfl
    · exact auxiliaryLiftFirstRestrictedInnerIndex_excess X keep hS d
    · exact auxiliaryLiftFirstRestrictedVerticalIndex_excess X keep hS d
  change Y.history.excess = _
  calc
    _ = ∑ d : AuxiliaryOldOwner Y, auxiliaryOldOwnerExcess Y d := by
      rw [auxiliaryHistory_excess_eq_defectSums]
      conv_rhs => rw [Fintype.sum_sum_type]
      rfl
    _ = ∑ d : {d : AuxiliaryOldOwner X // auxiliaryLiftFirstOwnerComponent X d ∈ K},
        auxiliaryOldOwnerExcess X d.val :=
      Fintype.sum_equiv e _ _ hD
    _ = _ := by
      rw [auxiliaryLiftFirst_blockExcess_eq_ownerSum, ← Finset.sum_filter]
      let p (d : AuxiliaryOldOwner X) := auxiliaryLiftFirstOwnerComponent X d ∈ K
      exact (Finset.sum_subtype (p := p) (Finset.univ.filter p)
        (fun d => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        (auxiliaryOldOwnerExcess X)).symm

/-- The excess of one actual isolated reconstruction is exactly the
original base component's allocated excess. -/
theorem auxiliaryLiftFirst_isolatedExcess_eq (B : AuxiliaryLiftFirstBaseComponent X) :
    (auxiliaryLiftFirstRestrictedHistory X (· = B) hS).history.excess =
      (cylLiftFirstInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).2 := by
  have he : (fun D : AuxiliaryLiftFirstBaseComponent X => D = B) =
      (fun D => D ∈ ({B} : Finset _)) := by
    funext D
    exact propext Finset.mem_singleton.symm
  rw [he, auxiliaryLiftFirstRestrictedHistory_excess_eq, Finset.sum_singleton]

end
end TiltedIsing.Impl.Interface
