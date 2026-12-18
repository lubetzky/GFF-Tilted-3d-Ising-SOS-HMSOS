-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakAdmission
public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Impl.Transfer.InterfaceActualRgFamilyLiftFirst
import TiltedIsing.Impl.RG.CoefficientRgWeakEventMass
import TiltedIsing.Impl.Transfer.InterfaceActualSectorTransferLiftFirst
import all TiltedIsing.Impl.Transfer.InterfaceActualWitnessTailFromRgLiftFirst
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods

/-! # The lift-first interface application of Theorem 5.1 -/

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

open Interface MeasureTheory Set
open scoped Classical ENNReal InterfaceDiscreteMeasurable

/-- Admission of the lift-first interface family (§6.5.1 [`sec:interface-rooting`]). -/
theorem interfaceLiftFirstFamily_admission {C₀} (U : InterfacePerturbation C₀) (K) (hK : CompactPositiveSlopes K) :
    let G := interfaceActualTemperatureRgFamilyLiftFirst U K hK
    K ⊆ G.parameterRange ∧ (∀ᶠ β in atTop, β ∈ (G.slice β).betaRange) ∧
      CoefficientRgContainsDiagonalTori G K ∧ Nonempty (CoefficientRgMarkedEnvelopeFamily G) := by
  let A := interfaceActualMarkedRgDataLiftFirst U K hK
  let m := interfaceActualMarkedEnvelopeBoundsLiftFirst U K hK
  have hb := interfaceActualRgFamiliesLiftFirst_base U K hK
  refine ⟨hb.slopes,eventually_atTop.mpr hb.temperatures,?_,⟨⟨fun _ => m,m.epsilonMarked_tendsto_zero,m.markedRadius_tendsto_top⟩⟩⟩
  refine ⟨expandedSlopes K hK,subset_interior_iff_mem_nhdsSet.mp (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2,
    Eventually.of_forall fun _ => ⟨1000,?_⟩⟩
  intro n a b hn hs
  change (n,a,b) ∈ A.admissible.diagonalTori
  rw [A.diagonalTori_eq]
  exact ⟨hn,hs⟩

def interfaceMarkedFamily {c} (U : InterfacePerturbation c) (K) (hK : CompactPositiveSlopes K) : Family :=
  let m := interfaceActualMarkedEnvelopeBoundsLiftFirst U K hK
  ⟨interfaceActualTemperatureRgFamilyLiftFirst U K hK,K,(interfaceLiftFirstFamily_admission U K hK).1,
    some ⟨fun _ => m,m.epsilonMarked_tendsto_zero,m.markedRadius_tendsto_top⟩⟩

theorem interfaceMarkedFamily_admissible {c} (U : InterfacePerturbation c) (K) (hK : CompactPositiveSlopes K) :
    Admissible (interfaceMarkedFamily U K hK) :=
  ⟨hK,fixedCollection_constant _,(interfaceLiftFirstFamily_admission U K hK).2.1,(interfaceLiftFirstFamily_admission U K hK).2.2.1⟩

theorem interfaceDiagonal_of_markedConclusions {c} (U : InterfacePerturbation c) (h : ∀ K hK, Conclusions (interfaceMarkedFamily U K hK)) :
    PhysicalRg.Diagonal (PhysicalRg.Sector (interfaceImageMeasure U)) := by
  intro x y hx hy
  let K : Set (ℝ × ℝ) := {(x,y)}
  let hK := compactPositiveSlopes_singleton x y hx hy
  obtain ⟨b,hb⟩ := interfaceActualRgFamiliesLiftFirst_sectorTransfer U K hK (interfaceActualRgFamiliesLiftFirst_base U K hK)
  filter_upwards [(h K hK).1 x y (Set.mem_singleton _),eventually_ge_atTop b] with β ⟨ha,ν,hl,hm,hh⟩ ht
  exact ⟨ν,hb β ht ha x y (Set.mem_singleton _) ν hm hl,hm,hh⟩

theorem interfaceWitnessTail_of_markedConclusions {k} (U : InterfacePerturbation k) (inK : ∀ K hK, Conclusions (interfaceMarkedFamily U K hK)) :
    PhysicalRg.Tail (interfaceImageMeasure U) := by
  intro K hK
  let D := interfaceActualMarkedRgDataLiftFirst U K hK
  let F := interfaceActualRgFamiliesLiftFirst U K hK
  have base := interfaceActualRgFamiliesLiftFirst_base U K hK
  obtain ⟨C,c,hC,hc,ht⟩ := (inK K hK).2 _ rfl
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [ht,(interfaceMarkedFamily_admissible U K hK).2.2.1,interfaceActualRgFamiliesLiftFirst_signedCompletion U K hK] with β h ha hcomp
  obtain ⟨N,hN⟩ := h ha
  obtain ⟨M,hM⟩ := base.diagonal β ha
  refine ⟨max N M,?_⟩
  intro n a b hn hs h3 x s h1
  let ξ : ℝ × ℝ := ((a : ℝ)/n,(b : ℝ)/n)
  have hd := hM n a b ((le_max_right _ _).trans hn) hs
  let T := coefficientRgSelectedDiagonalTorus F n a b hd
  let hT := coefficientRgSelectedDiagonalTorus_mem F n a b hd
  let hL := coefficientRgSelectedDiagonalTorus_lattice F n a b hd
  obtain ⟨hk,hbound⟩ := hN n a b ((le_max_left _ _).trans hn) hs hd
  let : Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _
  have heq : D.witnesses.marked β ξ T hT = D.envelopes.marked β ξ T hT :=
    (D.witnesses_eq ..).trans (D.envelopes_eq ..).symm
  have hp := hmsosRgShapePeriods_eq_of_scale_lattice (expandedSlopes K hK) T (D.tori_eq ▸ hT) n a b
    (Classical.choose_spec (F.contains_diagonal _ hd)).2.1 hL
  have hpres (p : ℕ+ × ℕ+ × ℕ+) (hp : p = (n,a,b)) (hL' : rgPeriodLattice T.basis = diagonalLattice p.1 p.2.1 p.2.2) :
      interfaceRgMarkedFamily U β T hL' = interfaceRgMarkedFamily U β T hL := by subst p; rfl
  let z := (rgQuotientVertexEquiv hL).symm x
  have he := imageWitnessProbability_le_sectorEvent U h3 F ha (base.slopes hs) T hT hL hk
    (hcomp ha ξ n a b h3 hd) D.witnesses ((D.witnesses_eq ..).trans (hpres _ hp _)) z s
  change interfaceInteractingWitnessProbability U (interfaceSixClassFamily U) β h3 ((rgQuotientVertexEquiv hL) ((rgQuotientVertexEquiv hL).symm x)) s ≤ _ at he
  rw [Equiv.apply_symm_apply] at he
  have he' : (fun M => coefficientRgMarkedTailEvent D.witnesses ha (base.slopes hs) T hT z s M) =
      (fun M => coefficientRgEnvelopeMarkedTailEvent D.envelopes ha (base.slopes hs) T hT z s M) := by
    unfold coefficientRgMarkedTailEvent coefficientRgEnvelopeMarkedTailEvent
    rw [heq]
  have hh := le_of_eventMass_le_of_event_eq he he' (hbound z s h1)
  exact hh.trans_eq (congrArg (fun B : ℝ => C * Real.exp (-c * max (s : ℝ) B)) (base.budget β ha))

/-- The interface image clauses obtained from the general coefficient-RG proposition. -/
theorem interfaceApplication_of_coefficientRgTheorem (g : CoefficientRgTheorem) {c} (U : InterfacePerturbation c) :
    PhysicalRg.AtImage (interfaceImageMeasure U) :=
  let h := fun K hK => g _ (interfaceMarkedFamily_admissible U K hK)
  ⟨interfaceDiagonal_of_markedConclusions U h,interfaceWitnessTail_of_markedConclusions U h⟩

end
end TiltedIsing.Impl.RG.Weak51
end
