-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakAdmission
public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.Impl.Transfer.HmsosGuardedRgPorts
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
public import TiltedIsing.Impl.Transfer.HmsosReduction
public import TiltedIsing.Impl.Transfer.HmsosSelectedHeight
import TiltedIsing.Impl.Transfer.CofinalCoefficientRgApplications
import TiltedIsing.Impl.Transfer.HmsosLeafPorts
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgReconstructionWitness
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgHeightLaw
import TiltedIsing.Impl.Transfer.HmsosSelectedHeightReduction
import TiltedIsing.Impl.Transfer.HmsosMilestoneALeaves
import TiltedIsing.Impl.Transfer.HmsosMilestoneBLeaves
import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferMomentInput
import TiltedIsing.Impl.Hmsos.ConditionalLocalityPlanarKernelIdentification

/-! # The physical HMSOS application of Theorem 5.1 -/

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

open Hmsos Sos Interface TiltedIsing.Impl.Height MeasureTheory Set
open scoped Classical ENNReal

local instance hmsosFintypePerfectEdgeMatching (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) :=
  Fintype.ofFinite _

/-- The constant HMSOS slices with the physical marked envelopes (§6.2.3 [`sec:hmsos-rooting`]). -/
def hmsosMarkedFamily (K) (hK : CompactPositiveSlopes K) : Family :=
  let m := hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK) (expandedSlopes_positive K hK)
  ⟨FH K hK,K,rangeH K hK,some ⟨fun _ => m,m.epsilonMarked_tendsto_zero,m.markedRadius_tendsto_top⟩⟩

theorem hmsosMarkedFamily_admissible (K) (hK : CompactPositiveSlopes K) : Admissible (hmsosMarkedFamily K hK) :=
  ⟨hK,fixedCollection_constant _,(hmsosCoefficientRgFamily_diagonalGuard K hK).2,
     (hmsosCoefficientRgFamily_diagonalGuard K hK).1⟩

theorem hmsosDiagonal_of_markedConclusions (h : ∀ K hK, Conclusions (hmsosMarkedFamily K hK)) :
    PhysicalRg.Diagonal HmsosDiagonalReferenceLimit := by
  intro x y hx hy
  let K : Set (ℝ × ℝ) := {(x,y)}
  let hK := compactPositiveSlopes_singleton x y hx hy
  have hi := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 (Set.mem_singleton (x,y))
  filter_upwards [(h K hK).1 x y (Set.mem_singleton _)] with β ⟨hb,ν,hl,hm,hh⟩
  exact ⟨ν,hmsosDiagonalReferenceLimit_of_prescribedSector (expandedSlopes_positive K hK) hb hi ν hl,hm,hh⟩

theorem hmsosWitnessTail_of_markedConclusions (h : ∀ K hK, Conclusions (hmsosMarkedFamily K hK)) : HmsosPhysicalReferenceWitnessTail := by
  intro K hK
  let J := expandedSlopes K hK
  let hJ := expandedSlopes_positive K hK
  let F := hmsosCoefficientRgFamily J hJ
  let D := hmsosRgVerifiedCore J hJ
  let marked := hmsosCoefficientRgMarkedEnvelopeFamily J hJ
  obtain ⟨C,c,hC,hc,htail⟩ := (h K hK).2 _ rfl
  obtain ⟨β₀, hh⟩ := eventually_atTop.mp htail
  have ht := eventually_ge_atTop (max β₀ D.betaThreshold)
  obtain ⟨cW, hcW, hw⟩ := hmsosPhysicalReconstructionWitnessProbability_le_coefficientRg J hJ
  obtain ⟨d, hd, hsys⟩ := hmsosConditionalLocality_systoleLowerBound K hK
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [ht, hw] with β hb ⟨hR, hW⟩
  have hβ : β ∈ F.betaRange := (le_max_right _ _).trans hb
  obtain ⟨N, hBound⟩ := hh β ((le_max_left _ _).trans hb) hβ
  refine ⟨hR, max (max N 1000) ⌈historyRadius β / (cW * d)⌉₊, ?_⟩
  intro n Θ₁ Θ₂ hn hsl x s hs
  have hn₀ := (le_max_left (max N 1000) _).trans hn
  have hn₁ : N ≤ (n : ℕ) := (le_max_left _ _).trans hn₀
  have hn₂ : 1000 ≤ (n : ℕ) := (le_max_right _ _).trans hn₀
  have hr : historyRadius β / (cW * d) ≤ (n : ℝ) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right (max N 1000) _).trans hn
  have hsyst : historyRadius β ≤ cW * flatTorusSystole n Θ₁ Θ₂ := by
    calc
      historyRadius β ≤ (n : ℝ) * (cW*d) := (div_le_iff₀ (mul_pos hcW hd)).mp hr
      _ = cW * (d * (n : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsys n Θ₁ Θ₂ hsl) hcW.le
  have hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori := ⟨hn₂, rangeH K hK hsl⟩
  let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
  have hT : T ∈ F.tori := coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag
  have hscale : T.scale = n := (Classical.choose_spec (F.contains_diagonal _ hdiag)).2.1
  have hL := coefficientRgSelectedDiagonalTorus_lattice F n Θ₁ Θ₂ hdiag
  obtain ⟨hk, hN⟩ := hBound n Θ₁ Θ₂ hn₁ hsl hdiag
  let p := hmsosRgShapePeriods T hT
  have hp : p = (n, Θ₁, Θ₂) :=
    hmsosRgShapePeriods_eq_of_scale_lattice J T hT n Θ₁ Θ₂ hscale hL
  have hphys : ∀ y : QuotientHexVertex (diagonalLattice p.1 p.2.1 p.2.2),
      hmsosPhysicalReferenceWitnessProbability β hR y s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β)) := by
    intro y
    let e := rgQuotientVertexEquiv (hmsosRgShapePeriods_lattice T hT)
    have hsyst' : historyRadius β ≤ cW * flatTorusSystole p.1 p.2.1 p.2.2 := by
      rw [hp]
      exact hsyst
    have hcompare := hW hβ T hT (e.symm y) s hsyst'
    change hmsosPhysicalReferenceWitnessProbability β hR (e (e.symm y)) s ≤
      interactingWitnessSectorProbability
        ((hmsosRgAdmissible J hJ).torusCoefficient β () T hT)
        (physicalTorusOrientationCounts p.1 p.2.1 p.2.2)
        (hmsosRgSixClassWitnessFamily J hJ β T hT) (e.symm y) s at hcompare
    have hcounts :=
      congrArg (fun t : ℕ+ × ℕ+ × ℕ+ => physicalTorusOrientationCounts t.1 t.2.1 t.2.2) hp
    rw [e.apply_symm_apply, hcounts] at hcompare
    have hξ : (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ F.parameterRange :=
      rangeH K hK hsl
    have hprob := hN (e.symm y) s hs
    change coefficientRgPMFEventMass
      (coefficientRgSectorLaw F hβ hξ T hT
        (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk)
      (fun M => interactingWitnessEvent (marked.marked β _ T hT) (e.symm y) s M.1) ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β)) at hprob
    have hEvent := coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
      F hβ hξ T hT (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk marked (e.symm y) s
    rw [hEvent, coefficientRgDiagonalCounts_eq_physical] at hprob
    change interactingWitnessSectorProbability
      ((hmsosRgAdmissible J hJ).torusCoefficient β () T hT)
      (physicalTorusOrientationCounts n Θ₁ Θ₂)
      (hmsosRgSixClassWitnessFamily J hJ β T hT) (e.symm y) s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β)) at hprob
    exact hcompare.trans hprob
  have hphys' := congrArg (fun q : ℕ+ × ℕ+ × ℕ+ =>
    ∀ y : QuotientHexVertex (diagonalLattice q.1 q.2.1 q.2.2),
      hmsosPhysicalReferenceWitnessProbability β hR y s ≤
        C * Real.exp (-c * max (s : ℝ) (historyBudget β))) hp
  exact (hphys' ▸ hphys) x

/-- The HMSOS diagonal and witness-tail inputs obtained from the general coefficient-RG proposition. -/
theorem hmsosApplication_of_coefficientRgTheorem (g : CoefficientRgTheorem) :
    PhysicalRg.Diagonal HmsosDiagonalReferenceLimit ∧ HmsosPhysicalReferenceWitnessTail :=
  let h := fun K hK => g _ (hmsosMarkedFamily_admissible K hK)
  ⟨hmsosDiagonal_of_markedConclusions h,hmsosWitnessTail_of_markedConclusions h⟩

/-- The physical HMSOS clauses from the preceding and selected-height leaves. -/
theorem hmsosApplication_of_milestoneALeaves_and_jointSelectedHeight (a : HmsosP124MilestoneALeaves) (b : HmsosJointSelectedHeightLeaf) :
    PhysicalRg.Diagonal HmsosDiagonalReferenceLimit ∧ HmsosPhysicalReferenceWitnessTail := by
  let F := hmsosFixedSectorLeaf_of_sectorLeaves a.sector
  refine ⟨?_, hmsosPhysicalReferenceWitnessTail_of_envelopeLeaf a.envelopeWitnessTail⟩
  intro x y hx hy
  obtain ⟨t, ht, hloc⟩ := hmsosDiagonalLocal_of_fixedSector F x y hx hy
  obtain ⟨u, hu, hdiag⟩ := hmsosSelectedDiagonal_of_fixedSector_and_jointSelectedHeight F b x y hx hy
  filter_upwards [eventually_ge_atTop t, eventually_ge_atTop u] with β hb hc
  obtain ⟨ν, hm, hn, _⟩ := hloc β hb
  obtain ⟨ν', hn', a, A, L, ha, hv, hg⟩ := hdiag β hc
  obtain rfl := hmsosDiagonalReferenceLimit_unique (ht.trans_le hb) hx hy hn hn'
  exact ⟨_, hn, hm, hmsosGffPhysicalTransfer_heightMoment_of_logarithmicVariance _
    (hmsosLogarithmicVarianceInput_of_logVariance _ a A L ha hv), _,
    Real.sqrt_pos_of_pos (div_pos ha (abs_pos.mpr (by rw [← LinearEquiv.coe_det]; exact Units.ne_zero _))), L, hg⟩

/-- The general-layer conclusions at the physical HMSOS family, from the preceding and selected-height leaves. -/
theorem hmsosMarkedConclusions_of_milestoneALeaves_and_jointSelectedHeight (A : HmsosP124MilestoneALeaves) (J : HmsosJointSelectedHeightLeaf)
    (K) (hK : CompactPositiveSlopes K) : Conclusions (hmsosMarkedFamily K hK) := by
  constructor
  · intro x y hx
    obtain ⟨_,_,_,_,_,_,_,_,_,_,b,_,h⟩ := hmsosFixedSectorLeaf_of_sectorLeaves A.sector K hK
    obtain ⟨hx',hy'⟩ := hK.2 _ hx
    have ha := (hmsosMarkedFamily_admissible K hK).2.2.1
    filter_upwards [ha,eventually_ge_atTop b,(hmsosApplication_of_milestoneALeaves_and_jointSelectedHeight A J).1 x y hx' hy'] with β hb ht ⟨μ,hμ,_,hrest⟩
    obtain ⟨ν,hm,_,hl,_⟩ := (h β ht hb x y hx).exists
    have hi := (interfaceLiftFirst_positiveSlopeNeighborhood K hK).choose_spec.2 hx
    have hn := hmsosDiagonalReferenceLimit_of_prescribedSector (expandedSlopes_positive K hK) hb hi ν hl
    have eq := hmsosDiagonalReferenceLimit_unique ((hmsosCoefficientRgFamily _ _).beta_positive β hb) hx' hy' hn hμ
    exact ⟨hb,ν,hl,hm,eq ▸ hrest⟩
  · intro m he
    cases he
    obtain ⟨C,c,b,hC,hc,_,h⟩ := A.envelopeWitnessTail K hK ⟨∅,by simp⟩
    refine ⟨C,c,hC,hc,(eventually_ge_atTop b).mono fun β ht hb => ?_⟩
    obtain ⟨N,hN⟩ := h β ht hb
    exact ⟨N,hN.2⟩

end
end TiltedIsing.Impl.RG.Weak51
end
