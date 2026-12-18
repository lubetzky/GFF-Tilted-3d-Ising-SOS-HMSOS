-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedDiagonalMass
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3SelectedHistory
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3TrialContinuity
public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3Tuning
public import TiltedIsing.Impl.RG.WitnessMovingC3Top
public import TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagTail
import all TiltedIsing.Impl.RG.SelectedDiagonalMass
import all TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagTail
import Mathlib.Tactic

/-! # Route D with the selected diagonal mass -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology Dimers Grassmann Lozenge Transfer Packet3
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

local instance packet6SelectedDiagonalMassMatchingFintype (T : RGTorusShape) : Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

set_option backward.isDefEq.respectTransparency false in
/-- Condition the C.3 canonical witness estimate at the selected diagonal weight. -/
private theorem packet6_witnessTail_of_correctedCardsC3OnSlopesDiag_routeD_selectedDiagonalMass
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (hCards : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      Packet6MovingCardsAtWitnessOnSlopesDiagC3 F m K)
    (hMassDiagonal : SelectedDiagonalMass F)
    (hparity : HoneycombTorusParitySignInput) : WitnessTail F m := by
  unfold SelectedDiagonalMass at hMassDiagonal
  obtain ⟨K, hK, cStar, hcStar, hevMass⟩ := hMassDiagonal
  obtain ⟨Ctail, ctail, hCtail, hctail, hevCan⟩ :=
    packet6_canonicalWitnessCount_of_movingCardsAtWitnessOnSlopesDiagC3
      F m K hparity (hCards K hK)
  refine ⟨Ctail / cStar, ctail, div_pos hCtail hcStar, hctail, ?_⟩
  filter_upwards [hevCan, hevMass] with β hCanβ hMassβ
  intro hb
  obtain ⟨Ncan, hCanAt⟩ := hCanβ hb
  obtain ⟨N₀, hMassAt⟩ := hMassβ hb
  refine ⟨max Ncan N₀, ?_⟩
  intro n a b hn hx hd
  let D := F.D.slice β
  let T := coefficientRgSelectedDiagonalTorus D n a b hd
  let hT := coefficientRgSelectedDiagonalTorus_mem D n a b hd
  let hL := coefficientRgSelectedDiagonalTorus_lattice D n a b hd
  let ξ : ℝ × ℝ := ((a : ℝ) / n, (b : ℝ) / n)
  let hξ := coefficientRgSlopeMemSlice F.range hx β
  let counts := coefficientRgDiagonalCounts n a b
  have hk := coefficientRgDiagonalSector_nonempty n a b hL
  have hNcan : Ncan ≤ n := (Nat.le_max_left Ncan N₀).trans hn
  have hN₀ : N₀ ≤ n := (Nat.le_max_right Ncan N₀).trans hn
  obtain ⟨wn, hwn, hne, hMass⟩ := hMassAt n a b hN₀ hx hd
  let w := wn.toLiquidHoneycombWeights
  refine ⟨hk, ?_⟩
  intro z s hs
  have hcanonical := hCanAt ξ hx n a b hNcan T hT
    (coefficientRgSelectedDiagonalTorus_scale D n a b hd) hL wn hwn z s hs
  have hCounts : counts = physicalTorusOrientationCounts n a b := by
    funext i
    fin_cases i <;> rfl
  have hMassPhysicalSubtype : cStar ≤
      @coefficientRgPMFEventMass _ (Subtype.fintype IsRGTorusPerfectEdgeMatching)
        (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) _ := by
    simpa only [← hCounts] using hMass
  have hMassPhysical : cStar ≤ coefficientRgPMFEventMass
      (coefficientRgCanonicalLaw D hb hξ T hT w hne)
        (fun M => rgTorusPerfectMatchingOrientationCounts M = physicalTorusOrientationCounts n a b) := by
    exact le_of_eventMass_le_of_event_eq hMassPhysicalSubtype rfl le_rfl
  have hMassEq := hmsosWitnessCanonicalEventMass_eq_sectorMass D hb hξ T hT w hne
    (physicalTorusOrientationCounts n a b)
  have hsectorMass : cStar ≤ interactingWitnessCanonicalSectorMass
      (D.torusCoefficient β ξ T hT) w (physicalTorusOrientationCounts n a b) := by
    exact le_of_eventMass_le_of_event_eq hMassPhysical rfl (by rw [hMassEq])
  have hFpos : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 :=
    fun M => D.torusWeight_positive β hb ξ hξ T hT M
  let marked := m.slice β
  have hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator
          (interactingWitnessEvent (marked.marked β ξ T hT) z s M.1) ≤
        interactingWitnessCount (marked.marked β ξ T hT) z s M.1 := by
    intro M
    exact interactingWitness_event_le_count_of_envelopeBounds D marked
      w β hb ξ hξ T hT (D.fatSize β)
      (marked.marked_size β hb ξ hξ T hT) z s hs M.1
  have hsector := interactingWitnessSectorProbability_le_of_sectorMass
    (D.torusCoefficient β ξ T hT) hFpos w (physicalTorusOrientationCounts n a b)
    (marked.marked β ξ T hT) z s hle cStar hcStar hsectorMass
  have hsectorCanonical : interactingWitnessSectorProbability
      (D.torusCoefficient β ξ T hT) counts (marked.marked β ξ T hT) z s ≤
        interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
          (marked.marked β ξ T hT) z s / cStar := by
    simpa only [hCounts] using hsector
  have hpmf := coefficientRgSectorEventMass_eq_witnessProbability_of_envelopeBounds
    D hb hξ T hT counts hk marked z s
  calc
    coefficientRgPMFEventMass (coefficientRgSectorLaw D hb hξ T hT
      counts hk)
        (fun M => coefficientRgEnvelopeMarkedTailEvent marked hb hξ T hT z s M) =
      interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
        counts (marked.marked β ξ T hT) z s := by
          exact hpmf
    _ ≤ interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
        (marked.marked β ξ T hT) z s / cStar := hsectorCanonical
    _ ≤ (Ctail * Real.exp (-ctail * max (s : ℝ) (D.fatSize β))) / cStar :=
          div_le_div_of_nonneg_right hcanonical hcStar.le
    _ = Ctail / cStar * Real.exp (-ctail * max (s : ℝ) (D.fatSize β)) := by ring

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the diagonal witness tail and joint-law conclusions. -/
private theorem packet10_conclusions_of_jointLawCards_and_witnessCardsC3OnSlopesDiag_routeD_selectedDiagonalMass
    (F : Family) (hF : Admissible F)
    (hJoint : Packet10JointLawCards F hF)
    (hCards : ∀ m : CoefficientRgMarkedEnvelopeFamily F.D, F.marks = some m →
      ∀ K : Set NormalizedLiquidWeight, IsCompact K → Packet6MovingCardsAtWitnessOnSlopesDiagC3 F m K)
    (hMassDiagonal : SelectedDiagonalMass F)
    (hparity : HoneycombTorusParitySignInput) : Conclusions F := by
  refine ⟨?_, fun m hm =>
    packet6_witnessTail_of_correctedCardsC3OnSlopesDiag_routeD_selectedDiagonalMass F m (hCards m hm) hMassDiagonal hparity⟩
  intro x y hx
  obtain ⟨β₀, _, hCold⟩ := hJoint
  filter_upwards [hF.2.2.1, eventually_ge_atTop β₀] with β hb hβ
  obtain ⟨ν, hSector, hMixing, AD, hP8, hP9⟩ := hCold β hβ hb x y hx
  have hSecond : HmsosDiagonalHeightSecondMoment ν := by
    obtain ⟨_, _, _, _, _, hSecond⟩ := hP8
    exact hSecond
  obtain ⟨aStar, Ld, hParams, hGFF⟩ :=
    packet10_hasGFFScalingLimit_of_heightCovariance_and_edgeCumulants ν AD hP8 hP9
  have hDet : LinearMap.det AD.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hSigma : 0 < Real.sqrt (aStar / |LinearMap.det AD.toLinearMap|) :=
    Real.sqrt_pos.2 (div_pos hParams.1 (abs_pos.2 hDet))
  exact ⟨hb, ν, hSector, hMixing, hSecond, _, hSigma, Ld, hGFF⟩

set_option backward.isDefEq.respectTransparency false in
/-- Theorem 5.1 on Route D with the prescribed diagonal mass and inputs. -/
theorem packet10_conclusions_of_approvedInputs_and_jointLaw_and_selectedDiagonalMass_routeD
    (hBrouwer : BrouwerFixedPointInput)
    (F : Family) (hF : Admissible F) (hJoint : Packet10JointLawCards F hF)
    (hMassDiagonal : SelectedDiagonalMass F)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (hPrinted : GMT17Proposition10Input) : Conclusions F :=
  packet10_conclusions_of_jointLawCards_and_witnessCardsC3OnSlopesDiag_routeD_selectedDiagonalMass
    F hF hJoint
    (fun m _ K hK => packet6_movingCardsAtWitnessDiag_of_approvedInputsC3 hBrouwer F hF m K hK
      hexistence hparity hPrinted)
    hMassDiagonal hparity

end

end TiltedIsing.Impl.RG.Weak51
