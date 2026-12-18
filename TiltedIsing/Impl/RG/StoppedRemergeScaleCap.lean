-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsInput12
public import TiltedIsing.Impl.RG.SelectedFiniteWindowFlatBetaCeiling
public import TiltedIsing.Impl.RG.RouteBCurvatureScaleCap
public import TiltedIsing.Impl.RG.RouteBReferenceCompactScaleCap
public import TiltedIsing.Impl.Reference.SelectedComplexDisc
public import TiltedIsing.Impl.Reference.W4PairMassFromSeedData
public import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12

/-! # Common scale cap for the stopped run and its consumers -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.Packet7R1

local notation "analyticCap" => packet10_stoppedP188_packet7ScaleCap_of_proposition10
local notation "r1Disc" => packet7C3NativeOneSourceComplexDisc_of_proposition10
local notation "w4Pair" => packet7W4_centeredPairMassLimit_of_proposition10_and_seedData
local notation "r0Rate" => packet7C3SelectedR0WithIncrementRate_of_proposition10
local notation "flatBeta" => packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling

/-- Retain the reference scale caps, the inner R0 and flat-beta ceilings,
and the compact and curvature Route B ceilings before selecting the stopped member. -/
noncomputable def packet10StoppedP188RemergeScaleCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input) : P188.Pos :=
  let analytic := (analyticCap support hPrinted).choose
  let r1 := r1Disc support.val support.property hPrinted
  let w4 := w4Pair support.val support.property hPrinted
  let r0 := (r0Rate support.val support.property hPrinted).choose_spec.2
  let flat := flatBeta support hPrinted
  let routeB := packet8RouteBReferenceCompactScaleCap support hPrinted
  let curvature := packet8RouteBCurvatureScaleCap support
  let previous := min (min (min analytic.val (min r1.choose w4.choose)) r0.choose) flat.choose
  have hPrevious : 0 < previous :=
    lt_min (lt_min (lt_min analytic.property (lt_min r1.choose_spec.1 w4.choose_spec.1))
      r0.choose_spec.1) flat.choose_spec.1
  ⟨min previous (min routeB.val curvature.val),
    lt_min hPrevious (lt_min routeB.property curvature.property)⟩

/-- The common cap supplies the analytic, R1 and W4 bounds on the same member scale. -/
theorem packet10StoppedP188RemergeScaleCap_spec {support : P188.Pos}
    {hPrinted : GMT17Proposition10Input} {s : ℝ}
    (hs : s ≤ (packet10StoppedP188RemergeScaleCap support hPrinted).val) :
    s ≤ (analyticCap support hPrinted).choose.val ∧
      s ≤ (r1Disc support.val support.property hPrinted).choose ∧
      s ≤ (w4Pair support.val support.property hPrinted).choose := by
  have hReference := ((hs.trans (min_le_left _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  exact ⟨hReference.trans (min_le_left _ _),
    hReference.trans ((min_le_right _ _).trans (min_le_left _ _)),
    hReference.trans ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- A stopped member below the remerge cap is below the inner GMT17 Proposition 10
cap used for the selected quartic increment rate. -/
theorem packet10StoppedP188RemergeScaleCap_le_innerR0
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input) :
    (packet10StoppedP188RemergeScaleCap support hPrinted).val ≤
      (r0Rate support.val support.property hPrinted).choose_spec.2.choose :=
  ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)

/-- The common scale cap lies below the finite-window flat-beta ceiling. -/
theorem packet10StoppedP188RemergeScaleCap_le_flatBetaCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input) :
    (packet10StoppedP188RemergeScaleCap support hPrinted).val ≤
      (flatBeta support hPrinted).choose :=
  (min_le_left _ _).trans (min_le_right _ _)

/-- The common scale cap lies below the compact Route B ceiling. -/
theorem packet10StoppedP188RemergeScaleCap_le_routeBCompactCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input) :
    (packet10StoppedP188RemergeScaleCap support hPrinted).val ≤
      (packet8RouteBReferenceCompactScaleCap support hPrinted).val :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- The common scale cap lies below the Route B curvature ceiling. -/
theorem packet10StoppedP188RemergeScaleCap_le_routeBCurvatureCap
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input) :
    (packet10StoppedP188RemergeScaleCap support hPrinted).val ≤
      (packet8RouteBCurvatureScaleCap support).val :=
  (min_le_right _ _).trans (min_le_right _ _)

end TiltedIsing.Impl.RG.Weak51
