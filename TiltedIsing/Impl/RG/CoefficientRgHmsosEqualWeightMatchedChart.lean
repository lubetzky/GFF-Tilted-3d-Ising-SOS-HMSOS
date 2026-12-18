-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgMovingOuterCutoff

/-! # A common outer cutoff for the symmetric HMSOS chart -/

public section

namespace TiltedIsing.Impl.RG

open Dimers

/-- The actual fast family pinned by the equal-weight HMSOS moving class. -/
@[expose] noncomputable def HmsosEqualWeightMovingSourceClass.fastFamily
    {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c) : DressedDispersionSourceFastFamily :=
  kasteleynMovingFastFamilyOf honeycombUnitWeights A.witness A.s A.b A.b_pos A.s_fast A.b_fast

/-- The symmetric physical chart admits one moving first-step class at the
prescribed degree reserve and the same outer scale for its infrared cutoffs.
The geometry in the matched-member tie is obtained using the witness of that
class (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem hmsosEqualWeightMovingOuterChart_nonempty {c : ℝ} (hc : 1 ≤ c) :
    ∃ (A : HmsosEqualWeightMovingSourceClass c)
      (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData),
      ∃ r : {u : ℝ // 0 < u}, ∀ y,
        let P := sourceFastSetup A.fastFamily y
        (D y).shell.dStar = A.s ∧
        movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p ∧
        (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
        (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
        (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
        (∀ q, (D y).shell.chi q = P.chi q) ∧
        ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance ((D y).shell.p ω) ((D y).shell.p ω') := by
  obtain ⟨ε, hε, hclasses⟩ :=
    coefficientRgKasteleynMovingClass_uniform_with_outerCutoff hmsosEqualWeightChart (zero_le_one.trans hc)
  let s : {x : ℝ // 0 < x} := ⟨min ε 1, lt_min hε zero_lt_one⟩
  obtain ⟨C, K, _, _, _, _, htie⟩ :=
    hclasses s (min_le_left _ _) s.val s.property (min_le_left _ _)
  let i : hmsosEqualWeightChart.weights := ⟨honeycombUnitWeights, Set.mem_singleton _⟩
  obtain ⟨W, hs, hb, hsZero, hbZero, hsOuter, hscale, hw, hfast, hprofile, hmargin, hboundary, _⟩ :=
    htie i
  let A : HmsosEqualWeightMovingSourceClass c :=
    ⟨s, min_le_right _ _, s.val, s.property, W, hs, hb, C, K i,
      hw, hscale, hfast, hprofile, hmargin, hboundary⟩
  let F : DressedDispersionSourceExactZeroFamily :=
    { source := kasteleynDressedDispersionSourceWith honeycombUnitWeights W
      s₀ := s
      bStar := s.val
      bStar_pos := s.property
      s₀_small := hsZero
      bStar_small := hbZero }
  obtain ⟨D, hD⟩ := coefficientRgMovingOuterCutoffs_of_scale F hsOuter
  obtain ⟨r, hr⟩ := movingFirstStepFermiPoints_separated A.fastFamily
  refine ⟨A, D, r, fun y => ?_⟩
  obtain ⟨hs, hp, hsym, hlin, hA, hχ⟩ := hD y
  have hp' : movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p := hp
  refine ⟨hs, hp', hsym, hlin, hA, hχ, ?_⟩
  intro ω ω' hne
  rw [← hp']
  exact hr y ω ω' hne

/-! ## Statement

The parameter chart, moving Fermi points, dressed symbol and adapted
profile are those of §5.4.3 [`sec:physical-matching`]. The outer scale is chosen once in
the common class of Lemma 5.27 [`lem:moving-first-integration`]. The resulting infrared data use this
same scale at every chart point, as needed by the physical matching tie.
The degree reserve is fixed before choosing the class or chart.
-/

end TiltedIsing.Impl.RG
