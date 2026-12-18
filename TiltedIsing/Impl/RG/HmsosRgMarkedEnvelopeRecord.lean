-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedBigBeta
public import TiltedIsing.Impl.Dimers.HmsosFermions
public import TiltedIsing.Impl.Grassmann.Relabel
public import TiltedIsing.Impl.RG.ExactSectorCoefficientRatio
public import TiltedIsing.Impl.RG.ExactSectorFourier
public import TiltedIsing.Impl.RG.ExactSectorSourceBounds
public import TiltedIsing.Impl.RG.HmsosRgInputApplyFermionInput
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgCompletion

import Mathlib.Tactic

/-!
# The HMSOS instance of the condition (W) (`it:rg-marked`, Definition 4.4 [`def:rg-witness`])

Above a threshold `β₁` the envelopes are the thin and fat allocations `rgMarkedThinPart`,
`rgMarkedFatPart` of the absolute insertion sum (the proof of Lemma 4.12 [`lem:marked-union-envelopes`]); below it, the envelopes of the
crude record `hmsosRgMarkedWitnessBounds_sixClass`.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

/-- Every region is `(ε, R)`-fat when `ε ≥ 1`. -/
theorem rgIsFatTorusPattern_of_one_le {T : RGTorusShape} (P : RGTorusPattern T)
    (ε R : {x : ℝ // 0 < x}) (h : 1 ≤ ε.1) : rgIsFatTorusPattern T P ε R := by
  unfold rgIsFatTorusPattern rgIsFatTorus
  refine ⟨∅, rgTorusCoveredRegion T P, by simp, ⟨∅, by simp [rgTorusBallUnion]⟩, ?_⟩
  exact le_mul_of_one_le_left bot_le (by simpa using ENNReal.ofReal_le_ofReal h)

/-- The eventual hypotheses of the big-`β` regime. -/
theorem hmsosRgMarkedBig_eventually (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, hmsosRgMarkedThreshold K hK ≤ β ∧ (4 : ℝ) ^ 10 ≤ β ∧
      hmsosRgSixClassRecordEpsilon K hK β ≤
        (hmsosRgAdmissible K hK).c₀ * Real.rpow β (3 / 10) := by
  have hc := (hmsosRgAdmissible K hK).c₀_pos
  have h1 := (hmsosRgSixClassRecordEpsilon_tendsto K hK).eventually
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).eventually_ge_atTop
    (1 / (hmsosRgAdmissible K hK).c₀)
  filter_upwards [eventually_ge_atTop (hmsosRgMarkedThreshold K hK),
    eventually_ge_atTop ((4 : ℝ) ^ 10), h1, h2] with β hβ hβ4 he hr
  refine ⟨hβ, hβ4, ?_⟩
  have : 1 ≤ (hmsosRgAdmissible K hK).c₀ * β ^ (3 / 10 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hr hc.le
    rwa [mul_one_div_cancel hc.ne'] at this
  exact (he.le.trans this)

/-- The threshold of the big-`β` regime. -/
def hmsosRgMarkedBeta₁ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) : ℝ :=
  Classical.choose (eventually_atTop.mp (hmsosRgMarkedBig_eventually K hK))

theorem hmsosRgMarkedBeta₁_spec (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (h : hmsosRgMarkedBeta₁ K hK ≤ β) :
    hmsosRgMarkedThreshold K hK ≤ β ∧ (4 : ℝ) ^ 10 ≤ β ∧
      hmsosRgSixClassRecordEpsilon K hK β ≤
        (hmsosRgAdmissible K hK).c₀ * Real.rpow β (3 / 10) :=
  Classical.choose_spec (eventually_atTop.mp (hmsosRgMarkedBig_eventually K hK)) β h

/-- The master lemma of the big-`β` regime. -/
theorem hmsosRg_bigParts
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (hthin : hmsosRgSixClassRecordEpsilon K hK β ≤
      (hmsosRgAdmissible K hK).c₀ * Real.rpow β (3 / 10))
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) :
    rgMarkedOverlapSum (hmsosRgAdmissible K hK) β () T hT
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s U =
      rgMarkedThinPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U +
      rgMarkedFatPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U ∧
    0 ≤ rgMarkedThinPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U ∧
    0 ≤ rgMarkedFatPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U ∧
    rgMarkedThinPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U ≤
      Real.exp (-(hmsosRgAdmissible K hK).c₀ * Real.rpow β (3 / 10) * (U.card : ℝ)) ∧
    rgMarkedFatPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U ≤
      Real.exp (hmsosRgSixClassRecordEpsilon K hK β * (U.card : ℝ)) ∧
    ((x ∉ rgTorusEdgeFamilySupport U ∨
        (U.card : ℝ) < max (s : ℝ) (historyBudget β)) →
      rgMarkedThinPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U = 0 ∧
      rgMarkedFatPart ((hmsosRgAdmissible K hK).torusThinEnvelope β () T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β () T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U = 0) := by
  classical
  let D := hmsosRgAdmissible K hK
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  have hβpos : 0 < β := D.beta_positive β hβ
  have hct : ∀ P, 0 ≤ D.torusThinEnvelope β () T hT P := fun P =>
    (D.torus_envelopes_nonneg β hβ () hξ T hT P).1
  have hcf : ∀ P, 0 ≤ D.torusFatEnvelope β () T hT P := fun P =>
    (D.torus_envelopes_nonneg β hβ () hξ T hT P).2
  have hnn := rgMarkedParts_nonneg (D.torusThinEnvelope β () T hT) (D.torusFatEnvelope β () T hT)
    hct hcf (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U
  by_cases hne : (rgOuterWitnesses (hmsosRgSixClassWitnessFamily K hK β T hT) x s U).Nonempty
  · obtain ⟨W, hW⟩ := hne
    have hW' := Finset.mem_filter.mp hW
    have hb := hmsosRg_enhancedBudget_of_witness K hK β hβ hcut
      (hmsosRgMarkedThreshold_spec K hK β hcut) T hT x s U W hW'.1 hW'.2.1 hW'.2.2.1 hW'.2.2.2
    have hA : 0 ≤ D.c₀ * Real.rpow β (2 / 5) :=
      mul_nonneg D.c₀_pos.le (Real.rpow_nonneg hβpos.le _)
    have hp := rgMarkedParts_of_enhancedBound (D.torusThinEnvelope β () T hT)
      (D.torusFatEnvelope β () T hT) hct hcf (hmsosRgSixClassWitnessFamily K hK β T hT) x s
      (hmsosRgMarkedDelta β) U _ (hmsosRgSixClassRecordEpsilon K hK β) hA hb
    have hexp := hmsosRgMarked_thinExponent (c := D.c₀) hβpos
    refine ⟨?_, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2, ?_⟩
    · rw [rgMarkedOverlapSum_eq_nested]
      simpa [rgMarkedOverlapSum_eq_nested] using hp.1
    · refine hp.2.2.2.1.trans (Real.exp_le_exp.mpr ?_)
      have hUc : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
      have : hmsosRgSixClassRecordEpsilon K hK β -
          D.c₀ * Real.rpow β (2 / 5) * hmsosRgMarkedDelta β / 2 ≤
          -D.c₀ * Real.rpow β (3 / 10) := by
        rw [hexp]; linarith
      exact mul_le_mul_of_nonneg_right this hUc
    · intro hg
      exfalso
      obtain ⟨hx, hmx⟩ := hmsosRg_outer_gate K hK β T hT x s U W hW
      rcases hg with hg | hg
      · exact hg hx
      · exact absurd hmx (not_le.mpr hg)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    have hz := rgMarkedParts_eq_zero_of_outer_empty (D.torusThinEnvelope β () T hT)
      (D.torusFatEnvelope β () T hT) (hmsosRgSixClassWitnessFamily K hK β T hT) x s
      (hmsosRgMarkedDelta β) U hempty
    refine ⟨?_, hnn.1, hnn.2, ?_, ?_, fun _ => hz⟩
    · rw [rgMarkedOverlapSum_eq_nested, hempty, hz.1, hz.2]
      simp
    · rw [hz.1]; exact Real.exp_nonneg _
    · rw [hz.2]; exact Real.exp_nonneg _

end
end TiltedIsing.Impl.RG
end
