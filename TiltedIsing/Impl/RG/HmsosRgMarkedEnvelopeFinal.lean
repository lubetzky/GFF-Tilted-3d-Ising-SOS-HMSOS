-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedEnvelopeInstance

import Mathlib.Tactic

/-!
# The HMSOS instance of the condition (W)

Definition 4.4 [`def:rg-witness`] (`it:rg-marked`). See the statement at the end of the file.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

theorem hmsosRgMarkedThinEnv_of_le (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {β : ℝ}
    (h : hmsosRgMarkedBeta₁ K hK ≤ β) :
    hmsosRgMarkedThinEnv K hK β = fun ξ T hT x s U =>
      rgMarkedThinPart ((hmsosRgAdmissible K hK).torusThinEnvelope β ξ T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β ξ T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U := by
  funext ξ T hT x s U
  simp [hmsosRgMarkedThinEnv, h]

theorem hmsosRgMarkedFatEnv_of_le (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {β : ℝ}
    (h : hmsosRgMarkedBeta₁ K hK ≤ β) :
    hmsosRgMarkedFatEnv K hK β = fun ξ T hT x s U =>
      rgMarkedFatPart ((hmsosRgAdmissible K hK).torusThinEnvelope β ξ T hT)
        ((hmsosRgAdmissible K hK).torusFatEnvelope β ξ T hT)
        (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U := by
  funext ξ T hT x s U
  simp [hmsosRgMarkedFatEnv, h]

theorem hmsosRgMarkedThinEnv_of_lt (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {β : ℝ}
    (h : ¬ hmsosRgMarkedBeta₁ K hK ≤ β) :
    hmsosRgMarkedThinEnv K hK β =
      (hmsosRgMarkedWitnessBounds_sixClass K hK).overlapThinEnvelope β := by
  funext ξ T hT x s U
  simp [hmsosRgMarkedThinEnv, h]

theorem hmsosRgMarkedFatEnv_of_lt (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {β : ℝ}
    (h : ¬ hmsosRgMarkedBeta₁ K hK ≤ β) :
    hmsosRgMarkedFatEnv K hK β =
      (hmsosRgMarkedWitnessBounds_sixClass K hK).overlapFatEnvelope β := by
  funext ξ T hT x s U
  simp [hmsosRgMarkedFatEnv, h]

/-- The condition (W) for the HMSOS family, Definition 4.4 [`def:rg-witness`]. -/
def hmsosRgMarkedEnvelopeBounds (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedEnvelopeBounds (hmsosRgAdmissible K hK) where
  marked := fun β _ T hT => hmsosRgSixClassWitnessFamily K hK β T hT
  marked_translation_covariant := by
    intro β ξ T hT P Q h
    have := (hmsosRgMarkedWitnessBounds_sixClass K hK).marked_translation_covariant β ξ T hT P Q h
    simpa [hmsosRgMarkedWitnessBounds_sixClass_marked] using this
  marked_size := by
    intro β hβ ξ hξ T hT P hP
    exact (hmsosRgMarkedWitnessBounds_sixClass K hK).overlap_fat_size β hβ ξ hξ T hT P
      (by simpa [hmsosRgMarkedWitnessBounds_sixClass_marked] using hP)
  epsilonMarked := hmsosRgMarkedEps K hK
  epsilonMarked_pos := hmsosRgMarkedEps_pos K hK
  epsilonMarked_tendsto_zero := hmsosRgMarkedEps_tendsto K hK
  markedRadius := fun β => historyRadius β / 2
  markedRadius_pos := hmsosRgSixClassRecordRadius_pos K hK
  markedRadius_tendsto_top := hmsosRgSixClassRecordRadius_tendsto K hK
  thinEnvelope := hmsosRgMarkedThinEnv K hK
  fatEnvelope := hmsosRgMarkedFatEnv K hK
  envelope_nonneg := by
    intro β hβ ξ hξ T hT x s hs U hU
    cases ξ
    by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
    · have hb := hmsosRg_bigParts K hK β hβ (hmsosRgMarkedBeta₁_spec K hK β h).1
        (hmsosRgMarkedBeta₁_spec K hK β h).2.2 T hT x s U
      rw [hmsosRgMarkedThinEnv_of_le K hK h, hmsosRgMarkedFatEnv_of_le K hK h]
      exact ⟨hb.2.1, hb.2.2.1⟩
    · rw [hmsosRgMarkedThinEnv_of_lt K hK h, hmsosRgMarkedFatEnv_of_lt K hK h]
      exact (hmsosRgMarkedWitnessBounds_sixClass K hK).overlap_envelope_nonneg β hβ () hξ T hT x s U hU
  envelope_bound := by
    intro β hβ ξ hξ T hT x s hs U hU
    cases ξ
    by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
    · have hb := hmsosRg_bigParts K hK β hβ (hmsosRgMarkedBeta₁_spec K hK β h).1
        (hmsosRgMarkedBeta₁_spec K hK β h).2.2 T hT x s U
      have hm : (fun β ξ (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori) =>
        hmsosRgSixClassWitnessFamily K hK β T hT) β () T hT =
        hmsosRgSixClassWitnessFamily K hK β T hT := rfl
      rw [hmsosRgMarkedThinEnv_of_le K hK h, hmsosRgMarkedFatEnv_of_le K hK h]
      exact hb.1.le
    · rw [hmsosRgMarkedThinEnv_of_lt K hK h, hmsosRgMarkedFatEnv_of_lt K hK h]
      have := (hmsosRgMarkedWitnessBounds_sixClass K hK).overlap_bound β hβ () hξ T hT x s U hU
      simpa [hmsosRgMarkedWitnessBounds_sixClass_marked] using this
  thin_bound := by
    intro β hβ ξ hξ T hT x s hs U hU
    cases ξ
    by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
    · have hb := hmsosRg_bigParts K hK β hβ (hmsosRgMarkedBeta₁_spec K hK β h).1
        (hmsosRgMarkedBeta₁_spec K hK β h).2.2 T hT x s U
      rw [hmsosRgMarkedThinEnv_of_le K hK h]
      exact hb.2.2.2.1
    · rw [hmsosRgMarkedThinEnv_of_lt K hK h]
      exact (hmsosRgMarkedWitnessBounds_sixClass K hK).overlap_thin_bound β hβ () hξ T hT x s U hU
  fat_bound := by
    intro β hβ ξ hξ T hT x s hs U hU
    cases ξ
    have hge := (hmsosRgMarkedEps_ge K hK β hβ).1
    have hUc : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
    · have hb := hmsosRg_bigParts K hK β hβ (hmsosRgMarkedBeta₁_spec K hK β h).1
        (hmsosRgMarkedBeta₁_spec K hK β h).2.2 T hT x s U
      rw [hmsosRgMarkedFatEnv_of_le K hK h]
      exact hb.2.2.2.2.1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hge hUc))
    · rw [hmsosRgMarkedFatEnv_of_lt K hK h]
      refine ((hmsosRgMarkedWitnessBounds_sixClass K hK).overlap_fat_bound β hβ () hξ T hT x s U
        hU).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hUc))
      exact hge
  envelopes_vanish := by
    intro β hβ ξ hξ T hT x s hs U hU hg
    cases ξ
    by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
    · have hb := hmsosRg_bigParts K hK β hβ (hmsosRgMarkedBeta₁_spec K hK β h).1
        (hmsosRgMarkedBeta₁_spec K hK β h).2.2 T hT x s U
      rw [hmsosRgMarkedThinEnv_of_le K hK h, hmsosRgMarkedFatEnv_of_le K hK h]
      refine hb.2.2.2.2.2 ?_
      simpa [hmsosRgAdmissible, hmsosRgAssemble] using hg
    · rw [hmsosRgMarkedThinEnv_of_lt K hK h, hmsosRgMarkedFatEnv_of_lt K hK h]
      exact (hmsosRgMarkedWitnessBounds_sixClass K hK).overlap_envelopes_vanish β hβ () hξ T hT x s
        U hU hg
  thin_support_count := by
    intro β hβ ξ hξ T hT x s hs m
    exact rgMarkedEnvelope_thin_support_count_of_allThin (hmsosRgAdmissible K hK) hβ hξ T hT
      (fun _ => trivial) _ x m
  fat_support_shape := by
    intro β hβ ξ hξ T hT x s hs P hP
    cases ξ
    by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
    · rw [hmsosRgMarkedFatEnv_of_le K hK h] at hP
      have hδ : 0 ≤ hmsosRgMarkedDelta β :=
        (hmsosRgMarkedDelta_pos (lt_of_lt_of_le (by norm_num)
          (hmsosRgMarkedBeta₁_spec K hK β h).2.1)).le
      have hs := hmsosRg_fatSupports_isFat K hK β hβ T hT x s _ hδ P hP
      have hge := (hmsosRgMarkedEps_ge K hK β hβ).2.1 h
      exact rgIsFatTorusPattern_mono_epsilon T P _ _ _ hge.2 hs
    · rw [hmsosRgMarkedFatEnv_of_lt K hK h] at hP
      exact rgIsFatTorusPattern_of_one_le P _ _ ((hmsosRgMarkedEps_ge K hK β hβ).2.2 h).1
  fat_support_count := by
    intro β hβ ξ hξ T hT x s hs m
    cases ξ
    have hnn : 0 ≤ (hmsosRgAdmissible K hK).shapeConstant / ((T.scale : ℕ) : ℝ) :=
      div_nonneg (hmsosRgAdmissible K hK).shapeConstant_pos.le (Nat.cast_nonneg _)
    have hmc : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
    · have hb := hmsosRgMarkedBeta₁_spec K hK β h
      simp only [hmsosRgMarkedFatEnv_of_le K hK h]
      have hδpos := hmsosRgMarkedDelta_pos (lt_of_lt_of_le (by norm_num) hb.2.1)
      refine (hmsosRg_fatSupports_ncard_le K hK β hβ hb.1 T hT x s m _ hδpos
        (hmsosRgMarkedDelta_le_one hb.2.1)).trans (Real.exp_le_exp.mpr ?_)
      have hge := (hmsosRgMarkedEps_ge K hK β hβ).2.1 h
      show _ ≤ (hmsosRgMarkedEps K hK β + _) * _
      exact mul_le_mul_of_nonneg_right (by linarith [hge.1]) hmc
    · simp only [hmsosRgMarkedFatEnv_of_lt K hK h]
      have hsub : rgTorusRootedPatterns T x m (fun P =>
          (hmsosRgMarkedWitnessBounds_sixClass K hK).overlapFatEnvelope β () T hT x s P.1 ≠ 0) ⊆
          ((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
            x ∈ rgTorusPatternSupport P ∧ rgTorusPatternSize P = m) : Set (RGTorusPattern T)) := by
        intro P hP
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP.2.2, hP.1⟩)
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hc
      have h729 := hmsosRgSixClassRecord_allRootedCount T (hmsosRgShapePeriods T hT).1
        (hmsosRgShapePeriods T hT).2.1 (hmsosRgShapePeriods T hT).2.2
        (hmsosRgShapePeriods_lattice T hT) x m
      have hcR : ((rgTorusRootedPatterns T x m (fun P =>
          (hmsosRgMarkedWitnessBounds_sixClass K hK).overlapFatEnvelope β () T hT x s P.1 ≠ 0)).ncard : ℝ) ≤
          729 ^ m := (Nat.cast_le.mpr hc).trans h729
      refine hcR.trans ?_
      have hl := ((hmsosRgMarkedEps_ge K hK β hβ).2.2 h).2
      have h729e : (729 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 729) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [h729e]
      show _ ≤ Real.exp ((hmsosRgMarkedEps K hK β + _) * _)
      refine Real.exp_le_exp.mpr ?_
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : Real.log 729 ≤
        hmsosRgMarkedEps K hK β + (hmsosRgAdmissible K hK).shapeConstant / ((T.scale : ℕ) : ℝ))
        hmc]

/-!
## `hmsosRgMarkedEnvelopeBounds` (condition (W), `it:rg-marked`, Definition 4.4 [`def:rg-witness`];
HMSOS instance, Theorem 4.7 [`thm:history-rg-input`] §4 [`sec:model-grassmann`], `lem:marked-union-envelopes`
the proof of Lemma 4.12 [`lem:marked-union-envelopes`])

Lean statement:
`def hmsosRgMarkedEnvelopeBounds (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 RGMarkedEnvelopeBounds (hmsosRgAdmissible K hK)`,
with the marked family `hmsosRgSixClassWitnessFamily K hK` (the clause
`hmsosRg_envelopeRecordConclusion` states this equality).

Quantifier order and constants. `K, hK` (compact positive slopes) are fixed first; then the data
`epsilonMarked = hmsosRgMarkedEps K hK`, `markedRadius β = historyRadius β / 2`, the thresholds
`hmsosRgMarkedBeta₁ K hK`, `hmsosRgMarkedThreshold K hK`; all of them depend only on `K, hK` and `β`.
The clauses are uniform in the torus `T`, the root `x`, the threshold `s ≥ 1`, the support `U`
(every connected partial matching, contractible or not) and `m`. The only `n`-dependence is the
entropy term `D.shapeConstant / T.scale` of `fat_support_count`, as in the source.

Premises and where discharged. None beyond the family: every clause is proved.
* `epsilonMarked_tendsto_zero`, `markedRadius_tendsto_top`: Definition 4.4 [`def:rg-witness`].
* `envelope_bound` (the sum `b̄_{x,s}(U)` of `eq:rg-absolute-insertion` has the envelopes
 `b̄ᵗ + b̄ᶠ`): for `β ≥ β₁` the envelopes are the thin and fat allocations of the summands by thin
 mass (`rgMarkedThinPart`, `rgMarkedFatPart`, the proof of Lemma 4.12 [`lem:marked-union-envelopes`], threshold `δ_β = 4 β^{-1/10}`) and
 the sum equals their total (`hmsosRg_bigParts`); for `β < β₁` the envelopes are those of the crude
 record `hmsosRgMarkedWitnessBounds_sixClass`.
* `thin_bound` (Definition 4.4 [`def:rg-witness`]): `hmsosRg_bigParts` from the enhanced budget `hmsosRg_enhancedBudget_of_witness`
 (eq. (4.11) [`eq:marked-collection-budget`]) and `rgMarkedParts_of_enhancedBound`; the constant is `D.c₀` because the
 threshold carries the factor 4 (`hmsosRgMarked_thinExponent`).
* `fat_bound` (Definition 4.4 [`def:rg-witness`]), `envelopes_vanish` (Remark 4.5 [`rem:rg-sources`]): the same lemma.
* `thin_support_count` (Remark 4.5 [`rem:rg-sources`]): `rgMarkedEnvelope_thin_support_count_of_allThin`.
* `fat_support_shape` (Definition 4.4 [`def:rg-witness`]): `hmsosRg_fatSupports_isFat` (union of a witness, fat-labelled
 patterns and a thin remainder, `rgMarkedUnion_isFat`).
* `fat_support_count` (Definition 4.4 [`def:rg-witness`]): `hmsosRg_fatSupports_ncard_le`.
* The sums run over every pattern of the carrier `RGTorusPattern T`, in particular over patterns
 with a nonzero canonical coefficient lying in no periodic reference.

The statements proved are those of Definition 4.4 [`def:rg-witness`], together with the vanishing
and the thin support count of Remark 4.5 [`rem:rg-sources`].
-/

end
end TiltedIsing.Impl.RG
end
