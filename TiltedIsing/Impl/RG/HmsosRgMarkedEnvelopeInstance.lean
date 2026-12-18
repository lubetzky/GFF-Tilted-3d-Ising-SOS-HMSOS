-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgMarkedEnvelopeRecord

import Mathlib.Tactic

/-!
# The record `RGMarkedEnvelopeBounds` for the HMSOS family

Definition 4.4 [`def:rg-witness`] (`it:rg-marked`). Statement at the end of the file.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

theorem hmsosRgMarkedDelta_tendsto : Tendsto hmsosRgMarkedDelta atTop (𝓝 0) := by
  unfold hmsosRgMarkedDelta
  exact tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))

theorem hmsosRgMarkedDeltaLog_tendsto :
    Tendsto (fun β => hmsosRgMarkedDelta β * (Real.log (1458 / hmsosRgMarkedDelta β) + 2))
      atTop (𝓝 0) := by
  have hc : Continuous fun d : ℝ => d * (Real.log 1458 + 2) - d * Real.log d :=
    (continuous_id.mul continuous_const).sub Real.continuous_mul_log
  have h0 := (hc.tendsto 0).comp hmsosRgMarkedDelta_tendsto
  simp only [zero_mul, Real.log_zero, mul_zero, sub_zero] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  have hd := hmsosRgMarkedDelta_pos hβ
  simp only [Function.comp]
  rw [Real.log_div (by norm_num) hd.ne']
  ring

/-- The error of the big-`β` regime. -/
def hmsosRgMarkedEpsBig (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  hmsosRgSixClassRecordEpsilon K hK β +
    hmsosRgMarkedDelta β * (Real.log (1458 / hmsosRgMarkedDelta β) + 2) +
    (64 * ((hmsosRgAdmissible K hK).epsilon β + hmsosRgSixClassRecordEpsilon K hK β) +
      32 * hmsosRgMarkedDelta β)

theorem hmsosRgMarkedEpsBig_tendsto (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgMarkedEpsBig K hK) atTop (𝓝 0) := by
  have h1 := hmsosRgSixClassRecordEpsilon_tendsto K hK
  have h2 := hmsosRgMarkedDeltaLog_tendsto
  have h3 : Tendsto (hmsosRgAdmissible K hK).epsilon atTop (𝓝 0) :=
    (hmsosRgAdmissible K hK).epsilon_tendsto_zero
  have h4 := hmsosRgMarkedDelta_tendsto
  have := (h1.add h2).add (((h3.add h1).const_mul 64).add (h4.const_mul 32))
  have h5 : Tendsto (fun β => hmsosRgMarkedEpsBig K hK β) atTop (𝓝 0) := by
    unfold hmsosRgMarkedEpsBig
    simpa using this
  exact h5

/-- The error of the record: `ε_big` above `β₁`, a crude error below. -/
def hmsosRgMarkedEps (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  if hmsosRgMarkedBeta₁ K hK ≤ β then hmsosRgMarkedEpsBig K hK β
  else hmsosRgSixClassRecordEpsilon K hK β + 2 * Real.log 729 + 2

theorem hmsosRgMarkedEps_tendsto (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgMarkedEps K hK) atTop (𝓝 0) := by
  refine (hmsosRgMarkedEpsBig_tendsto K hK).congr' ?_
  filter_upwards [eventually_ge_atTop (hmsosRgMarkedBeta₁ K hK)] with β hβ
  simp [hmsosRgMarkedEps, hβ]

theorem hmsosRgMarkedEps_pos (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) : 0 < hmsosRgMarkedEps K hK β := by
  have h2 := hmsosRgSixClassRecordEpsilon_pos K hK β hβ
  have hl : 0 < Real.log 729 := Real.log_pos (by norm_num)
  by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
  · have hb := (hmsosRgMarkedBeta₁_spec K hK β h).2.1
    have hd := hmsosRgMarkedDelta_pos (lt_of_lt_of_le (by norm_num) hb)
    have hd1 := hmsosRgMarkedDelta_le_one hb
    have hlog : 0 ≤ Real.log (1458 / hmsosRgMarkedDelta β) :=
      Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
    have h3 := (hmsosRgAdmissible K hK).epsilon_pos β hβ
    have heq : hmsosRgMarkedEps K hK β = hmsosRgMarkedEpsBig K hK β := by
      simp [hmsosRgMarkedEps, h]
    rw [heq]
    unfold hmsosRgMarkedEpsBig
    positivity
  · have heq : hmsosRgMarkedEps K hK β =
        hmsosRgSixClassRecordEpsilon K hK β + 2 * Real.log 729 + 2 := by
      simp [hmsosRgMarkedEps, h]
    rw [heq]
    positivity

theorem hmsosRgMarkedEps_ge (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    hmsosRgSixClassRecordEpsilon K hK β ≤ hmsosRgMarkedEps K hK β ∧
    (hmsosRgMarkedBeta₁ K hK ≤ β →
      hmsosRgSixClassRecordEpsilon K hK β + hmsosRgMarkedDelta β *
        (Real.log (1458 / hmsosRgMarkedDelta β) + 2) ≤ hmsosRgMarkedEps K hK β ∧
      64 * ((hmsosRgAdmissible K hK).epsilon β + hmsosRgSixClassRecordEpsilon K hK β) +
        32 * hmsosRgMarkedDelta β ≤ hmsosRgMarkedEps K hK β) ∧
    (¬ hmsosRgMarkedBeta₁ K hK ≤ β → 1 ≤ hmsosRgMarkedEps K hK β ∧
      Real.log 729 ≤ hmsosRgMarkedEps K hK β) := by
  have h2 := hmsosRgSixClassRecordEpsilon_pos K hK β hβ
  have h3 := (hmsosRgAdmissible K hK).epsilon_pos β hβ
  have hl : 0 < Real.log 729 := Real.log_pos (by norm_num)
  have hl13 : 1 ≤ 2 * Real.log 729 + 2 := by linarith
  by_cases h : hmsosRgMarkedBeta₁ K hK ≤ β
  · have hb := (hmsosRgMarkedBeta₁_spec K hK β h).2.1
    have hd := hmsosRgMarkedDelta_pos (lt_of_lt_of_le (by norm_num) hb)
    have hd1 := hmsosRgMarkedDelta_le_one hb
    have hlog : 0 ≤ Real.log (1458 / hmsosRgMarkedDelta β) :=
      Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
    have hprod : 0 ≤ hmsosRgMarkedDelta β * (Real.log (1458 / hmsosRgMarkedDelta β) + 2) := by
      positivity
    have heq : hmsosRgMarkedEps K hK β = hmsosRgMarkedEpsBig K hK β := by
      simp [hmsosRgMarkedEps, h]
    rw [heq]
    unfold hmsosRgMarkedEpsBig
    refine ⟨by linarith, fun _ => ⟨by nlinarith, by nlinarith⟩, fun hh => absurd h hh⟩
  · have heq : hmsosRgMarkedEps K hK β =
        hmsosRgSixClassRecordEpsilon K hK β + 2 * Real.log 729 + 2 := by
      simp [hmsosRgMarkedEps, h]
    rw [heq]
    refine ⟨by linarith, fun hh => absurd hh h, fun _ => ⟨by linarith, by linarith⟩⟩

/-- The envelopes of the record. -/
def hmsosRgMarkedThinEnv (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) (ξ : Unit)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) : ℝ :=
  if hmsosRgMarkedBeta₁ K hK ≤ β then
    rgMarkedThinPart ((hmsosRgAdmissible K hK).torusThinEnvelope β ξ T hT)
      ((hmsosRgAdmissible K hK).torusFatEnvelope β ξ T hT)
      (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U
  else (hmsosRgMarkedWitnessBounds_sixClass K hK).overlapThinEnvelope β ξ T hT x s U

def hmsosRgMarkedFatEnv (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) (ξ : Unit)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) : ℝ :=
  if hmsosRgMarkedBeta₁ K hK ≤ β then
    rgMarkedFatPart ((hmsosRgAdmissible K hK).torusThinEnvelope β ξ T hT)
      ((hmsosRgAdmissible K hK).torusFatEnvelope β ξ T hT)
      (hmsosRgSixClassWitnessFamily K hK β T hT) x s (hmsosRgMarkedDelta β) U
  else (hmsosRgMarkedWitnessBounds_sixClass K hK).overlapFatEnvelope β ξ T hT x s U

end
end TiltedIsing.Impl.RG
end
