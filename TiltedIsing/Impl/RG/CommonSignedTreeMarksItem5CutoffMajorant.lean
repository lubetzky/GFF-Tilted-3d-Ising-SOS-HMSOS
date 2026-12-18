-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CutoffLimit

import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # A common coefficient majorant from nested absolute cutoff bounds -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3.Item5AddressFamily

/-- Uniform weighted cutoff estimates control the total absolute
mass on the supported families. The same supported mass at each
query dominates every moving finite coefficient and its signed limit. -/
theorem supportedMass_le_of_bounded_cutoffs {I : Type} (A : I → Item5AddressFamily)
    (hA : ∀ i, (A i).Nested) (w : I → ENNReal) (C : ENNReal)
    (hC : ∀ F, (∑' i, w i * ∑ a ∈ (A i).select F, ‖(A i).coefficient a‖ₑ) ≤ C) :
    let B (i : I) := ∑' a : (A i).Supported, ‖(A i).coefficient a.val‖ₑ
    (∑' i, w i * B i) ≤ C ∧
      (∀ F i, ‖((A i).restrict F).value‖ₑ ≤ B i) ∧
      (∀ i, ‖∑' a : (A i).Supported, (A i).coefficient a.val‖ₑ ≤ B i) := by
  classical
  intro B
  have hrewrite (i : I) (F : Item5Cutoff) :
      (∑ a ∈ (A i).supportedWindow F, ‖(A i).coefficient a.val‖ₑ) =
        ∑ a ∈ (A i).select F, ‖(A i).coefficient a‖ₑ := by
    unfold supportedWindow
    exact Finset.sum_subtype_of_mem (fun a => ‖(A i).coefficient a‖ₑ) (fun _ ha => ⟨F, ha⟩)
  have hlim (i : I) :
      Tendsto (fun F => w i * ∑ a ∈ (A i).select F, ‖(A i).coefficient a‖ₑ)
        Item5Cutoff.exhaustion (𝓝 (w i * B i)) := by
    have h := (ENNReal.summable (f := fun a : (A i).Supported =>
      w i * ‖(A i).coefficient a.val‖ₑ)).hasSum.comp ((A i).tendsto_supportedWindow (hA i))
    simpa only [Function.comp_def, ← Finset.mul_sum, hrewrite, ENNReal.tsum_mul_left, B] using h
  refine ⟨?_, fun F i => ?_, fun i => enorm_tsum_le_tsum_enorm⟩
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => le_of_tendsto' (hx := Item5Cutoff.exhaustion_neBot)
      (tendsto_finsetSum S (fun i _ => hlim i)) ?_
    intro F
    exact (ENNReal.sum_le_tsum S).trans (hC F)
  · change ‖∑ a ∈ (A i).select F, (A i).coefficient a‖ₑ ≤ B i
    refine (enorm_sum_le _ _).trans ?_
    rw [← hrewrite i F]
    exact ENNReal.sum_le_tsum _

/-- Positive weights and finite total mass give the signed cutoff
limit at each query on the common exhaustion. -/
theorem tendsto_restrict_of_bounded_weighted_cutoffs {I : Type} (A : I → Item5AddressFamily)
    (hA : ∀ i, (A i).Nested) (w : I → ENNReal) {C : ENNReal} (hfinite : C < ⊤)
    (hC : ∀ F, (∑' i, w i * ∑ a ∈ (A i).select F, ‖(A i).coefficient a‖ₑ) ≤ C)
    (i : I) (hw : w i ≠ 0) :
    Tendsto (fun F => ((A i).restrict F).value) Item5Cutoff.exhaustion
      (𝓝 (∑' a : (A i).Supported, (A i).coefficient a.val)) := by
  have htotal := (supportedMass_le_of_bounded_cutoffs A hA w C hC).1
  have hterm := (ENNReal.le_tsum i).trans htotal
  have hi : (∑' a : (A i).Supported, ‖(A i).coefficient a.val‖ₑ) ≠ ⊤ := by
    intro htop
    change w i * (∑' a : (A i).Supported, ‖(A i).coefficient a.val‖ₑ) ≤ C at hterm
    rw [htop, ENNReal.mul_top hw] at hterm
    exact (not_le_of_gt hfinite) hterm
  have hs := (tsum_enorm_ne_top_iff_summable_norm.mp hi).of_norm
  simpa only [Function.comp_def, sum_supportedWindow] using
    hs.hasSum.comp ((A i).tendsto_supportedWindow (hA i))

end TiltedIsing.Impl.RG.Packet3.Item5AddressFamily
