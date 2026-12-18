-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickFactorials
public import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-! # Complete occurrence labels for absolute position sums -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

/-- Reindex absolute position masses along the actual complete-slot
embedding, with the unused-field factorial present on both sides.
Every occurrence remains distinct, even if its coordinates coincide. -/
theorem wickHistory_normalized_ennreal_sum_eq_completeLabels {r q n k : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (S : Finset (ContractionHistory q k)) (A : ContractionHistory q k → ENNReal) :
    let E := wickHistoryCompleteOccurrenceEmbedding (q := q) (n := n) (k := k)
    let F := q + q + n
    let U := (F - (k + k)).factorial
    let P := (Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
      ((r + 1).factorial : ℝ) / (U : ℝ)
    let W := Function.extend E A (fun _ => 0)
    (∑ h ∈ S,
      ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d‖ /
        ((n.factorial : ℝ) * ((r + 1).factorial : ℝ))) * A h) =
      ENNReal.ofReal P * ∑ label ∈ S.map E, ENNReal.ofReal ((U : ℝ) / (F.factorial : ℝ)) * W label := by
  classical
  intro E F U P W
  rw [Finset.mul_sum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro h _
  change _ = ENNReal.ofReal P * (ENNReal.ofReal ((U : ℝ) / (F.factorial : ℝ)) * W (E h))
  have hw : W (E h) = A h := E.injective.extend_apply A _ h
  rw [hw, ← mul_assoc, ← ENNReal.ofReal_mul (show 0 ≤ P by dsimp [P]; positivity)]
  congr 2
  rw [wickDatum_normalization_split_unused (k := k) d]
  change P * (U : ℝ) / (F.factorial : ℝ) = P * ((U : ℝ) / (F.factorial : ℝ))
  ring

/-- The bound on a single absolute position sum yields the normalized
sum on an entire compatible history family. This uses the existing
complete-occurrence count and applies to the sampled and retained rows. -/
theorem wickHistory_normalized_ennreal_sum_le_of_completeLabelBound {r q n k : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (S : Finset (ContractionHistory q k)) (hk : k ≤ q)
    (A : ContractionHistory q k → ENNReal) {M : ℝ}
    (hm : ∀ h ∈ S, A h ≤ ENNReal.ofReal M) :
    (∑ h ∈ S,
      ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d‖ /
        ((n.factorial : ℝ) * ((r + 1).factorial : ℝ))) * A h) ≤
      ENNReal.ofReal (((Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
        ((r + 1).factorial : ℝ) / (((q + q + n) - (k + k)).factorial : ℝ)) * M) := by
  classical
  rw [wickHistory_normalized_ennreal_sum_eq_completeLabels]
  let E := wickHistoryCompleteOccurrenceEmbedding (q := q) (n := n) (k := k)
  let F := q + q + n
  let U := (F - (k + k)).factorial
  let P := (Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
    ((r + 1).factorial : ℝ) / (U : ℝ)
  let w := (U : ℝ) / (F.factorial : ℝ)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  let W := Function.extend E A (fun _ => 0)
  change ENNReal.ofReal P * (∑ label ∈ S.map E, ENNReal.ofReal w * W label) ≤ ENNReal.ofReal (P * M)
  rw [ENNReal.ofReal_mul hP]
  apply mul_le_mul_right
  calc
    _ ≤ ∑ _label ∈ S.map E, ENNReal.ofReal w * ENNReal.ofReal M := by
      apply Finset.sum_le_sum
      intro label hlabel
      obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hlabel
      have he : W (E h) = A h := E.injective.extend_apply A _ h
      rw [he]
      exact mul_le_mul_right (hm h hh) _
    _ = ENNReal.ofReal (∑ _label ∈ S.map E, w) * ENNReal.ofReal M := by
      rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun _ _ => hw)]
    _ ≤ _ := by
      have hcount : (∑ _label ∈ S.map E, w) ≤ 1 :=
        shortMemory_restricted_occurrence_normalized F (k + k) (by dsimp [F]; omega) _
      simpa only [ENNReal.ofReal_one, one_mul] using
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hcount) (ENNReal.ofReal M)

end TiltedIsing.Impl.RG.Packet3
