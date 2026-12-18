-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickOccurrenceLabels
public import TiltedIsing.Impl.RG.ShortMemorySpatialFactorials
public import TiltedIsing.Impl.RG.JetKernelOneStepConservation
public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-! # Unused-field factorials of the actual Wick histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- Selected Wick occurrences as an injection into the entire assembled
vertex word, including its retained occurrences. -/
@[expose] noncomputable def wickHistoryCompleteOccurrenceEmbedding {q n k : ℕ} :
    ContractionHistory q k ↪ (Fin (k + k) ↪ Fin (q + q + n)) where
  toFun h := (wickHistoryOccurrenceLabel h).trans (Fin.castAddEmb n)
  inj' := by
    intro h h' he
    apply wickHistoryOccurrenceLabel_injective
    apply Function.Embedding.ext
    intro i
    exact (Fin.castAddEmb n).injective
      (congrArg (fun e : Fin (k + k) ↪ Fin (q + q + n) => e i) he)

/-- The actual ordered datum normalization over the output factorial
splits into the child shuffle, the selected-occurrence weight, and the
inverse factorial of the unused slots. The sibling factorial is kept. -/
theorem wickDatum_normalization_split_unused {r q n k : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) :
    ‖jetKernelOneStepDatumNormalization d‖ / ((n.factorial : ℝ) * ((r + 1).factorial : ℝ)) =
      (((Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
          ((r + 1).factorial : ℝ)) / (((q + q + n) - (k + k)).factorial : ℝ)) *
        (((q + q + n) - (k + k)).factorial : ℝ) / ((q + q + n).factorial : ℝ) := by
  let F : ℕ := q + q + n
  let f := fun i => (d.words i).length
  let N : ℝ := Nat.card (ShortMemoryChildFieldShuffle f)
  let P : ℝ := ∏ i, (f i).factorial
  have hF : ∑ i, f i = F := by
    simpa [F, f] using jetKernelOneStep_sum_occurrences d (fun _ => (1 : ℕ))
  have hshuffle := shortMemory_child_field_shuffle_factorial f
  rw [hF] at hshuffle
  have hcast : N * P = (F.factorial : ℝ) := by
    dsimp only [N, P]
    exact_mod_cast hshuffle
  have hnorm : ‖jetKernelOneStepDatumNormalization d‖ = n.factorial / P := by
    rw [jetKernelOneStepDatumNormalization, norm_div, Complex.norm_natCast, norm_prod]
    simp only [Complex.norm_natCast, P, f]
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  rw [hnorm]
  change _ = N / ((r + 1).factorial : ℝ) / ((F - (k + k)).factorial : ℝ) *
    ((F - (k + k)).factorial : ℝ) / (F.factorial : ℝ)
  rw [← hcast]
  have hN : N ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hcast
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hcast.symm
  field_simp

/-- Reindex the weighted sum of all retained histories into the full
occurrence word. The weight is exactly the unused-field ratio from the
factorial count, with the actual datum scalar outside the sum. -/
theorem wickHistory_normalized_sum_eq_completeLabels {r q n k : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (S : Finset (ContractionHistory q k)) (mass : (Fin (k + k) ↪ Fin (q + q + n)) → ℝ) :
    let E := wickHistoryCompleteOccurrenceEmbedding (q := q) (n := n) (k := k)
    let F := q + q + n
    let U := (F - (k + k)).factorial
    let P := (Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
      ((r + 1).factorial : ℝ) / (U : ℝ)
    (∑ h ∈ S,
      (‖jetKernelOneStepDatumNormalization d‖ / ((n.factorial : ℝ) * ((r + 1).factorial : ℝ))) *
        mass (E h)) =
      P * ∑ label ∈ S.map E, ((U : ℝ) / (F.factorial : ℝ)) * mass label := by
  intro E F U P
  rw [Finset.mul_sum, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro h _
  rw [wickDatum_normalization_split_unused (k := k) d]
  change P * (U : ℝ) / (F.factorial : ℝ) * mass (E h) =
    P * ((U : ℝ) / (F.factorial : ℝ) * mass (E h))
  ring

/-- A positive bound for one fixed selected tree after the exact scalar
transport. The supplied mass can already include position and sampler
sums; the factorial count charges each compatible history once. -/
theorem wickHistory_normalized_sum_le_of_completeLabelBound {r q n k : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (S : Finset (ContractionHistory q k)) (hk : k ≤ q)
    (mass : (Fin (k + k) ↪ Fin (q + q + n)) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ h ∈ S, mass (wickHistoryCompleteOccurrenceEmbedding h) ≤ M) :
    (∑ h ∈ S,
      (‖jetKernelOneStepDatumNormalization d‖ / ((n.factorial : ℝ) * ((r + 1).factorial : ℝ))) *
        mass (wickHistoryCompleteOccurrenceEmbedding h)) ≤
      ((Nat.card (ShortMemoryChildFieldShuffle fun i => (d.words i).length) : ℝ) /
        ((r + 1).factorial : ℝ) / (((q + q + n) - (k + k)).factorial : ℝ)) * M := by
  rw [wickHistory_normalized_sum_eq_completeLabels d S mass]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F := q + q + n
  let U := (F - (k + k)).factorial
  let E := wickHistoryCompleteOccurrenceEmbedding (q := q) (n := n) (k := k)
  change (∑ label ∈ S.map E, ((U : ℝ) / (F.factorial : ℝ)) * mass label) ≤ M
  calc
    _ ≤ ∑ label ∈ S.map E, ((U : ℝ) / (F.factorial : ℝ)) * M := by
      apply Finset.sum_le_sum
      intro label hlabel
      obtain ⟨h, hh, rfl⟩ := Finset.mem_map.mp hlabel
      exact mul_le_mul_of_nonneg_left (hm h hh) (by positivity)
    _ ≤ M := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left hM
        (shortMemory_restricted_occurrence_normalized F (k + k) (by dsimp [F]; omega) _)

end TiltedIsing.Impl.RG.Packet3
