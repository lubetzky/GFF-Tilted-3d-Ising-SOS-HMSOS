-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellRowMass
import Mathlib.Tactic

/-! # Combining the absolute marked row with pinned bulk shell rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

/-- The joint mass input to the anchored shell determinant bound (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). The marked pivot is measured from the source at zero
and summed once. The ordinary pinned row masses factor out of that
sum. The marked row can be taken from
`witnessEndpoint_shellRow_of_orderedAtoms`. -/
theorem witnessEndpoint_shellDatum_pivotMass
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (V : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (κ ℓ s : ℝ) (B : ℝ) (bulk : Fin (r + 1) → ℝ)
    (hbulk : ∀ i, i ≠ root → 0 ≤ bulk i) :
    let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}
    let row (i : Fin (r + 1)) (z : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
      V i (fun j => (z j).1) (fun j => (z j).2)
    let mass (z : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ *
        (jetPositionWeight (κ + ℓ) s (fun j => (z j).2 - (z (pivot root)).2) *
          jetKernelOneStepLineWeight κ s (-(z (pivot root)).2)) * ‖row root z‖
    Summable mass → (∑' z, mass z) ≤ B →
    let W (i : Fin (r + 1)) (y : Y i) :=
      (s ^ 2)⁻¹ * jetPositionWeight (κ + ℓ) s (fun j => (y.val j).2)
    (∀ i, i ≠ root → Summable (fun y => W i y * ‖row i y.val‖)) →
    (∀ i, i ≠ root → (∑' y, W i y * ‖row i y.val‖) ≤ bulk i) →
    let charge (v : ℤ × ℤ) (i : Fin (r + 1)) :=
      if i = root then jetKernelOneStepLineWeight κ s (-v) else 1
    let T (v : ℤ × ℤ) (i : Fin (r + 1)) (y : Y i) :=
      W i y * (charge v i * ‖V i (fun j => (y.val j).1)
        (fun j => (y.val j).2 + if i = root then v else 0)‖)
    let M (v : ℤ × ℤ) (i : Fin (r + 1)) :=
      if i = root then ∑' y, T v i y else bulk i
    (∀ v i, Summable (T v i)) ∧ (∀ v i, (∑' y, T v i y) ≤ M v i) ∧
      Summable (fun v => ∏ i, M v i) ∧
      (∑' v, ∏ i, M v i) ≤ B * (∏ i ∈ Finset.univ.erase root, bulk i) := by
  intro Y row mass hm hmB W hsum hle charge T M
  have hm₀ := witnessEndpoint_shellRow_pivotMass (row root) (pivot root) 0 κ ℓ s
  obtain ⟨hpin, houter, heq⟩ := hm₀ (by simpa only [zero_sub] using hm)
  have hT (v : ℤ × ℤ) : Summable (T v root) := by
    simpa only [T, W, charge, ite_true, zero_add, row] using hpin v
  have hTS : Summable (fun v => ∑' y, T v root y) := by
    simpa only [T, W, charge, ite_true, zero_add, row] using houter
  have hTB : (∑' v, ∑' y, T v root y) ≤ B := by
    have hEq : (∑' v, ∑' y, T v root y) = ∑' z, mass z := by
      simpa only [T, W, charge, ite_true, zero_add, zero_sub, row] using heq
    exact hEq.le.trans hmB
  have hprod (v : ℤ × ℤ) :
      (∏ i, M v i) = (∑' y, T v root y) * ∏ i ∈ Finset.univ.erase root, bulk i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    simp only [M, ite_true]
    congr 1
    exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v i
    by_cases hi : i = root
    · subst i
      exact hT v
    · simpa only [T, charge, ite_eq_right hi, one_mul, add_zero, row] using hsum i hi
  · intro v i
    by_cases hi : i = root
    · simp only [M, ite_eq_left hi, le_refl]
    · simpa only [M, T, charge, ite_eq_right hi, one_mul, add_zero, row] using hle i hi
  · simpa only [hprod] using hTS.mul_right (∏ i ∈ Finset.univ.erase root, bulk i)
  · simp only [hprod, tsum_mul_right]
    exact mul_le_mul_of_nonneg_right hTB
      (Finset.prod_nonneg fun i hi => hbulk i (Finset.ne_of_mem_erase hi))

end TiltedIsing.Impl.Transfer
