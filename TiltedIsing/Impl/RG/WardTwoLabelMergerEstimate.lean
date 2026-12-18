-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMergerCarry
public import TiltedIsing.Impl.RG.CoefficientRgSourceShellSums
public import TiltedIsing.Impl.RG.ReferenceUVTwoSourceSplits
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

/-- The source-tree split for two tested labels has one joining scale.  A
merger recurrence with its spatial connecting weight therefore gives the
uniform (2^{-j/2}) row bound after summing that joining scale. -/
theorem packet8Ward_twoLabelMerger_spatialReadout_le
    {B J c distance : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) (hc : 0 < c)
    (hDistance : 0 ≤ distance) (X Y : ℕ → ℝ)
    (hStart : X 0 ≤ B * Real.exp (-c * Real.sqrt distance))
    (hStep : ∀ j, X (j + 1) ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) * X j +
        B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j)))
    (hReadout : ∀ j, Y j ≤ J * X j +
      B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
        Real.exp (-c * Real.sqrt (distance / 2 ^ j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      Y j ≤ C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j *
        (1 + distance) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(c / 2) * Real.sqrt (distance / 2 ^ j)) := by
  let q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let R : ℕ → ℝ := fun k => Real.exp (-c * Real.sqrt (distance / 2 ^ k))
  have hq : 0 < q := by dsimp [q]; exact two_rpow_neg_pos _
  have hR : ∀ k, 0 ≤ R k := by
    intro k
    exact (Real.exp_pos _).le
  have hStart' : X 0 ≤ B * R 0 := by
    simpa [R] using hStart
  have hStep' : ∀ j, X (j + 1) ≤ q * X j + B * q ^ (2 * j) * R j := by
    intro j
    simpa [q, R, mul_assoc] using hStep j
  have hReadout' : ∀ j, Y j ≤ J * X j + B * q ^ (2 * j) * R j := by
    intro j
    simpa [q, R, mul_assoc] using hReadout j
  have hMerger := sourceRGTwoSourceMerger_readout_le_of_step hq hB hJ
    X R Y hR hStart' hStep' hReadout'
  obtain ⟨K, hKpos, hK⟩ := twoSourceScaleSum_le
    (θ := (1 / 2 : ℝ)) (c := c) (by norm_num) (by norm_num) hc
  have hScale (j : ℕ) :
      (∑ k ∈ Finset.range (j + 1), q ^ (j - k) * q ^ (2 * k) * R k) ≤
        K * q ^ j * (1 + distance) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(c / 2) * Real.sqrt (distance / 2 ^ j)) := by
    simpa [q, R] using hK distance hDistance j
  let A : ℝ := J * (B + B / q) + B
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  refine ⟨A * K, mul_nonneg hA hKpos.le, fun j => ?_⟩
  calc
    Y j ≤ A * ∑ k ∈ Finset.range (j + 1), q ^ (j - k) * q ^ (2 * k) * R k :=
      hMerger j
    _ ≤ A * (K * q ^ j * (1 + distance) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(c / 2) * Real.sqrt (distance / 2 ^ j))) :=
      mul_le_mul_of_nonneg_left (hScale j) hA
    _ = A * K * q ^ j * (1 + distance) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(c / 2) * Real.sqrt (distance / 2 ^ j)) := by ring

/-- When the empty and full two-label blocks vanish, the ordered singleton
decomposition bounds the full readout by the two one-block merger estimates. -/
theorem packet8Ward_twoLabelBlockSum_le
    (F : Finset (Fin 2) → ℕ → ℝ) (E : ℕ → ℝ)
    (hEmpty : ∀ j, F ∅ j = 0) (hFull : ∀ j, F Finset.univ j = 0)
    (hSingleton : ∀ (t : Equiv.Perm (Fin 2)) j, F {t.symm 0} j ≤ E j) :
    ∀ j, (∑ J : Finset (Fin 2), F J j) ≤ 2 * E j := by
  intro j
  rw [referenceUV_sum_twoSourceSingletons (fun J => F J j) (hEmpty j) (hFull j)]
  calc
    (∑ t : Equiv.Perm (Fin 2), F {t.symm 0} j) ≤
        ∑ t : Equiv.Perm (Fin 2), E j :=
      Finset.sum_le_sum fun t _ => hSingleton t j
    _ = 2 * E j := by norm_num [Fintype.card_perm]

/-- The pruned two-source tree has only the two ordered singleton blocks.
If each block obeys the one-merger readout, their full partition function
inherits the same spatially weighted geometric scale decay. -/
theorem packet8Ward_twoLabelPrunedTree_spatialReadout_le
    {B J c distance : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) (hc : 0 < c)
    (hDistance : 0 ≤ distance) (X : ℕ → ℝ)
    (F : Finset (Fin 2) → ℕ → ℝ)
    (hEmpty : ∀ j, F ∅ j = 0) (hFull : ∀ j, F Finset.univ j = 0)
    (hStart : X 0 ≤ B * Real.exp (-c * Real.sqrt distance))
    (hStep : ∀ j, X (j + 1) ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) * X j +
        B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j)))
    (hBlock : ∀ (t : Equiv.Perm (Fin 2)) j,
      F {t.symm 0} j ≤ J * X j +
        B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      (∑ S : Finset (Fin 2), F S j) ≤
        C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j *
          (1 + distance) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(c / 2) * Real.sqrt (distance / 2 ^ j)) := by
  let Y : ℕ → ℝ := fun j => ∑ S : Finset (Fin 2), F S j
  have hStart' : X 0 ≤ (2 * B) * Real.exp (-c * Real.sqrt distance) := by
    apply le_trans hStart
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Real.exp_pos _).le
  have hStep' : ∀ j, X (j + 1) ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) * X j +
        (2 * B) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j)) := by
    intro j
    have hweight : 0 ≤
        ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j)) := by positivity
    have hterm : B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j)) ≤
        (2 * B) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j)) := by
      calc
        _ = B * (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
            Real.exp (-c * Real.sqrt (distance / 2 ^ j))) := by ring
        _ ≤ (2 * B) * (((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
            Real.exp (-c * Real.sqrt (distance / 2 ^ j))) :=
          mul_le_mul_of_nonneg_right (by linarith) hweight
        _ = _ := by ring
    exact (hStep j).trans (add_le_add le_rfl hterm)
  have hReadout' : ∀ j, Y j ≤ (2 * J) * X j +
      (2 * B) * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
        Real.exp (-c * Real.sqrt (distance / 2 ^ j)) := by
    intro j
    have hRows := packet8Ward_twoLabelBlockSum_le F
      (fun j => J * X j + B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
        Real.exp (-c * Real.sqrt (distance / 2 ^ j))) hEmpty hFull hBlock j
    calc
      Y j ≤ 2 * (J * X j + B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
          Real.exp (-c * Real.sqrt (distance / 2 ^ j))) := by
        simpa [Y] using hRows
      _ = (2 * J) * X j + (2 * B) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j) *
            Real.exp (-c * Real.sqrt (distance / 2 ^ j)) := by ring
  obtain ⟨C, hC, hY⟩ := packet8Ward_twoLabelMerger_spatialReadout_le
    (B := 2 * B) (J := 2 * J) (c := c) (distance := distance)
    (by positivity) (by positivity) hc hDistance X Y hStart' hStep' hReadout'
  refine ⟨C, hC, fun j => ?_⟩
  simpa [Y] using hY j

/-- A finite lifted two-label run sums to its depth-zero value; its spatially
unresolved merger recursion gives a geometric bound on every row. -/
theorem packet8Ward_twoLabelLiftedRows_of_mergerBounds
    {B J : ℝ} (hB : 0 ≤ B) (hJ : 0 ≤ J) (N : ℕ)
    (W U : ℕ → ℂ) (X : ℕ → ℝ)
    (hSplit : ∀ j < N, U j = W j + U (j + 1))
    (hLast : W N = U N) (hZero : ∀ j > N, W j = 0)
    (hStart : X 0 ≤ B)
    (hStep : ∀ j, X (j + 1) ≤
      ((2 : ℝ) ^ (-(1 / 2 : ℝ))) * X j +
        B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j))
    (hReadout : ∀ j, ‖W j‖ ≤ J * X j +
      B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 * j)) :
    HasSum W (U 0) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
      ‖W j‖ ≤ C * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  have hFinite : (∑ j ∈ Finset.range N, W j) = U 0 - U N := by
    rw [← Finset.sum_range_sub' U N]
    exact Finset.sum_congr rfl fun j hj => by
      rw [hSplit j (Finset.mem_range.mp hj), add_sub_cancel_right]
  have hTotal : (∑ j ∈ Finset.range (N + 1), W j) = U 0 := by
    rw [Finset.sum_range_succ, hFinite, hLast]
    abel
  have hHasSum : HasSum W (U 0) := by
    rw [← hTotal]
    exact hasSum_sum_of_ne_finset_zero fun j hj =>
      hZero j (by simp only [Finset.mem_range] at hj; omega)
  let Y : ℕ → ℝ := fun j => ‖W j‖
  obtain ⟨C, hC, hY⟩ := packet8Ward_twoLabelMerger_spatialReadout_le
    (B := B) (J := J) (c := 1) (distance := 0) hB hJ zero_lt_one
    (by norm_num) X Y (by simpa [Y] using hStart)
    (fun j => by simpa [Y] using hStep j)
    (fun j => by simpa [Y] using hReadout j)
  refine ⟨hHasSum, C, hC, fun j => ?_⟩
  simpa [Y] using hY j

end TiltedIsing.Impl.RG.Weak51

end
