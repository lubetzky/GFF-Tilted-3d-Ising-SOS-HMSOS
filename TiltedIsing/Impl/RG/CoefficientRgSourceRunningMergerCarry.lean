-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWick
import Mathlib.Tactic

/-! # Scalar propagation of the two-source merger weights -/

public section

namespace TiltedIsing.Impl.RG

/-- The joint diameter of the retained fields and physical sources pays
the connecting weight between any two marks of the tuple. -/
theorem sourceRGFixedMarkOutgoingWeight_ge_sourceDiameter
    {n m : ℕ} {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (x : Fin n → ℤ × ℤ) (e : Fin m → CoefficientRgEdge) :
    Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) ≤
      sourceRGFixedMarkOutgoingWeight κ s x e := by
  let y (i : Fin m) := selectedPatchFourierCoord (e i).1
  let X := Set.range (fun i => rgIntegerDisplacement (x i)) ∪ Set.range (rgIntegerDisplacement ∘ y)
  have hX : X.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hd : coefficientRgEdgeTupleDiameter e ≤ 2 * Metric.diam X := by
    by_cases hm : m = 0
    · simp only [coefficientRgEdgeTupleDiameter, hm, dite_true]
      positivity
    rw [coefficientRgEdgeTupleDiameter, dite_eq_right hm]
    apply Finset.sup'_le
    intro ij _
    let d := rgIntegerDisplacement (y ij.1 - y ij.2)
    have he : momentumNorm (rgIntegerDisplacement ((e ij.1).1 - (e ij.2).1)) = momentumNorm d := by
      simp only [d, y, momentumNorm, rgIntegerDisplacement, selectedPatchFourierCoord,
        Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
      congr 1
      ring
    change momentumNorm (rgIntegerDisplacement ((e ij.1).1 - (e ij.2).1)) ≤ _
    rw [he]
    have hdist : ‖d‖ = dist (rgIntegerDisplacement (y ij.1)) (rgIntegerDisplacement (y ij.2)) := by
      rw [dist_eq_norm]
      congr 1
      ext <;> simp [d, rgIntegerDisplacement]
    have hnorm : ‖d‖ ≤ Metric.diam X := hdist.trans_le
      (Metric.dist_le_diam_of_mem hX.isBounded (Or.inr ⟨ij.1, rfl⟩) (Or.inr ⟨ij.2, rfl⟩))
    have h₂ : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    exact (momentumNorm_le_sqrt_two_mul_productNorm d).trans
      (mul_le_mul h₂ hnorm (norm_nonneg _) (by norm_num))
  have hS : Real.sqrt (s * coefficientRgEdgeTupleDiameter e) ≤
      Real.sqrt 2 * Real.sqrt (s * Metric.diam X) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_left hd hs).trans_eq (by ring))
  have hr : κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e) ≤
      κ * Real.sqrt (s * Metric.diam X) := by
    refine (mul_le_mul_of_nonneg_left hS (div_nonneg hκ (Real.sqrt_nonneg _))).trans_eq ?_
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
  exact Real.exp_le_exp.mpr hr

/-- At a new merger, half of the joint diameter weight is enough
to keep the outgoing norm and reserve a connecting exponential
for the two physical marks at the original merger scale. -/
theorem sourceRGFixedMarkOutgoingWeight_mul_mergerReserve_le
    {n : ℕ} {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (x : Fin n → ℤ × ℤ) (e : Fin 2 → CoefficientRgEdge) :
    sourceRGFixedMarkOutgoingWeight κ s x e *
        Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) ≤
      sourceRGFixedMarkOutgoingWeight (2 * κ) s x e := by
  calc
    _ ≤ sourceRGFixedMarkOutgoingWeight κ s x e * sourceRGFixedMarkOutgoingWeight κ s x e :=
      mul_le_mul_of_nonneg_left (sourceRGFixedMarkOutgoingWeight_ge_sourceDiameter hκ hs x e)
        (Real.exp_nonneg _)
    _ = _ := by
      unfold sourceRGFixedMarkOutgoingWeight
      rw [← Real.exp_add]
      congr 1
      ring

/-- Keeping the two marks in one child propagates their earlier
merger weight. A new merger receives the square of the one-source
decay, with the spatial weight left at the scale of that merger.
The initial endpoint contributes its own scale-zero term. -/
theorem sourceRGTwoSourceMerger_carry_le_of_step {q : ℝ} (hq : 0 ≤ q)
    (X R : ℕ → ℝ) {B : ℝ} (h₀ : X 0 ≤ B * R 0)
    (hStep : ∀ j, X (j + 1) ≤ q * X j + B * q ^ (2 * j) * R j) :
    ∀ j, X j ≤ B * (q ^ j * R 0 +
      ∑ k ∈ Finset.range j, q ^ (j - 1 - k) * q ^ (2 * k) * R k) := by
  intro j
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    have hpow (k : ℕ) (hk : k ∈ Finset.range j) :
        q * q ^ (j - 1 - k) = q ^ (j - k) := by
      have hk' := Finset.mem_range.mp hk
      rw [← pow_succ', show j - 1 - k + 1 = j - k by omega]
    have hCarry : q * (∑ k ∈ Finset.range j, q ^ (j - 1 - k) * q ^ (2 * k) * R k) =
        ∑ k ∈ Finset.range j, q ^ (j - k) * q ^ (2 * k) * R k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [← mul_assoc, ← mul_assoc, hpow k hk]
    refine (hStep j).trans ((add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl).trans_eq ?_)
    rw [Nat.succ_sub_one, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, pow_succ']
    linear_combination B * hCarry

/-- The carried scale contributions and the current-shell merger give
the resolved sum used by the bulk response. In the physical application
q is the decay per shell and R k is the connecting exponential at scale k. -/
theorem sourceRGTwoSourceMerger_readout_le_of_step
    {q B J : ℝ} (hq : 0 < q) (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (X R Y : ℕ → ℝ) (hR : ∀ k, 0 ≤ R k)
    (h₀ : X 0 ≤ B * R 0)
    (hStep : ∀ j, X (j + 1) ≤ q * X j + B * q ^ (2 * j) * R j)
    (hY : ∀ j, Y j ≤ J * X j + B * q ^ (2 * j) * R j) :
    ∀ j, Y j ≤ (J * (B + B / q) + B) *
      ∑ k ∈ Finset.range (j + 1), q ^ (j - k) * q ^ (2 * k) * R k := by
  intro j
  let row (k : ℕ) := q ^ (j - k) * q ^ (2 * k) * R k
  let S := ∑ k ∈ Finset.range (j + 1), row k
  have hrow (k : ℕ) : 0 ≤ row k := by
    unfold row
    exact mul_nonneg (by positivity) (hR k)
  have hS (k : ℕ) (hk : k < j + 1) : row k ≤ S :=
    Finset.single_le_sum (fun i _ => hrow i) (Finset.mem_range.mpr hk)
  have hTail : (∑ k ∈ Finset.range j, q ^ (j - 1 - k) * q ^ (2 * k) * R k) ≤ S / q := by
    apply (le_div_iff₀ hq).mpr
    rw [mul_comm, Finset.mul_sum]
    refine (Finset.sum_congr rfl (g := row) (fun k hk => ?_)).le.trans ?_
    · have hk' := Finset.mem_range.mp hk
      unfold row
      rw [← mul_assoc, ← mul_assoc, ← pow_succ', show j - 1 - k + 1 = j - k by omega]
    · exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (Nat.le_succ j)) (fun k _ _ => hrow k)
  have hStart : q ^ j * R 0 ≤ S := by simpa [row] using hS 0 (by omega)
  have hNow : q ^ (2 * j) * R j ≤ S := by simpa [row] using hS j (by omega)
  have hX := sourceRGTwoSourceMerger_carry_le_of_step hq.le X R h₀ hStep j
  calc
    Y j ≤ J * (B * (q ^ j * R 0 +
        ∑ k ∈ Finset.range j, q ^ (j - 1 - k) * q ^ (2 * k) * R k)) +
          B * q ^ (2 * j) * R j :=
      (hY j).trans (add_le_add (mul_le_mul_of_nonneg_left hX hJ) le_rfl)
    _ ≤ J * (B * (S + S / q)) + B * S := by
      apply add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (add_le_add hStart hTail) hB) hJ)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hNow hB
    _ = _ := by change _ = (J * (B + B / q) + B) * S; ring

end TiltedIsing.Impl.RG

end
