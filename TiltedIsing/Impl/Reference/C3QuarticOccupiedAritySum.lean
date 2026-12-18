-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedReadout
import TiltedIsing.Impl.Reference.C3WardVacuumAritySum
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Summing branching rows with an ordinary exterior readout -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TwoBlock

/-- The coefficientwise norm is bounded by the factorial-weighted sum
of the occupied cumulant readouts. This is the `hNorm n` estimate used
before the branching arity bound is summed. -/
theorem packet7C3StepLog_enorm_le_of_occupiedRows
    {X : Type} {m : ℕ} (C : Fin m → ℂ) (V : Alg m) (W : X → Alg m)
    (hW : ∀ l : Alg m →ₗ[ℂ] ℂ, HasSum (fun x => l (W x)) (l V))
    (l : Alg m →ₗ[ℂ] ℂ) (n : ℕ) :
    ‖l (stepLogCoefficient C (substitute V) (n+2))‖ₑ ≤
      ∑' x : Fin (n+2) → X,
        ‖packet7C3OccupiedCumulantReadout C (l.comp phiEmbed.toLinearMap)
          (fun i => W (x i))‖ₑ / ((n+2).factorial : ℝ≥0∞) := by
  let R := packet7C3OccupiedCumulantReadout (n := n+2) C
    (l.comp phiEmbed.toLinearMap)
  have hSum := packet7C3StepLog_readout_hasSum_of_occupiedVertices C V W hW (n+2) l
  have hNorm (x : Fin (n+2) → X) :
      ‖(((n+2).factorial : ℂ)⁻¹) * R (fun i => W (x i))‖ₑ =
        ‖R (fun i => W (x i))‖ₑ / ((n+2).factorial : ℝ≥0∞) := by
    rw [enorm_mul, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero (n+2))]
    simp [div_eq_mul_inv, mul_comm, enorm_eq_nnnorm]
  rw [← hSum.tsum_eq]
  simpa only [R, hNorm] using
    (enorm_tsum_le_tsum_enorm (f := fun x : Fin (n+2) → X =>
      (((n+2).factorial : ℂ)⁻¹) * R (fun i => W (x i))))

/-- The occupied vertex bound can be summed over arities for any linear
readout. The two nonbranching coefficients are finite terms and the
branching sum retains the activity factorial (1/n!). -/
theorem packet7C3StepLog_summable_norm_of_occupiedMass
    {X : Type} {m : ℕ} (C : Fin m → ℂ) (V : Alg m) (W : X → Alg m)
    (hW : ∀ l : Alg m →ₗ[ℂ] ℂ, HasSum (fun x => l (W x)) (l V))
    (l : Alg m →ₗ[ℂ] ℂ) (mass : X → ℝ≥0∞) (B η : ℝ≥0∞)
    (hMass : (∑' x, mass x) ≠ ⊤) (hB : B ≠ ⊤) (hη : η ≠ ⊤)
    (hSmall : (∑' x, mass x) * η < 1)
    (hRow : ∀ (n : ℕ) (x : Fin (n+2) → X),
      ‖packet7C3OccupiedCumulantReadout C (l.comp phiEmbed.toLinearMap)
        (fun i => W (x i))‖ₑ ≤
        B * (∏ i, mass (x i)) * (((n.factorial : ℝ≥0∞) / 2^(n+2)) * η^(n+1))) :
    Summable fun n => ‖l (stepLogCoefficient C (substitute V) n)‖ := by
  let A := ∑' x, mass x
  let R (n : ℕ) := packet7C3OccupiedCumulantReadout (n := n+2) C (l.comp phiEmbed.toLinearMap)
  let row (n : ℕ) (x : Fin (n+2) → X) := ‖R n (fun i => W (x i))‖ₑ
  let coeff (n : ℕ) := l (stepLogCoefficient C (substitute V) n)
  have hNorm (n : ℕ) :
      ‖coeff (n+2)‖ₑ ≤ ∑' x, row n x / ((n+2).factorial : ℝ≥0∞) := by
    simpa only [coeff, row, R] using
      packet7C3StepLog_enorm_le_of_occupiedRows C V W hW l n
  have hTail : (∑' n : ℕ, ‖coeff (n+2)‖ₑ) ≤ B * A^2 * η * (1-A*η)⁻¹ :=
    (ENNReal.tsum_le_tsum hNorm).trans (packet7C3WardVacuum_branchingAritySum_le mass B η row hRow)
  have hReserve : 0 < 1 - A * η := tsub_pos_of_lt hSmall
  apply (summable_nat_add_iff 2).mp
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  exact ne_of_lt (hTail.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hB.lt_top (ENNReal.pow_lt_top hMass.lt_top)) hη.lt_top)
    (ENNReal.inv_lt_top.mpr hReserve)))

/-- The orderwise estimate underlying occupied-log summability. It does not
need the smallness condition: that condition is used only when the resulting
geometric sequence is summed over all branching orders. -/
theorem packet7C3StepLog_coord_enorm_le_of_occupiedMass
    {X : Type} {m : ℕ} (C : Fin m → ℂ) (V : Alg m) (W : X → Alg m)
    (hW : ∀ l : Alg m →ₗ[ℂ] ℂ, HasSum (fun x => l (W x)) (l V))
    (l : Alg m →ₗ[ℂ] ℂ) (mass : X → ℝ≥0∞) (B η : ℝ≥0∞)
    (hRow : ∀ (n : ℕ) (x : Fin (n+2) → X),
      ‖packet7C3OccupiedCumulantReadout C (l.comp phiEmbed.toLinearMap)
        (fun i => W (x i))‖ₑ ≤
        B * (∏ i, mass (x i)) * (((n.factorial : ℝ≥0∞) / 2^(n+2)) * η^(n+1)))
    (n : ℕ) :
    ‖l (stepLogCoefficient C (substitute V) (n+2))‖ₑ ≤
      (B * (∑' x, mass x)^2 * η) * ((∑' x, mass x)*η)^n := by
  let A := ∑' x, mass x
  let R (k : ℕ) := packet7C3OccupiedCumulantReadout (n := k+2) C
    (l.comp phiEmbed.toLinearMap)
  let row (k : ℕ) (x : Fin (k+2) → X) := ‖R k (fun i => W (x i))‖ₑ
  have hNorm (k : ℕ) :
      ‖l (stepLogCoefficient C (substitute V) (k+2))‖ₑ ≤
        ∑' x, row k x / ((k+2).factorial : ℝ≥0∞) := by
    have he (x : Fin (k+2) → X) :
        ‖(((k+2).factorial : ℂ)⁻¹) * R k (fun i => W (x i))‖ₑ =
          row k x / ((k+2).factorial : ℝ≥0∞) := by
      rw [enorm_mul, enorm_inv (by exact_mod_cast Nat.factorial_ne_zero (k+2))]
      simp [row, div_eq_mul_inv, mul_comm, enorm_eq_nnnorm]
    rw [← (packet7C3StepLog_readout_hasSum_of_occupiedVertices C V W hW (k+2) l).tsum_eq]
    simpa only [he] using (enorm_tsum_le_tsum_enorm (f := fun x : Fin (k+2) → X =>
      (((k+2).factorial : ℂ)⁻¹) * R k (fun i => W (x i))))
  have hArity (k : ℕ) :
      (∑' x, row k x / ((k+2).factorial : ℝ≥0∞)) ≤
        (B * A^2 * η) * (A*η)^k := by
    exact packet7C3WardVacuum_branchingArity_le mass B η row
      (fun q x => by simpa only [row, R] using hRow q x) k
  have h := (hNorm n).trans (hArity n)
  simpa only [A] using h

end TiltedIsing.Impl.Reference
