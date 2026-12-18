-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Weighted spatial exhaustion of Neumann powers -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Matrix Topology

/-- Iterated application of the signed plane insertion to a receiving test. -/
@[expose] noncomputable def physicalT3PlanePowers {X : Type*}
    (A : X → X → ℂ) (v : X → ℂ) : ℕ → X → ℂ
  | 0 => v
  | n + 1 => fun x => ∑' y, A x y * physicalT3PlanePowers A v n y

/-- A weighted row bound controls the powers on the plane and on every section
with the same weight at the start. For each fixed power, exhausting the section
recovers the signed plane power. -/
theorem physicalT3_weightedPowers_of_rowMass
    {X : Type*} [DecidableEq X] {ι : Type*} {L : Filter ι}
    (W : ι → Finset X) (hW : ∀ x, ∀ᶠ t in L, x ∈ W t)
    (A : X → X → ℂ) (v : X → ℂ) (w : X → ℝ) {q B : ℝ}
    (hq : 0 ≤ q) (hB : 0 ≤ B) (hw : ∀ x, 0 ≤ w x)
    (hv : ∀ x, ‖v x‖ ≤ B * w x)
    (hA : ∀ x, Summable (fun y => ‖A x y‖ * w y))
    (hm : ∀ x, (∑' y, ‖A x y‖ * w y) ≤ q * w x) :
    let M (t : ι) : Matrix (W t) (W t) ℂ := fun x y => A x.val y.val
    let f (n : ℕ) (t : ι) (x : X) :=
      if hx : x ∈ W t then (M t ^ n *ᵥ (fun y : W t => v y.val)) ⟨x,hx⟩ else 0
    (∀ n x, ‖physicalT3PlanePowers A v n x‖ ≤ (B * q^n) * w x) ∧
    (∀ n t x, ‖f n t x‖ ≤ (B * q^n) * w x) ∧
    (∀ n x, Tendsto (fun t => f n t x) L (𝓝 (physicalT3PlanePowers A v n x))) := by
  intro M f
  have hzero (t : ι) (x : X) : f 0 t x = if x ∈ W t then v x else 0 := by
    simp only [f, pow_zero, Matrix.one_mulVec]
    split_ifs <;> rfl
  have hsucc (n : ℕ) (t : ι) (x : X) :
      f (n+1) t x = if x ∈ W t then ∑ y ∈ W t, A x y * f n t y else 0 := by
    by_cases hx : x ∈ W t
    · simp only [f, dite_eq_left hx, ite_eq_left hx, pow_succ', ← Matrix.mulVec_mulVec]
      rw [Matrix.mulVec, dotProduct, ← Finset.sum_coe_sort (W t) (fun y => A x y * f n t y)]
      apply Finset.sum_congr rfl
      intro y _
      have hy : f n t y.val = (M t ^ n *ᵥ (fun z : W t => v z.val)) y :=
        dite_eq_left y.property
      exact congrArg (A x y.val * ·) hy.symm
    · simp [f, hx]
  have hstep (n : ℕ) (x y : X) {z : ℂ} (hz : ‖z‖ ≤ (B * q^n) * w y) :
      ‖A x y * z‖ ≤ (B * q^n) * (‖A x y‖ * w y) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (by ring)
  have hsum (n : ℕ) (x : X) :
      (∑' y, (B * q^n) * (‖A x y‖ * w y)) ≤ (B * q^(n+1)) * w x := by
    rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (hm x) (by positivity)).trans_eq (by rw [pow_succ]; ring)
  have hplane : ∀ n x, ‖physicalT3PlanePowers A v n x‖ ≤ (B * q^n) * w x := by
    intro n
    induction n with
    | zero => simpa [physicalT3PlanePowers] using hv
    | succ n ih =>
      intro x
      simp only [physicalT3PlanePowers]
      have hs := (hA x).mul_left (B * q^n)
      have hf : Summable (fun y => ‖A x y * physicalT3PlanePowers A v n y‖) :=
        hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun y => hstep n x y (ih y))
      exact (norm_tsum_le_tsum_norm hf).trans
        ((hf.tsum_le_tsum (fun y => hstep n x y (ih y)) hs).trans (hsum n x))
  have hsection : ∀ n t x, ‖f n t x‖ ≤ (B * q^n) * w x := by
    intro n
    induction n with
    | zero =>
      intro t x
      rw [hzero, pow_zero, mul_one]
      split_ifs
      · exact hv x
      · simp only [norm_zero]
        exact mul_nonneg (by positivity) (hw x)
    | succ n ih =>
      intro t x
      rw [hsucc]
      split_ifs
      · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun y _ =>
          hstep n x y (ih t y)).trans ?_)
        exact (((hA x).mul_left (B * q^n)).sum_le_tsum _
          (fun y _ => mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (hw y)))).trans
          (hsum n x)
      · simp only [norm_zero]
        exact mul_nonneg (by positivity) (hw x)
  refine ⟨hplane, hsection, ?_⟩
  intro n
  induction n with
  | zero =>
    intro x
    change Tendsto (fun t => f 0 t x) L (𝓝 (v x))
    apply tendsto_const_nhds.congr'
    filter_upwards [hW x] with t hx
    rw [hzero, ite_eq_left hx]
  | succ n ih =>
    intro x
    let term (t : ι) (y : X) := if y ∈ W t then A x y * f n t y else 0
    have hlim (y : X) :
        Tendsto (fun t => term t y) L (𝓝 (A x y * physicalT3PlanePowers A v n y)) :=
      ((ih y).const_mul _).congr' ((hW y).mono fun _ hy => (ite_eq_left hy).symm)
    have hbound (t : ι) (y : X) :
        ‖term t y‖ ≤ (B * q^n) * (‖A x y‖ * w y) := by
      unfold term
      split_ifs
      · exact hstep n x y (hsection n t y)
      · simp only [norm_zero]
        exact mul_nonneg (by positivity) (mul_nonneg (norm_nonneg _) (hw y))
    apply (tendsto_tsum_of_dominated_convergence ((hA x).mul_left (B * q^n)) hlim
      (Eventually.of_forall hbound)).congr'
    filter_upwards [hW x] with t hx
    rw [hsucc, ite_eq_left hx, tsum_eq_sum (s := W t) (fun y hy => ite_eq_right hy)]
    exact Finset.sum_congr rfl fun y hy => ite_eq_left hy

end TiltedIsing.Impl.RG.Packet3
