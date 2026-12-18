-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeDeltaMinor
public import TiltedIsing.Impl.RG.ForestFormulaPositivity
import Mathlib.Tactic

/-! # The mixed plane/quotient delta determinant under forest interpolation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix MeasureTheory
open scoped Interval

private theorem norm_det_of_columnwise_intervalMean
    {n : ℕ} (F : Fin n → Fin n → ℝ → ℂ)
    (hF : ∀ i j, IntervalIntegrable (F i j) volume 0 1)
    (hdet : ∀ t : Fin n → ℝ, ‖(Matrix.of fun i j => F i j (t j)).det‖ ≤ 1) :
    ‖(Matrix.of fun i j => ∫ t in (0 : ℝ)..1, F i j t).det‖ ≤ 1 := by
  classical
  cases n with
  | zero => simp
  | succ n =>
    let M (s : Finset (Fin (n+1))) (t : Fin (n+1) → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
      Matrix.of fun i j => if j ∈ s then ∫ u in (0 : ℝ)..1, F i j u else F i j (t j)
    have hs (s : Finset (Fin (n+1))) : ∀ t, ‖(M s t).det‖ ≤ 1 := by
      induction s using Finset.induction_on with
      | empty =>
        intro t
        simpa only [M, Finset.notMem_empty, ite_false] using hdet t
      | @insert j s hjs ih =>
        intro t
        let N (u : ℝ) := M s (Function.update t j u)
        have hminor (u : ℝ) (i : Fin (n+1)) :
            (N u).submatrix i.succAbove j.succAbove = (M (insert j s) t).submatrix i.succAbove j.succAbove := by
          ext a b
          have hb := Fin.succAbove_ne j b
          simp [N, M, hb, Ne.symm hb]
        have hentry (u : ℝ) (i : Fin (n+1)) : N u i j = F i j u := by
          simp [N,M,hjs]
        have haveMean (i : Fin (n+1)) : M (insert j s) t i j = ∫ u in (0 : ℝ)..1, F i j u := by
          simp [M]
        have he : (∫ u in (0 : ℝ)..1, (N u).det) = (M (insert j s) t).det := by
          have hl (u : ℝ) : (N u).det =
              ∑ i : Fin (n+1), (((-1 : ℂ) ^ (i+j : ℕ)) *
                  ((M (insert j s) t).submatrix i.succAbove j.succAbove).det) * F i j u := by
            rw [det_succ_column (N u) j]
            apply Finset.sum_congr rfl
            intro i _
            rw [hentry, hminor]
            ring
          simp_rw [hl]
          rw [intervalIntegral.integral_finset_sum]
          · rw [det_succ_column (M (insert j s) t) j]
            apply Finset.sum_congr rfl
            intro i _
            rw [intervalIntegral.integral_const_mul, haveMean]
            ring
          · intro i _
            exact (hF i j).const_mul _
        rw [← he]
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1) (C := 1) (f := fun u => (N u).det)
          (fun u _ => ih (Function.update t j u))
    simpa only [M, Finset.mem_univ, ite_true] using hs Finset.univ (fun _ => 0)

/-- The delta kernels of the principal and quotient spaces have no
degree loss in the hard mixed determinant, even when the rows of one
quotient class have distinct lifts. A separate threshold is integrated
for each column. Within one chosen space the resulting incidence
sets are laminar, so the determinant bound survives the integration. -/
theorem vacuumFirstChange_forestDeltaMix_det_le
    {V X Y : Type*} [DecidableEq X] [DecidableEq Y] {n : ℕ} (g : SimpleGraph V) (h : Sym2 V → ℝ)
    (b w : Fin n → V) (x z : Fin n → X) (π : X → Y) (keep : Fin n → Bool) :
    let same (i j : Fin n) := if keep j then decide (x i = z j) else decide (π (x i) = π (z j))
    ‖(Matrix.of fun i j => if same i j then (forestInterpolation g h (b i) (w j) : ℂ) else 0).det‖ ≤ 1 := by
  classical
  intro same
  let F (i j : Fin n) (t : ℝ) :=
    if same i j then (forestThresholdMatrix g h t (b i) (w j) : ℂ) else 0
  have hF (i j : Fin n) : IntervalIntegrable (F i j) volume 0 1 := by
    by_cases hmatch : same i j
    · have h := forestThresholdMatrix_intervalIntegrable g h (b i) (w j)
      rw [show F i j = (fun t => (forestThresholdMatrix g ‹Sym2 V → ℝ› t (b i) (w j) : ℂ))
          from funext (fun t => ite_eq_left hmatch)]
      exact ⟨h.1.ofReal,h.2.ofReal⟩
    · simp [F,hmatch]
  have hMean (i j : Fin n) : (∫ t in (0 : ℝ)..1, F i j t) =
      if same i j then (forestInterpolation g h (b i) (w j) : ℂ) else 0 := by
    by_cases hmatch : same i j
    · simp only [F, ite_eq_left hmatch, forestInterpolation, intervalIntegral.integral_ofReal]
    · simp [F,hmatch]
  rw [show (Matrix.of fun i j => if same i j then (forestInterpolation g h (b i) (w j) : ℂ) else 0) =
      (Matrix.of fun i j => ∫ t in (0 : ℝ)..1, F i j t) by ext i j; exact (hMean i j).symm]
  apply norm_det_of_columnwise_intervalMean F hF
  intro t
  let J (j : Fin n) := Finset.univ.filter fun i =>
    same i j ∧ (forestThresholdGraph g h (t j)).Reachable (b i) (w j)
  have hsame (i i' j k : Fin n) (hjk : keep j = keep k) (hj : same i j) (hk : same i k) :
      same i' j ↔ same i' k := by
    dsimp only [same] at *
    rw [hjk] at hj ⊢
    cases h : keep k <;> simp only [h, Bool.false_eq_true, ite_false, ite_true, decide_eq_true_eq] at hj hk ⊢
    · rw [← hj, ← hk]
    · rw [← hj, ← hk]
  have hJ (j k i : Fin n) (hjk : keep j = keep k) (hj : i ∈ J j) (hk : i ∈ J k) :
      J j ⊆ J k ∨ J k ⊆ J j := by
    have hj' := (Finset.mem_filter.mp hj).2
    have hk' := (Finset.mem_filter.mp hk).2
    rcases le_total (t k) (t j) with hle | hle
    · left
      intro i' hi'
      have hi'' := (Finset.mem_filter.mp hi').2
      have leG := forestThresholdGraph_antitone g h hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsame i i' j k hjk hj'.1 hk'.1).mp hi''.1,
        (hi''.2.mono leG).trans ((hj'.2.mono leG).symm.trans hk'.2)⟩
    · right
      intro i' hi'
      have hi'' := (Finset.mem_filter.mp hi').2
      have leG := forestThresholdGraph_antitone g h hle
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsame i i' j k hjk hj'.1 hk'.1).mpr hi''.1,
        (hi''.2.mono leG).trans ((hk'.2.mono leG).symm.trans hj'.2)⟩
  have hEq : (Matrix.of fun i j => F i j (t j)) =
      (Matrix.of fun i j => if i ∈ J j then 1 else 0) := by
    ext i j
    by_cases hmatch : same i j <;> by_cases hreach : (forestThresholdGraph g h (t j)).Reachable (b i) (w j) <;>
      simp [F,J,hmatch,hreach,forestThresholdMatrix]
  rw [hEq]
  exact vacuumFirstChange_laminarColumnMix_det_le keep J hJ

end TiltedIsing.Impl.RG.Packet3

