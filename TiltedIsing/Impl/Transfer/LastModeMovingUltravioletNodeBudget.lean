-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchDual
import TiltedIsing.Impl.RG.TorusFirstTreesFatPatchBound
import TiltedIsing.Impl.RG.FirstNodeEnvelope
import Mathlib.Tactic

/-! # Chart costs for the regular ultraviolet vacuum bound -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- One chart's coefficient, determinant, and completed fast-slot costs with
the size reserve for the regular vacuum difference (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def lastMode_movingVacuumNodeBudget {n t : ℕ}
    (S : SelectedPatchSupport n t) (coefficient det : ℂ) (c₀ B₀ reserve : ℝ) : ℝ :=
  Real.exp (reserve * n) *
    (‖coefficient / det‖ *
      (Real.sqrt (1 + c₀ ^ 2) ^ n * ∏ l, if S.IsWhiteInterior l then 1 else B₀))

theorem lastMode_movingVacuumNodeBudget_nonneg {n t : ℕ}
    (S : SelectedPatchSupport n t) (coefficient det : ℂ) (c₀ B₀ reserve : ℝ)
    (hB₀ : 0 ≤ B₀) :
    0 ≤ lastMode_movingVacuumNodeBudget S coefficient det c₀ B₀ reserve :=
  mul_nonneg (Real.exp_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
    (Finset.prod_nonneg fun l _ => by split_ifs <;> positivity)))

/-- The entropy determinant pays for the exceptional slots of a fat
chart. The vacuum has zero external occurrence costs. -/
theorem lastMode_movingVacuumNodeBudget_fat_le_of_chart {n t : ℕ}
    (S : SelectedPatchSupport n t) (coefficient det : ℂ) (c₀ B₀ reserve P η ε : ℝ)
    (hB₀ : 1 ≤ B₀) (hcount : (Fintype.card S.dual.Residual : ℝ) ≤ η * (2 * n))
    (hcoeff : ‖coefficient‖ ≤ Real.exp (ε * (2 * n)))
    (hdet : Real.exp ((P - η) * n) ≤ ‖det‖) :
    lastMode_movingVacuumNodeBudget S coefficient det c₀ B₀ reserve ≤
      Real.exp ((-(P - η) / 2 + ε + c₀ ^ 2 / 2 + η * Real.log B₀ + reserve / 2) * (2 * n)) := by
  let E := torusFirstTreesPatchExceptionalSlots S (Equiv.refl (Fin n))
  let B (l : Fin n) := if S.IsWhiteInterior l then (1 : ℝ) else B₀
  have hE (l : Fin n) : l ∈ E ↔ ¬ S.IsWhiteInterior l := by
    change l ∈ Finset.univ.filter (fun j => ¬ S.IsWhiteInterior j) ↔ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hB (l : Fin n) : 1 ≤ B l := by
    by_cases h : S.IsWhiteInterior l <;> simp [B, h, hB₀]
  have hW : 1 ≤ Real.sqrt (1 + c₀ ^ 2) :=
    (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg c₀])
  have hnew : (E.card : ℝ) ≤ η * (2 * n) := by
    rw [torusFirstTreesPatchExceptionalSlots_card]
    exact hcount
  have hnode := firstNode_fat_completed_le_of_costs E (fun _ => 0)
    (fun _ => Real.sqrt (1 + c₀ ^ 2)) (fun _ => 0) B
    P η ε c₀ 0 0 B₀ coefficient det (by norm_num) hB₀
    (fun _ => by simp) (fun l hl => by simp [B, not_not.mp ((hE l).not.mp hl)])
    (fun l hl => by simp [B, (hE l).mp hl]) hnew hcoeff hdet
  simp only [firstNodeCompletedEnvelope, zero_add, max_eq_right hW, max_eq_right (hB _),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_mul, add_zero] at hnode
  calc
    _ ≤ Real.exp (reserve * n) *
        Real.exp ((-(P - η) / 2 + ε + c₀ ^ 2 / 2 + η * Real.log B₀) * (2 * n)) :=
      mul_le_mul_of_nonneg_left (by simpa only [B, norm_div] using hnode) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1 <;> ring

/-- A thin chart with unit determinant uses a fixed bound per fermion
slot. Its coefficient supplies the strong smallness independently of
the exceptional fraction. -/
theorem lastMode_movingVacuumNodeBudget_thin_le_of_chart {n t : ℕ}
    (S : SelectedPatchSupport n t) (coefficient det : ℂ) (c₀ B₀ reserve K ε : ℝ)
    (hB₀ : 1 ≤ B₀) (hK : B₀ ≤ K) (hW : Real.sqrt (1 + c₀ ^ 2) ≤ K)
    (hε : 0 ≤ ε) (hcoeff : ‖coefficient‖ ≤ ε ^ (2 * n)) (hdet : ‖det‖ = 1) :
    lastMode_movingVacuumNodeBudget S coefficient det c₀ B₀ reserve ≤
      Real.exp (reserve * n) * (K * ε) ^ (2 * n) := by
  let B (l : Fin n) := if S.IsWhiteInterior l then (1 : ℝ) else B₀
  have hB (l : Fin n) : 1 ≤ B l := by
    by_cases h : S.IsWhiteInterior l <;> simp [B, h, hB₀]
  have hW₀ : 1 ≤ Real.sqrt (1 + c₀ ^ 2) :=
    (Real.le_sqrt zero_le_one (by positivity)).2 (by nlinarith [sq_nonneg c₀])
  have hK₀ := hB₀.trans hK
  have hnode := firstNode_thin_completed_le_of_costs (n := n) (fun _ => 0)
    (fun _ => Real.sqrt (1 + c₀ ^ 2)) (fun _ => 0) B K ε coefficient hK₀ hε
    (fun _ => by simpa using hW) (fun l => by
      by_cases h : S.IsWhiteInterior l <;> simp [B, h, hK₀, hK]) hcoeff
  simp only [firstNodeCompletedEnvelope, zero_add, max_eq_right hW₀, max_eq_right (hB _),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hnode
  unfold lastMode_movingVacuumNodeBudget
  rw [norm_div, hdet, div_one]
  exact mul_le_mul_of_nonneg_left hnode (Real.exp_nonneg _)

end TiltedIsing.Impl.Transfer
