-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceLocalTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressFamily
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # Finite approximation of the prescribed local coordinates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric

/-- On the visited shells, finite support of the source table gives a single
finite set of admissible representatives for all local and ratio coordinates.
Source entries are compared at their prescribed shell growth. -/
theorem Item5PrescribedExpansion.exists_finite_local_cover_of_admissible
    {D : KernelChart} (U : Set (Item5PrescribedExpansion D))
    (E : Finset CoefficientRgEdge) (J : ℕ)
    {κ b ρ Cend Cz Cs c₁ cΓ M δ η d : ℝ}
    (hCs : 0 ≤ Cs) (hd : 0 < d)
    (hU : ∀ X ∈ U, X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hSupport : ∀ X ∈ U, ∀ t ≤ J, ∀ e ∉ E, ∀ v w, X.source t e v w = 0) :
    ∃ T ⊆ U, T.Finite ∧ ∀ X ∈ U, ∃ Y ∈ T, ∀ t ≤ J,
      (‖(X.history t).1 - (Y.history t).1‖ + ‖(X.history t).2 - (Y.history t).2‖ +
        ‖X.outgoing t - Y.outgoing t‖ ≤ d) ∧
      ∀ e v w, ‖X.source t e v w - Y.source t e v w‖ ≤ d * (2 : ℝ) ^ (η * (t : ℝ)) := by
  classical
  let growth (t : ℕ) := (2 : ℝ) ^ (η * (t : ℝ))
  have hg (t : ℕ) : 0 < growth t := Real.rpow_pos_of_pos (by norm_num) _
  let A := Fin (J + 1) → (JetFlowLocalVector × ℂ) × ℂ
  let B := Fin (J + 1) → E → Fin 2 → Fin 2 → ℂ
  let coord (X : Item5PrescribedExpansion D) : A × B :=
    (fun t => (X.history t.val, X.outgoing t.val),
      fun t e v w => X.source t.val e.val v w / (growth t.val : ℂ))
  let R := max (max δ (Cz * δ ^ 2)) Cs
  have hR : 0 ≤ R := hCs.trans (le_max_right _ _)
  have hBound : coord '' U ⊆ closedBall 0 R := by
    rintro _ ⟨X, hX, rfl⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro t
      obtain ⟨h1, h2, h3, _, _⟩ := (hU X hX).2.2.2.2.2.2 _ (Nat.le_of_lt_succ t.isLt)
      change ‖(X.history t.val, X.outgoing t.val)‖ ≤ R
      rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
      exact ⟨⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
        h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩,
        h3.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro t
      apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro e
      apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro v
      apply (pi_norm_le_iff_of_nonneg hR).mpr
      intro w
      have h := (hU X hX).2.2.2.2.2.2 _ (Nat.le_of_lt_succ t.isLt)
      change ‖X.source t.val e.val v w / (growth t.val : ℂ)‖ ≤ R
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hg _).le]
      exact ((div_le_iff₀ (hg _)).mpr (h.2.2.2.1 _ _ _)).trans (le_max_right _ _)
  obtain ⟨S, hS, hFin, hCover⟩ := exists_finite_cover_balls_of_isCompact_closure
    ((isBounded_closedBall.subset hBound).isCompact_closure) (show 0 < d / 3 by positivity)
  letI : Finite S := hFin.to_subtype
  let pick (z : S) : Item5PrescribedExpansion D := (hS z.property).choose
  have hpick (z : S) : pick z ∈ U ∧ coord (pick z) = z.val := (hS z.property).choose_spec
  refine ⟨Set.range pick, ?_, Set.finite_range _, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (hpick z).1
  · intro X hX
    obtain ⟨z, hz, hClose⟩ := Set.mem_iUnion₂.mp (hCover (Set.mem_image_of_mem coord hX))
    let Y := pick ⟨z, hz⟩
    have hY : Y ∈ U := (hpick ⟨z, hz⟩).1
    have hXY : ‖coord X - coord Y‖ ≤ d / 3 := by
      rw [show coord Y = z from (hpick ⟨z, hz⟩).2, ← dist_eq_norm]
      exact hClose.le
    refine ⟨Y, Set.mem_range_self (⟨z, hz⟩ : S), ?_⟩
    intro t ht
    let k : Fin (J + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
    have hhist := (norm_le_pi_norm ((coord X - coord Y).1) k).trans
      ((norm_fst_le (coord X - coord Y)).trans hXY)
    change ‖((X.history t - Y.history t), X.outgoing t - Y.outgoing t)‖ ≤ d / 3 at hhist
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at hhist
    have hlocal : ‖(X.history t).1 - (Y.history t).1‖ ≤ d / 3 := hhist.1.1
    have hratio : ‖(X.history t).2 - (Y.history t).2‖ ≤ d / 3 := hhist.1.2
    have hout : ‖X.outgoing t - Y.outgoing t‖ ≤ d / 3 := hhist.2
    refine ⟨by linarith only [hlocal, hratio, hout], ?_⟩
    intro e v w
    by_cases he : e ∈ E
    · let H := (coord X - coord Y).2
      let q : E := ⟨e, he⟩
      have h := (norm_le_pi_norm (H k q v) w).trans
        ((norm_le_pi_norm (H k q) v).trans ((norm_le_pi_norm (H k) q).trans
          ((norm_le_pi_norm H k).trans ((norm_snd_le (coord X - coord Y)).trans hXY))))
      change ‖X.source t e v w / (growth t : ℂ) - Y.source t e v w / (growth t : ℂ)‖ ≤ d / 3 at h
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (hg t).le] at h
      exact ((div_le_iff₀ (hg t)).mp h).trans (mul_le_mul_of_nonneg_right
        (by linarith only [hd]) (hg t).le)
    · rw [hSupport X hX t ht e he v w, hSupport Y hY t ht e he v w, sub_self, norm_zero]
      exact mul_nonneg hd.le (hg t).le

end TiltedIsing.Impl.RG.Packet3
