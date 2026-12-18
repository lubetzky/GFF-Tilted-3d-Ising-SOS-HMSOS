-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneInputTupleMajorant
import Mathlib.Tactic

/-! # Degree reserve for period-independent receiving-word prices -/

public section

open Filter
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A bound on the entire labelled slice at the enlarged degree weight pays
for a price at the smaller weight that is summable over the same labels.
A common period tail for the slice bound gives a common tail for the word prices. -/
theorem selectedReceivingWord_prices_of_reservedSlices
    (e : ℝ → PlaneInputIndex → ℝ≥0∞) (v : PlaneInputIndex → ℝ≥0∞)
    (U : ℕ → ℝ≥0∞)
    (hVzero : ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
      2 < m → v ⟨f,m,β,c⟩ = 0)
    (hTzero : ∀ L f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
      2 < m → e L ⟨f,m,β,c⟩ = 0)
    (hV : ∀ f m : ℕ, m ≤ 2 →
      (2 : ℝ≥0∞)^f *
        (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞) *
        (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), v ⟨f,m,z⟩) ≤ U m)
    (hT : ∀ᶠ L in atTop, ∀ f m : ℕ, m ≤ 2 →
      (2 : ℝ≥0∞)^f *
        (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞) *
        (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), e L ⟨f,m,z⟩) ≤ U m) :
    let M (f m : ℕ) := if m ≤ 2 then
      ((2 : ℝ≥0∞)⁻¹ ^ f * U m) /
        (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞)
      else 0
    (∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
      v ⟨f,m,β,c⟩ ≤ M f m) ∧
    (∀ᶠ L in atTop, ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
      e L ⟨f,m,β,c⟩ ≤ M f m) := by
  intro M
  have applySlice (a : PlaneInputIndex → ℝ≥0∞)
      (hzero : ∀ f m (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3),
        2 < m → a ⟨f,m,β,c⟩ = 0)
      (hwide : ∀ f m : ℕ, m ≤ 2 →
        (2 : ℝ≥0∞)^f *
          (Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) : ℝ≥0∞) *
          (∑' z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3), a ⟨f,m,z⟩) ≤ U m)
      (f m : ℕ) (β : Fin f → SelectedPlaneLeg) (c : Fin m → Fin 3) :
      a ⟨f,m,β,c⟩ ≤ M f m := by
    by_cases hm : m ≤ 2
    · let N : ℝ≥0∞ := Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3))
      have hN : N ≠ 0 := by
        dsimp only [N]
        exact_mod_cast (Fintype.card_pos_iff.mpr
          ⟨(β, c)⟩ : 0 < Fintype.card ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3))).ne'
      have hNtop : N ≠ ⊤ := ENNReal.natCast_ne_top _
      have h2 : (2 : ℝ≥0∞)^f ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2top : (2 : ℝ≥0∞)^f ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
      have h := mul_le_mul' (le_rfl (a := ((2 : ℝ≥0∞)^f)⁻¹)) (hwide f m hm)
      rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel h2 h2top, one_mul] at h
      change N * _ ≤ _ at h
      simp only [M, ite_eq_left hm]
      apply (ENNReal.le_div_iff_mul_le (.inl hN) (.inl hNtop)).2
      rw [mul_comm, ← ENNReal.inv_pow]
      exact (mul_le_mul' le_rfl
        (ENNReal.le_tsum (f := fun z => a ⟨f,m,z⟩) (β,c))).trans h
    · simp [M, hm, hzero f m β c (Nat.lt_of_not_ge hm)]
  refine ⟨applySlice v hVzero hV, ?_⟩
  filter_upwards [hT] with L hL
  exact applySlice (e L) (hTzero L) hL

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
