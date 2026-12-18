-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import all TiltedIsing.Impl.Reference.GMT17PrintedPlacementMassBound
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementSummation
import Mathlib.Tactic

/-! # D4 majorant after resolving the slots of a prepared child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The absolute mass of a finite word polynomial after all point
supports of its individual fields have been resolved. -/
@[expose] noncomputable def TreeWords.pointMass (F : TreeWords) : ℝ :=
  (F.map fun M => ‖M.2.weight‖ * ∏ i, fieldMass (M.2.field i)).sum

private theorem TreeWords.pointMass_nonneg (F : TreeWords) : 0 ≤ F.pointMass := by
  unfold TreeWords.pointMass
  apply List.sum_nonneg
  intro v hv
  obtain ⟨M, _, rfl⟩ := List.mem_map.mp hv
  exact mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => fieldMass_nonneg _)

/-- Spend the fixed valence cap in the stronger D4 moment. This bounds
the sum of the resolved stencil coefficients before any parent-line
position sum is taken. -/
theorem PlacedWordControl.summable_pointMass_of_inverse_fourth {P : Type}
    {w : P → ℝ} {F : Position → P → TreeWords} {N : ℕ}
    (h : PlacedWordControl w F N) (hw : Summable (fun p => ((w p) ^ 4)⁻¹))
    (x : Position) : Summable (fun p => (F x p).pointMass) := by
  obtain ⟨K, hK, hF⟩ := h.fields
  obtain ⟨C, hC, hM⟩ := h.moments (2 * N + 4)
  have hK₀ := zero_le_one.trans hK
  apply (hw.mul_left (K ^ (2 * N) * C)).of_nonneg_of_le
    (fun p => (F x p).pointMass_nonneg)
  intro p
  have hp := h.weight_ge_one p
  have hw₀ := zero_lt_one.trans_le hp
  have hKw := one_le_mul_of_one_le_of_one_le hK hp
  let Q := F x p
  have hmass : Q.pointMass ≤ Q.weightMass * (K * w p) ^ (2 * N) := by
    unfold TreeWords.pointMass TreeWords.weightMass
    rw [← List.sum_map_mul_right]
    apply list_sum_map_le
    intro M hm
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∏ _i : Fin (2 * (M.1 + 1)), K * w p :=
        Finset.prod_le_prod₀ (fun i _ => fieldMass_nonneg _) (fun i _ => (hF x p M hm i).2)
      _ = (K * w p) ^ (2 * (M.1 + 1)) := by simp
      _ ≤ _ := pow_le_pow_right₀ hKw (Nat.mul_le_mul_left _ (h.valence x p M hm))
  change Q.pointMass ≤ (K ^ (2 * N) * C) * ((w p) ^ 4)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hw₀ _)).2
  calc
    _ ≤ (Q.weightMass * (K * w p) ^ (2 * N)) * w p ^ 4 :=
      mul_le_mul_of_nonneg_right hmass (pow_nonneg hw₀.le _)
    _ = K ^ (2 * N) * (Q.weightMass * (w p) ^ (2 * N + 4)) := by
      simp only [mul_pow, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM x p) (pow_nonneg hK₀ _)

/-- The actual prepared inherited words have summable point mass at
each fixed tree and anchor. No additional condition is imposed on
the spatial moments of the remainders. -/
theorem ShellTree.preparedPointMass_summable (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (z : ℝ) (x : Position) :
    Summable (fun p : τ.Positions j =>
      TreeWords.pointMass ((τ.words a j s x p).flatMap (prepareWord z))) :=
  ((τ.words_placedWordControl a j s hZ hD).prepare z).summable_pointMass_of_inverse_fourth
    (τ.summable_placementWeight_inv_pow j) x

end TiltedIsing.Impl.Reference.GMT17Printed
