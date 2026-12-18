-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
import Mathlib.Tactic

/-! # The factoring lemma: the prepared step and root depend on tame directions only through
their low-mode even projection 

The substitution kills every monomial containing a `ξ`-leg (`staged_substitute_basis_eq_zero`),
so `substitute (shell (a + y)) = substitute (shell (a + P y))` for `y ∈ PreparedTame`
(`staged_subst_add`). Hence `Φ_j (a + y) = Φ_j (a + P y)` (`staged_step_factors`) and the prepared
root likewise (`staged_root_factors`): every derivative `Dⁿ Φ_j(a₀)[y]`, `Dⁿ R_j(a₀)[y]` with tame
arguments depends only on the `P y_i`. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

theorem staged_substitute_basis_eq_zero {m : ℕ} (S : Finset (Fin (4 * m))) (i : Fin (4 * m))
    (hi : i ∈ S) (hξ : ¬ InPhiBlock i) : substitute (basis m S) = 0 := by
  rw [TiltedIsing.Impl.RG.Weak51.FiniteWindow.basis_eq_ιMulti S]
  change ExteriorAlgebra.map shiftGen _ = 0
  rw [ExteriorAlgebra.map_apply_ιMulti]
  obtain ⟨k, hk⟩ : ∃ k, S.orderEmbOfFin rfl k = i := by
    have : i ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  apply (ExteriorAlgebra.ιMulti ℂ S.card).map_coord_zero k
  simp only [Function.comp_apply, hk]
  rw [← Pi.basisFun_apply ℂ (Fin (4 * m)) i, shiftGen, Module.Basis.constr_basis,
    dif_neg (show ¬ (i.val < 2 * m) from hξ)]

theorem staged_substitute_shell_proj (w : Window) (y : PreparedCoords w)
    (hy : y ∈ PreparedTame w) :
    substitute (packet9ShellOfCoordinates y) =
      substitute (packet9ShellOfCoordinates (stagedLowModeProjection w y)) := by
  classical
  have hy' : ∀ S, (S = ∅ ∨ ¬ Even S.card) → y S = 0 := hy
  rw [packet9ShellOfCoordinates_eq_sum, packet9ShellOfCoordinates_eq_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [stagedLowModeProjection_apply]
  by_cases hm : stagedLowModeMask w S
  · rw [if_pos hm]
  · rw [if_neg hm, zero_smul, map_zero, map_smul]
    by_cases hS : S = ∅ ∨ ¬ Even S.card
    · rw [hy' S hS, zero_smul]
    · have hS1 : S ≠ ∅ := fun h => hS (Or.inl h)
      have hS2 : Even S.card := by
        by_contra h
        exact hS (Or.inr h)
      obtain ⟨i, hi, hξ⟩ : ∃ i ∈ S, ¬ InPhiBlock i := by
        by_contra hc
        push_neg at hc
        exact hm ⟨Finset.nonempty_iff_ne_empty.2 hS1, hc, hS2⟩
      rw [staged_substitute_basis_eq_zero S i hi hξ, smul_zero]

theorem staged_shell_add (w : Window) (a y : PreparedCoords w) :
    packet9ShellOfCoordinates (a + y) =
      packet9ShellOfCoordinates a + packet9ShellOfCoordinates y := by
  rw [packet9ShellOfCoordinates_eq_sum, packet9ShellOfCoordinates_eq_sum,
    packet9ShellOfCoordinates_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Pi.add_apply, add_smul]

theorem staged_subst_add (w : Window) (a y : PreparedCoords w) (hy : y ∈ PreparedTame w) :
    substitute (packet9ShellOfCoordinates (a + y)) =
      substitute (packet9ShellOfCoordinates (a + stagedLowModeProjection w y)) := by
  rw [staged_shell_add, staged_shell_add, map_add, map_add,
    staged_substitute_shell_proj w y hy]

theorem staged_step_factors (w : Window) (g : ℝ) (j : ℕ) (a y : PreparedCoords w)
    (hy : y ∈ PreparedTame w) :
    packet9PreparedStep w g j (a + y) =
      packet9PreparedStep w g j (a + stagedLowModeProjection w y) := by
  unfold packet9PreparedStep TiltedIsing.Impl.RG.Weak51.FiniteWindow.integrate
  dsimp only
  rw [staged_subst_add w a y hy]

theorem staged_root_factors (w : Window) (g : ℝ) (j : ℕ) (a₀ a y : PreparedCoords w)
    (hy : y ∈ PreparedTame w) :
    packet9PreparedShellRoot w g j a₀ (a + y) =
      packet9PreparedShellRoot w g j a₀ (a + stagedLowModeProjection w y) := by
  classical
  have hc (b : PreparedCoords w) : scalarPart (packet9ShellOfCoordinates b) = b ∅ := by
    simp [scalarPart, packet9ShellOfCoordinates, Module.Basis.coord_apply]
  have hy0 : y ∅ = 0 := (hy : ∀ S, (S = ∅ ∨ ¬ Even S.card) → y S = 0) ∅ (Or.inl rfl)
  have hp0 : stagedLowModeProjection w y ∅ = 0 := by
    rw [stagedLowModeProjection_apply, if_neg (fun h => Finset.not_nonempty_empty h.1)]
  unfold packet9PreparedShellRoot TiltedIsing.Impl.RG.Weak51.FiniteWindow.integrate
  dsimp only
  rw [staged_subst_add w a y hy, hc, hc, Pi.add_apply, Pi.add_apply, hy0, hp0]


end TiltedIsing.Impl.RG.Weak51.FiniteWindow
