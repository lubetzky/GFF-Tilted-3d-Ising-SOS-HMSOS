-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedWordMain
import Mathlib.Tactic

/-! # The scalar part of the free step of a term is volume free 

With plain localized words (no Haar restoration, no translation factor) the scalar coordinate
`F_j(value t)_∅ = c ∫ coord_∅ (F_j (J_1(y_1) ∧ ⋯ ∧ J_f(y_f))) dK(y)` of the free step of a term is
bounded by `‖c‖ (A s)^{f/2} (2 s)^{|α|} ‖K‖_TV`, uniformly in the window (`A = 768/π²`): for `f = 2`
the Gaussian average of a kernel is at most `A s ‖K‖`, the order-one root of the vacuum. Contrast, counterexample 2: with restored words the same quantity carried the volume factor
`T²`. -/

@[expose] public section

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

theorem coord_empty_stagedWedgeOn (w : Window) {f : ℕ} (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (ℝ × ℝ)) (s : Finset (Fin f)) (y : Fin f → ℝ × ℝ) :
    (basis _).coord ∅ (stagedWedgeOn w β dirs s y) = if s.card = f then 1 else 0 := by
  classical
  have hcc : sᶜ.card = f - s.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hsle : s.card ≤ f := by simpa using Finset.card_le_univ s
  by_cases hs : s.card = f
  · rw [if_pos hs]
    have hc0 : sᶜ.card = 0 := by rw [hcc, hs]; simp
    unfold stagedWedgeOn stagedWedge
    rw [ιMulti_of_card_eq_zero hc0, ← basis_empty, coord_basis]
    simp
  · rw [if_neg hs]
    unfold stagedWedgeOn stagedWedge
    exact coord_ιMulti_gen_eq_zero_of_card_ne _ ∅ (by
      rw [Finset.card_empty, hcc]
      omega)

/-- **The scalar coordinate of the free step of a wedge of jets** (PROVEN, premise `‖z‖ ≤ 1/2`):
it is bounded by `(A s)^{f/2} (2 s)^{|α|}`, uniformly in the positions. -/
theorem norm_coord_empty_free_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (t : StagedTerm w) (y : Fin t.f → ℝ × ℝ) :
    ‖(basis _).coord ∅ (partialWick (stagedShellCov w j z)
        (substitute (stagedWedge w t.β t.rdirs y)))‖ ≤
      (stagedCovConst * stagedScale j) ^ (t.f / 2) *
        (2 * stagedScale j) ^ ∑ l, (t.dirs l).length := by
  classical
  obtain ⟨ε, -, hε⟩ := partialWick_substitute_stagedJets w j z t.β t.rdirs
  have h2 : partialWick (stagedShellCov w j z) (substitute (stagedWedge w t.β t.rdirs y)) =
      ∑ s : Finset (Fin t.f), ε s •
        (stagedTheta w j z t.β t.rdirs s y • stagedWedgeOn w t.β t.rdirs s y) := hε y
  have hcoord : ∀ s : Finset (Fin t.f), (basis _).coord ∅ (ε s •
      (stagedTheta w j z t.β t.rdirs s y • stagedWedgeOn w t.β t.rdirs s y)) =
      ((ε s : ℤ) : ℂ) * (stagedTheta w j z t.β t.rdirs s y *
        (if s.card = t.f then 1 else 0)) := by
    intro s
    rw [Units.smul_def, map_zsmul, map_smul, smul_eq_mul, zsmul_eq_mul,
      coord_empty_stagedWedgeOn]
  rw [h2, map_sum]
  simp_rw [hcoord]
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin t.f))]
  · simp only [Finset.card_univ, Fintype.card_fin, if_true, mul_one, norm_mul,
      norm_intCast_units, one_mul]
    by_cases hbal : StagedBalanced t.β (Finset.univ : Finset (Fin t.f))
    · have h := norm_stagedTheta_le w j hz t Finset.univ hbal y
      simpa only [Finset.card_univ, Fintype.card_fin] using h
    · rw [stagedTheta_eq_zero_of_not_balanced w j hz t _ hbal y, norm_zero]
      have := stagedCovConst_pos
      have := stagedScale_pos j
      positivity
  · intro s _ hs
    have : s.card ≠ t.f := fun h => hs (Finset.eq_univ_of_card s (by simpa using h))
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The scalar part of the free step of a term is volume free** (PROVEN, premise `‖z‖ ≤ 1/2`):
`‖F_j(value t)_∅‖ ≤ ‖c‖ (A s)^{f/2} (2 s)^{|α|} ‖K‖_TV`, `A = 768/π²` absolute; for `f = 2` and no
derivatives, `A s ‖K‖_TV`. -/
theorem stagedFreeStep_value_scalar_le (w : Window) (j : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (t : StagedTerm w) :
    ‖stagedFreeStep w j z t.value ∅‖ₑ ≤ ‖t.coeff‖ₑ *
      (ENNReal.ofReal ((stagedCovConst * stagedScale j) ^ (t.f / 2) *
        (2 * stagedScale j) ^ ∑ l, (t.dirs l).length) * t.kernel.variation Set.univ) := by
  have := t.finite_variation
  rw [stagedFreeStep_value_coord, enorm_mul]
  refine mul_le_mul' le_rfl ?_
  have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
    (μ := t.kernel) (B := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun y : Pos t.f 0 => (basis _).coord ∅ (partialWick (stagedShellCov w j z)
      (substitute (stagedWedge w t.β t.rdirs (fun l => y (Sum.inl l))))))
    (C := ENNReal.ofReal ((stagedCovConst * stagedScale j) ^ (t.f / 2) *
        (2 * stagedScale j) ^ ∑ l, (t.dirs l).length))
    (Filter.Eventually.of_forall fun y => by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_coord_empty_free_le w j hz t _))
  simpa only [ContinuousLinearMap.opENorm_mul, mul_one] using hInt

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
