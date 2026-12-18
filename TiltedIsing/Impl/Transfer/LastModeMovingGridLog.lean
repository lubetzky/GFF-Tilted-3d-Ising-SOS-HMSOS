-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGrid
import TiltedIsing.Impl.Transfer.WitnessLastModeQuadraticLog
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import Mathlib.Tactic

/-! # Removing the two selected values from the quadratic logarithm -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers

/-- The smooth cutoff logarithm subtracted in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
noncomputable def lastModeGridSmoothLog (D : AdaptedInfraredCutoffData)
    (z : ℝ) (j : ℕ) (q : ℝ × ℝ) : ℂ :=
  Complex.log (1 + (z : ℂ) * adaptedInfraredCutoff D j q)

/-- The full quadratic logarithm with its prescribed value at the zero of
the dispersion. Its residual vanishes there, as required by the
(O(|q|)) estimate of the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
noncomputable def lastModeGridQuadraticLog (D : AdaptedInfraredCutoffData)
    (Z z : ℝ) (j : ℕ) (ν : Fin 2) (q : ℝ × ℝ) : ℂ :=
  if q = 0 then lastModeGridSmoothLog D z j q
  else Complex.log (1 + (z : ℂ) * adaptedInfraredCutoff D j q * linearDispersion D.shell ν q /
    (linearDispersion D.shell ν q +
      (localDispersion D.shell ν q - linearDispersion D.shell ν q) / (Z : ℂ)))

/-- The residual is of first order in the displacement on the neighbourhood
where the Taylor correction is small relative to the linear denominator.
This estimate includes the exact zero in the full grid (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastModeGridQuadraticLog_sub_smooth_le (D : AdaptedInfraredCutoffData) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ (Z z : ℝ) (j : ℕ) (ν : Fin 2) (q : ℝ × ℝ),
        0 < Z → |z| ≤ 1 / 4 →
        momentumNorm q ≤ 4 * D.shell.dStar.1 → momentumNorm q ≤ a * Z →
        ‖lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q‖ ≤
          B * |z| * Z⁻¹ * momentumNorm q := by
  obtain ⟨A, hA, hTaylor⟩ := localDispersion_sub_linear_uniform_quadratic D.shell
  obtain ⟨c, hLower⟩ := local_and_linear_dispersion_lower_bound D.shell
  have hc := c.property
  refine ⟨c.1 / (2 * A), 4 * A / c.1, by positivity, by positivity, ?_⟩
  intro Z z j ν q hZ hz hqchart hqsmall
  by_cases hq : q = 0
  · rw [lastModeGridQuadraticLog, ite_eq_left hq, sub_self, norm_zero]
    exact mul_nonneg (by positivity) (momentumNorm_nonneg _)
  let L := linearDispersion D.shell ν q
  let R := localDispersion D.shell ν q - L
  let u := (z : ℂ) * adaptedInfraredCutoff D j q
  let r := R / ((Z : ℂ) * L)
  have hqpos := (norm_pos_iff.mpr hq).trans_le (momentumProductNorm_le q)
  have hL : c.1 * momentumNorm q ≤ ‖L‖ := (hLower ν q hqchart).2
  have hLpos := (mul_pos hc hqpos).trans_le hL
  have hLne := norm_pos_iff.mp hLpos
  have hZne : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  have hu : ‖u‖ ≤ |z| := by
    have hχ : 0 ≤ adaptedInfraredCutoff D j q ∧ adaptedInfraredCutoff D j q ≤ 1 :=
      infraredCutoff_value_bounds _ _
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχ.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hχ.2
  have hr : ‖r‖ ≤ (A / c.1) * Z⁻¹ * momentumNorm q := by
    dsimp only [r]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ]
    apply (div_le_iff₀ (mul_pos hZ hLpos)).2
    calc
      ‖R‖ ≤ A * momentumNorm q ^ 2 := hTaylor ν q
      _ = ((A / c.1) * Z⁻¹ * momentumNorm q) * (Z * (c.1 * momentumNorm q)) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL hZ.le) (by positivity)
  have hrhalf : ‖r‖ ≤ 1 / 2 := by
    refine hr.trans ((mul_le_mul_of_nonneg_left hqsmall (by positivity)).trans_eq ?_)
    field_simp
  have hden : L + R / (Z : ℂ) = L * (1 + r) := by
    dsimp only [r]
    field_simp
  have harg : u * L / (L + R / (Z : ℂ)) = u / (1 + r) := by
    rw [hden, ← div_div, mul_div_cancel_right₀ _ hLne]
  rw [lastModeGridQuadraticLog, ite_eq_right hq]
  change ‖Complex.log (1 + u * L / (L + R / (Z : ℂ))) - Complex.log (1 + u)‖ ≤ _
  rw [harg]
  calc
    _ ≤ 4 * ‖u‖ * ‖r‖ := witnessLastMode_quadraticLogResidual_le u r (hu.trans hz) hrhalf
    _ ≤ 4 * |z| * ((A / c.1) * Z⁻¹ * momentumNorm q) := by
      gcongr
    _ = _ := by ring

/-- Split the unnormalized discarded grid sum into the full smooth and
residual sums and the two selected-mode subtractions. At an exactly selected
zero the residual subtraction is zero. No division at that mode occurs
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedLog_eq_grid_sub_selected
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) (ω : Fin S.discarded → Fin 2)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hActive : ∀ i, 0 < adaptedInfraredCutoff M.infrared 0
      (physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))))
    (j : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let x i := physicalTorusChartDifference (S.discardedMomentum i) (M.infrared.shell.p (ω i))
    let q ν := physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (M.infrared.shell.p ν)
    let Z := M.bulk.referenceNormalization
    let z := Z (j + 1) / Z j - 1
    let f := lastModeGridQuadraticLog M.infrared (Z j) z j
    let smooth := lastModeGridSmoothLog M.infrared z j
    let residual ν t := f ν t - smooth t
    (∀ ν, adaptedInfraredCutoff M.infrared 0 (q ν) = 1) →
    (∀ ν, adaptedInfraredCutoff M.infrared j (q ν) = 1) →
    (∑ i, f (ω i) (x i)) =
      (∑ a : FiniteVolumeBBFGrid Γ, smooth (finiteVolumeBBFGridMomentum Γ τ a)) +
      (∑ a : FiniteVolumeBBFGrid Γ, residual a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
      2 * Complex.log (1 + (z : ℂ)) - (∑ ν, residual ν (q ν)) := by
  intro Γ τ x q Z z f smooth residual h0 hj
  have hf (ν : Fin 2) (t : ℝ × ℝ) (ht : adaptedInfraredCutoff M.infrared j t = 0) :
      f ν t = 0 := by
    change lastModeGridQuadraticLog M.infrared (Z j) z j ν t = 0
    unfold lastModeGridQuadraticLog
    split <;> simp [lastModeGridSmoothLog, ht]
  have heq := S.sum_grid_eq_discarded_add_selected M ω hP hχ hActive h0 j f hf
  change (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) =
      (∑ i, f (ω i) (x i)) + ∑ ν, f ν (q ν) at heq
  have hs (ν : Fin 2) : smooth (q ν) = Complex.log (1 + (z : ℂ)) := by
    simp [smooth, lastModeGridSmoothLog, hj ν]
  have hsplit (ν : Fin 2) (t : ℝ × ℝ) : f ν t = smooth t + residual ν t := by
    dsimp only [residual]
    abel
  have hg : (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) =
      (∑ a : FiniteVolumeBBFGrid Γ, smooth (finiteVolumeBBFGridMomentum Γ τ a)) +
      (∑ a : FiniteVolumeBBFGrid Γ, residual a.1 (finiteVolumeBBFGridMomentum Γ τ a)) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hsel : (∑ ν, f ν (q ν)) =
      (∑ _ : Fin 2, Complex.log (1 + (z : ℂ))) + ∑ ν, residual ν (q ν) := by
    simp_rw [hsplit, Finset.sum_add_distrib, hs]
  have htwo : (∑ _ : Fin 2, Complex.log (1 + (z : ℂ))) = 2 * Complex.log (1 + (z : ℂ)) := by
    rw [Fin.sum_univ_two, two_mul]
  rw [hg, hsel, htwo] at heq
  linear_combination -heq

end TiltedIsing.Impl.Transfer
