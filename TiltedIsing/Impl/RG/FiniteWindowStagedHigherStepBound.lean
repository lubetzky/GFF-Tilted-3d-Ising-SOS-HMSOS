-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedHigherStepSum
import TiltedIsing.Impl.RG.FiniteWindowStagedHigherPolarization
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Mixed-direction estimates from ordinary-order prices -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- A geometric ordinary-order price with a fixed binomial factor gives the
mixed-direction bound of the prepared step. The factor in the conclusion
comes from summing the ordinary orders and polarizing the derivative. -/
theorem packet9PreparedStep_higher_bound_of_orderMass
    (w : Window) (g : ℝ) (j : ℕ) (H : ℝ) (X : PreparedCoords w)
    (hX : X ∈ PreparedTame w)
    (hv : scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates X)) ≠ 0)
    (hb : ∀ Y ∈ PreparedTame w, ∃ ρ : ℝ, 0 < ρ ∧
      ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
        Summable u ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
          ‖stagedCumulantTest w g j U r (fun _ => X + z • Y)‖ ≤ u r)
    (k : ℕ) (hk : 2 ≤ k) {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) (hq₁ : q < 1)
    (hOrderMass : ∀ Y ∈ PreparedTame w, ∀ p : ℕ,
      let v (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
        ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
          stagedCumulantTest w g j U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X))
      stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedStepDivision w g j v)) ≤
        ENNReal.ofReal ((C * (stagedSeminormOf w H j Y) ^ k) * ((p + k).choose k * q ^ p)))
    (y : Fin k → PreparedCoords w) (hy : ∀ i, y i ∈ PreparedTame w) :
    stagedSeminormOf w H (j + 1) (iteratedFDeriv ℂ k (packet9PreparedStep w g j) X y) ≤
      (C / (1 - q) ^ (k + 1) * (k : ℝ) ^ k / k.factorial) *
        ∏ i, stagedSeminormOf w H j (y i) := by
  let ν := stagedSeminormOf w H j
  let ν' := stagedSeminormOf w H (j + 1)
  let S : Submodule ℂ (PreparedCoords w) :=
    { carrier := PreparedTame w
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha h_b U hU => by
        change a U + b U = 0
        rw [ha U hU, h_b U hU, add_zero]
      smul_mem' := fun c a ha U hU => by
        change c * a U = 0
        rw [ha U hU, mul_zero] }
  have hSmooth : ContDiffAt ℂ ⊤ (packet9PreparedStep w g j) X := by
    let Div := (stagedStepDivision w g j).toContinuousLinearMap
    have hEq : packet9PreparedStep w g j = Div ∘ (stagedUndividedStep w g j - fun _ => stagedStepKinetic w g j) :=
      funext (packet9PreparedStep_eq_division w g j)
    rw [hEq]
    exact Div.contDiff.contDiffAt.comp X
      ((stagedUndividedStep_analyticAt w g j X hv).contDiffAt.sub contDiffAt_const)
  have hC' : 0 ≤ C / (1 - q) ^ (k + 1) :=
    div_nonneg hC (pow_nonneg (sub_nonneg.mpr hq₁.le) _)
  refine stagedSeminorm_multilinear_le_of_diagonal S ν ν' k
    (iteratedFDeriv ℂ k (packet9PreparedStep w g j) X)
    (fun v σ => hSmooth.iteratedFDeriv_comp_perm v σ) hC' ?_ y hy
  intro Y hY
  obtain ⟨ρ, hρ, hEnvelope⟩ := hb Y hY
  let M (p : ℕ) : ℝ := (C * (ν Y) ^ k) * ((p + k).choose k * q ^ p)
  have hqNorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hq]
  have hSum : HasSum M ((C * (ν Y) ^ k) * (1 / (1 - q) ^ (k + 1))) :=
    (hasSum_choose_mul_geometric_of_norm_lt_one k hqNorm).mul_left _
  have hBound := packet9PreparedStep_diagonal_bound_of_orderMass w g j H X Y hX hY hv hρ hEnvelope
    (k := k) (by omega) M hSum.summable (fun p => by dsimp [M]; positivity) (hOrderMass Y hY)
  rw [hSum.tsum_eq] at hBound
  convert hBound using 1 <;> ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
