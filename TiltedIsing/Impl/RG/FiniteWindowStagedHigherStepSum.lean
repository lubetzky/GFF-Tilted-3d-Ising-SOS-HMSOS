-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedHigherFactoring
public import TiltedIsing.Impl.RG.FiniteWindowStagedHigherOrders
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple

/-! # Summation of the signed marked orders in the outgoing seminorm -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

/-- Sum the outgoing seminorm estimates of the actual signed marked orders.
The order masses are assumed on the finite-stage cumulants, with the ordinary
order divisor furnished by the signed Taylor readout. -/
theorem packet9PreparedStep_diagonal_bound_of_orderMass
    (w : Window) (g : ℝ) (j : ℕ) (H : ℝ) (X Y : PreparedCoords w)
    (hX : X ∈ PreparedTame w) (hY : Y ∈ PreparedTame w)
    (hv : scalarPart (integrate (stagedStepCov w g j) (packet9ShellOfCoordinates X)) ≠ 0)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
        ‖stagedCumulantTest w g j U r (fun _ => X + z • Y)‖ ≤ u r)
    {k : ℕ} (hk : 0 < k) (M : ℕ → ℝ) (hM : Summable M) (hM₀ : ∀ p, 0 ≤ M p)
    (hOrderMass : ∀ p,
      let v (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
        ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
          stagedCumulantTest w g j U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X))
      stagedNuExt w H (j + 1) (stagedLowModeProjection w (stagedStepDivision w g j v)) ≤
        ENNReal.ofReal (M p)) :
    stagedSeminormOf w H (j + 1) (iteratedFDeriv ℂ k (packet9PreparedStep w g j) X (fun _ => Y)) ≤
      ∑' p, M p := by
  classical
  let v (p : ℕ) (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) :=
    ((k + p).factorial : ℂ) * (p.factorial : ℂ)⁻¹ *
      stagedCumulantTest w g j U (k + p) (Fin.append (fun _ : Fin k => Y) (fun _ : Fin p => X))
  let D := iteratedFDeriv ℂ k (stagedUndividedStep w g j) X (fun _ => Y)
  let out := stagedLowModeProjection w
  let div := stagedStepDivision w g j
  have hsum : HasSum (fun p => out (div (v p))) (out (div D)) := by
    refine Pi.hasSum.mpr fun U => ?_
    change HasSum (fun p => stagedLowModeProjection w (stagedStepDivision w g j (v p)) U)
      (stagedLowModeProjection w (stagedStepDivision w g j D) U)
    simp only [stagedStepDivision, stagedFieldDivision_projection_coord]
    by_cases hU : stagedLowModeMask w U
    · simp only [hU, ite_true]
      have h := stagedUndividedStep_iteratedDeriv_coord_hasSum_ordinaryOrder w g j X Y hX hY hρ hb U hU.1 k
      rw [stagedUndividedStep_iteratedDeriv_path_eq w g j X Y hv] at h
      exact h.mul_left _
    · simp only [hU, ite_false]
      exact hasSum_zero
  let ν (a : PreparedCoords w) := stagedNuExt w H (j + 1) (out a)
  have hG := gauge_tsum_le ν (by simp [ν, out, stagedNuExt_zero])
    (stagedNuProj_add_le w H (j + 1))
    (fun c a => by
      simp only [ν, map_smul]
      exact stagedNuExt_smul_le w H (j + 1) c _)
    (fun a => packet9StagedHfin H w (j + 1) _) hsum
  have h : stagedNuExt w H (j + 1) (out (div D)) ≤ ENNReal.ofReal (∑' p, M p) := by
    simp only [ν, out, stagedLowModeProjection_idem] at hG
    rw [ENNReal.ofReal_tsum_of_nonneg hM₀ hM]
    exact hG.trans (ENNReal.tsum_le_tsum hOrderMass)
  rw [packet9PreparedStep_iteratedFDeriv_eq_division w g j X hv hk,
    stagedSeminormOf_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
    (ENNReal.toReal_ofReal (tsum_nonneg hM₀)).le

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
