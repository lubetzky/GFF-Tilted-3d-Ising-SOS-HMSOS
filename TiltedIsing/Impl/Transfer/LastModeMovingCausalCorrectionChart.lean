-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatingChart
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatingChart
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import Mathlib.Tactic

/-! # The onsite running correction on the physical active grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The two white derivative words of the running linear correction.
The coefficient of each derivative cancels the factor `-I` in its
white Fourier symbol. -/
@[expose] noncomputable def lastMode_causalLinearCorrectionChart
    (Γ : AddSubgroup (ℤ × ℤ)) (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (D : InfraredShellData) (κ ρ s : ℝ) (z : ℂ) : FiniteVolumeJetChart Γ :=
  ∑ w : Fin 2, ∑ a : Fin 2,
    lastMode_onsiteJetChart Γ τ κ ρ s w (JetMultiIndex.unit a)
      (Complex.I * (-z * linearDispersion D w (if a = 0 then (1, 0) else (0, 1))))

private theorem linearCorrection_symbol (D : InfraredShellData) (w : Fin 2)
    (q : ℝ × ℝ) (z : ℂ) :
    (∑ a : Fin 2,
      (Complex.I * (-z * linearDispersion D w (if a = 0 then (1, 0) else (0, 1)))) *
        jetLegMultiplier (jetWhiteLabel w) (JetMultiIndex.unit a) q) =
      -z * linearDispersion D w q := by
  have hq : q = q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have hlinear : linearDispersion D w q =
      (q.1 : ℂ) * linearDispersion D w (1, 0) + (q.2 : ℂ) * linearDispersion D w (0, 1) := by
    calc
      linearDispersion D w q =
          linearDispersion D w (q.1 • ((1, 0) : ℝ × ℝ) + q.2 • ((0, 1) : ℝ × ℝ)) :=
        congrArg (linearDispersion D w) hq
      _ = _ := by
        simp only [linearDispersion, map_add, map_smul, Complex.real_smul]
  rw [Fin.sum_univ_two, hlinear]
  have hone : (1 : Fin 2) ≠ 0 := by decide
  simp only [ite_true, hone, ite_false, jetLegMultiplier_white_unit, jetMomentumCoordinate]
  linear_combination
    (z * ↑q.1 * linearDispersion D w (1, 0) +
      z * ↑q.2 * linearDispersion D w (0, 1)) * Complex.I_sq

set_option backward.isDefEq.respectTransparency false in
/-- The running onsite chart is balanced and has exactly the physical
kinetic subtraction on the active modes. The equality includes both
selected flavours, so it can be used in the unnormalized causal prefix
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_causalLinearCorrectionChart_activeReadout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (P : AdaptedInfraredCutoffData) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (κ ρ : ℝ) (hρ : 0 < ρ) (j : ℕ) (z : ℂ) :
    let s := infraredScale P.shell j
    let τ := finiteVolumeBBFFlavorTwist P.shell.p θ
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let U := lastMode_causalLinearCorrectionChart Γ τ P.shell κ ρ s z
    let read := finiteVolumeBBFGridChartPolynomial Γ P.shell.p τ grid κ ρ s U
    let active := Finset.univ.filter (fun i : Fin d => adaptedInfraredCutoff P j (q i) ≠ 0)
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let L i := linearDispersion P.shell (grid i).1 (q i)
    WitnessGridChartBalanced U ∧
      read = bilinearForm d (Matrix.diagonal (fun i => -z * L i)) ∧
      E read = E (bilinearForm d (Matrix.diagonal (fun i =>
        if adaptedInfraredCutoff P j (q i) = 0 then 0 else -z * L i))) := by
  intro s τ q U read active E L
  have hs : 0 < s := div_pos P.shell.dStar.property (by positivity)
  have hd : 0 < d := by
    have h : Nonempty (Fin d) := Nonempty.map grid.symm ⟨(0, 1)⟩
    simpa using Fintype.card_pos_iff.mpr h
  have hbal : WitnessGridChartBalanced U := by
    intro n a ha x
    change (lastMode_causalLinearCorrectionChart Γ τ P.shell κ ρ s z : FiniteVolumeJetChart Γ)
      ⟨n, a, x⟩ = 0
    unfold lastMode_causalLinearCorrectionChart
    simp only [lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero (fun w _ => Finset.sum_eq_zero (fun k _ =>
      lastMode_onsiteJetChart_balanced Γ τ κ ρ s w _ _ n a ha x))
  have hread : read = bilinearForm d (Matrix.diagonal (fun i => -z * L i)) := by
    let c w (a : Fin 2) := Complex.I *
      (-z * linearDispersion P.shell w (if a = 0 then (1, 0) else (0, 1)))
    change finiteVolumeBBFGridChartPolynomial Γ P.shell.p τ grid κ ρ s
      (∑ w : Fin 2, ∑ a : Fin 2, lastMode_onsiteJetChart Γ τ κ ρ s w (JetMultiIndex.unit a) (c w a)) = _
    rw [gridChartPolynomial_sum]
    have hdg (b : Fin d → ℂ) : bilinearForm d (Matrix.diagonal b) = ∑ i, b i • pair i i := by
      simp [bilinearForm, Matrix.diagonal_apply, ite_smul]
    rw [hdg, ← grid.symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w _
    rw [gridChartPolynomial_sum]
    calc
      _ = ∑ a : Fin 2, c w a • ∑ χ : AddChar Q[Γ] ℂ,
          jetLegMultiplier (jetWhiteLabel w) (JetMultiIndex.unit a)
            (finiteVolumeBBFGridMomentum Γ τ (w, χ)) •
          pair (grid.symm (w, χ)) (grid.symm (w, χ)) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [lastMode_onsiteJetChart_polynomial Γ P.shell.p θ hθ grid hd κ ρ s hρ hs,
          lastMode_onsiteJetPair_eq_gridDiagonal]
      _ = _ := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro χ _
        rw [← Finset.sum_smul, linearCorrection_symbol]
        simp only [L, q, Equiv.apply_symm_apply]
  refine ⟨hbal, hread, ?_⟩
  rw [hread]
  apply project_diagonalCorrection_eq active
  intro i hi
  exact (ite_eq_right ((Finset.mem_filter.mp hi).2)).symm

end TiltedIsing.Impl.Transfer
