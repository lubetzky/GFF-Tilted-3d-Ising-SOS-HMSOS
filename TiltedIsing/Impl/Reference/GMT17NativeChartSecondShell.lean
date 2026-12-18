-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartFoldedKinetic
import Mathlib.Tactic

/-! # The second-shell obstruction in the common symbol relation

At shell zero the ratio vanishes, so the common raw step is evaluated
directly on the exact bare endpoint. At shell one the generated ratio
is nonzero, and the two kinetic insertions are distinct on the common
conserving physical carrier.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- At the top shell, the preparation on the native candidate is exactly
the bare input when the incoming history carries the bare ratio zero. -/
theorem chartCellCandidate_top_input (D : InfraredShellData) (a : ℝ) (v : JetFlowLocalVector) :
    (chartCellCandidate D).input (fun _ : Fin 1 => (v, 0))
      (chartCellCandidateEndpoint D a) = chartCellBare a := by
  apply JetKernel.ext_value
  funext n α x
  simp [KernelChart.input, KernelChart.z, KernelChart.kin, KernelChart.embed, chartCellCandidate,
    chartCellCandidateEndpoint, JetKernel.normalize, JetKernel.add, JetKernel.smul, JetKernel.zero,
    JetKernel.localize, JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]

/-- The exact folded stencil and the common chart's centered insertion
have distinct symbols on every positive conserving low ball. -/
theorem chartFoldedKinetic_not_symbolEquivalent (D : InfraredShellData) (j : ℕ)
    {z : ℂ} (hz : z ≠ 0) {R : ℝ} (hR : 0 < R) :
    ¬ (chartFoldedKinetic z).SymbolEquivalent R ((chartCellCandidate D).kin j z) := by
  intro he
  have hbad := chartCenteredKineticDiagonal_ne_native_of_sine (chartCellCandidate D)
    rfl j hz 0 (d := R / 2) (by positivity)
  apply hbad
  intro t ht
  have hnorm : momentumNorm (t, t) ≤ R := by
    have h₁ := momentumNorm_le_sqrt_two_mul_productNorm (t, t)
    have h₂ : Real.sqrt 2 ≤ 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
    have hp : ‖(t, t)‖ = |t| := by simp [Prod.norm_def, Real.norm_eq_abs]
    rw [hp] at h₁
    exact h₁.trans ((mul_le_mul_of_nonneg_right h₂ (abs_nonneg t)).trans (by linarith))
  exact (chartFoldedKinetic_symbol 0 z (t, t)).symm.trans
    ((he 1 _ _ (jetPhysicalCarrier_quadratic 0 (t, t) hnorm)).trans
      (chartKinetic_symbol_eq_of_sine (chartCellCandidate D) rfl j z 0 t))

/-- On every small nonzero witnessed native trajectory, the input
ratio at the second shell triggers the obstruction in the common
physical symbol relation, with no convergence premise for the stencil. -/
theorem HasPlaneTrajectory.chartSecondKinetic_not_symbolEquivalent :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      ∀ w : ℕ → ℝ, HasPlaneTrajectory a w →
        ∃ K : ℕ → PlaneKernel, K 0 = planeBare a ∧
          (∀ j, PlaneTrajectoryStep j K (K (j + 1)) (w j)) ∧
          ∀ (D : InfraredShellData) (R : ℝ), 0 < R →
            let z := planeRatio (K 1)
            ¬ (chartFoldedKinetic z).SymbolEquivalent R ((chartCellCandidate D).kin 1 z) := by
  obtain ⟨r, hr, hz⟩ := chartFirstGeneratedRatio_ne_zero
  refine ⟨r, hr, fun a ha har w hw => ?_⟩
  obtain ⟨K, hK, hstep⟩ := hw
  have hratio := planeRatio_output_of_steps (hstep 0) (hstep 1)
  rw [planeGroupedFastContribution_top, hK] at hratio
  refine ⟨K, hK, hstep, fun D R hR => ?_⟩
  dsimp only
  exact chartFoldedKinetic_not_symbolEquivalent D 1 (hratio ▸ hz a ha har) hR

end TiltedIsing.Impl.Reference.GMT17Native
