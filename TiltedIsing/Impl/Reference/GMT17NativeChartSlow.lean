-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartCentered
import all TiltedIsing.Impl.Reference.GMT17NativeChartCentered
import TiltedIsing.Impl.RG.JetKernelQuadraticReversal
import Mathlib.Tactic

/-! # The kinetic obstruction on the actual second-shell slow support

The common `JetKernel.symbol` on equal black and white quasi-momenta
is the centered symbol of the previous module. This identifies the
obstruction directly at the chart's Fourier readout.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- On the conserving diagonal, the anchored coefficient sum is the
full chart symbol of the kinetic insertion. -/
theorem chartKinetic_symbol_eq_of_sine (D : KernelChart) (hD : D.loc = .sine)
    (j : ℕ) (z : ℂ) (ω : Fin 2) (t : ℝ) :
    (D.kin j z).symbol 1 (jetQuadraticLabels ω) (fun _ => (t, t)) =
      chartCenteredKineticDiagonal D j z ω t := by
  classical
  unfold JetKernel.symbol
  rw [Finset.sum_eq_single (fun _ => JetMultiIndex.zero)]
  · have hw : (fun i => (jetQuadraticLabels ω i, JetMultiIndex.zero)) =
        jetQuadraticWord ω JetMultiIndex.zero := by
      funext i
      fin_cases i <;> rfl
    simp only [hw, jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    let F (x : Fin 2 → Position) :=
      (D.kin j z).value 2 (jetQuadraticWord ω JetMultiIndex.zero) x *
        Complex.exp (Complex.I * ∑ i, (jetLabelSign (jetQuadraticLabels ω i) : ℂ) *
          (momentumPairing (t, t) (rgIntegerDisplacement (x i)) : ℂ))
    change (∑' x : RGAnchoredPositionTuple 1, F x.val) = _
    rw [jetQuadratic_tsum_to_lattice F]
    apply tsum_congr
    intro r
    unfold F positionCharacter
    congr 2
    fin_cases ω <;>
      simp [Fin.sum_univ_two, jetQuadraticLabels, jetBlackLabel, jetWhiteLabel, jetLabelSign,
        momentumPairing, rgIntegerDisplacement] <;> ring
  · intro m _ hm
    apply mul_eq_zero_of_left
    trans ∑' _ : RGAnchoredPositionTuple 1, (0 : ℂ)
    · apply tsum_congr
      intro x
      apply mul_eq_zero_of_left
      have hlocal :
          (JetKernel.localize D.p (infraredScale D.shell j) ⟨fun _ => 0, fun _ _ => 0, 0⟩).value
            2 (fun i => (jetQuadraticLabels ω i, m i)) x.val = 0 := by
        simp [JetKernel.localize, JetKernel.finSum, JetKernel.add, jetLocalQuadratic,
          jetLocalQuartic, JetKernel.onsite]
      simp only [KernelChart.kin, KernelChart.embed, hD, JetKernel.add, JetKernel.finSum,
        JetKernel.smul, Nat.reduceAdd, chartSineSlope_ordered, hm, and_false, if_false, mul_zero,
        Finset.sum_const_zero, hlocal, add_zero]
    · simp
  · simp

/-- Every sufficiently small nonzero bare coupling has a nonzero
native first ratio. On a trajectory this is the input ratio at shell
one, which triggers the conserving quadratic symbol obstruction. -/
theorem HasPlaneTrajectory.chartSecondSlow_ne_of_sine :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℝ, 0 < |a| → |a| < r →
      ∀ w : ℕ → ℝ, HasPlaneTrajectory a w →
        ∃ K : ℕ → PlaneKernel, K 0 = planeBare a ∧
          (∀ j, PlaneTrajectoryStep j K (K (j + 1)) (w j)) ∧
          ∀ (D : KernelChart), D.loc = .sine → ∀ (ω : Fin 2) (d : ℝ), 0 < d →
            let z := planeRatio (K 1)
            ¬ ∀ t : ℝ, |t| < d → chartCellKineticSymbol ω z (t, t) =
              (D.kin 1 z).symbol 1 (jetQuadraticLabels ω) (fun _ => (t, t)) := by
  obtain ⟨r, hr, hz⟩ := chartFirstGeneratedRatio_ne_zero
  refine ⟨r, hr, fun a ha har w hw => ?_⟩
  obtain ⟨K, hK, hstep⟩ := hw
  have hratio := planeRatio_output_of_steps (hstep 0) (hstep 1)
  rw [planeGroupedFastContribution_top, hK] at hratio
  refine ⟨K, hK, hstep, fun D hD ω d hd => ?_⟩
  dsimp only
  simp_rw [chartKinetic_symbol_eq_of_sine D hD]
  exact chartCenteredKineticDiagonal_ne_native_of_sine D hD 1
    (hratio ▸ hz a ha har) ω hd

end TiltedIsing.Impl.Reference.GMT17Native
