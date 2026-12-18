-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootGerm
import all TiltedIsing.Impl.RG.FiniteWindowStagedHigherDerivative
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! # Differentiation of the connected scalar series at the prepared root -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock TiltedIsing.Impl.Grassmann

private theorem stagedRootLogCoordinate_contDiff (w : Window)
    (C : Fin (irDim (packet7InitialRadius w.D) w.L) → ℂ) (X Y : PreparedCoords w)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (r k : ℕ) :
    ContDiff ℂ k (fun z : ℂ =>
      (basis _).coord U (stepLogCoefficient C (substitute (packet9ShellOfCoordinates (X + z • Y))) r)) := by
  let P := (splitAlg (m := irDim (packet7InitialRadius w.D) w.L)).toLinearMap.comp
    (substitute.toLinearMap.comp (stagedShellLin w))
  let M : MultilinearMap ℂ (fun _ : Fin r => PreparedCoords w) ℂ :=
    ((r.factorial : ℂ)⁻¹) •
      ((((basis _).coord U).comp
          (phiEmbed (m := irDim (packet7InitialRadius w.D) w.L)).toLinearMap).compMultilinearMap
        ((firstSourceCumulantMultilinear (V := Fin r)
          (externalCovarianceFunctional (d := irDim (packet7InitialRadius w.D) w.L)
            (Matrix.diagonal C))).compLinearMap (fun _ => P)))
  have h (z : ℂ) : (basis _).coord U
      (stepLogCoefficient C (substitute (packet9ShellOfCoordinates (X + z • Y))) r) =
      M (fun _ => X + z • Y) := by
    simp only [M, MultilinearMap.smul_apply, LinearMap.compMultilinearMap_apply,
      MultilinearMap.compLinearMap_apply, smul_eq_mul, LinearMap.comp_apply,
      P, AlgHom.toLinearMap_apply, stagedShellLin_apply]
    rw [firstSourceCumulantMultilinear_gaussian, stepLogCoefficient_eq_cumulant,
      map_smul, map_smul, smul_eq_mul]
  simp_rw [h, stagedMultilinearPath_expand]
  exact ContDiff.sum fun S _ => (contDiff_id.pow _).mul contDiff_const

/-- A summable envelope for the connected coefficients on one direction disc
allows positive-order differentiation through the scalar root series.
The terminal choice of covariance is part of the statement. -/
theorem packet9PreparedShellRoot_iteratedDeriv_hasSum_of_connectedEnvelope
    (w : Window) (g : ℝ) (j : ℕ) (X Y : PreparedCoords w)
    (hX : X ∅ = 0) (hY : Y ∅ = 0) (k : ℕ) (hk : 0 < k)
    {ρ : ℝ} (hρ : 0 < ρ) :
    let C := packet9PreparedShellCovariance w g j
    let A (z : ℂ) := substitute (packet9ShellOfCoordinates (X + z • Y))
    (hEnv : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
      ∃ b : ℕ → ℝ, Summable b ∧
        ∀ n (z : ℂ), ‖z‖ < ρ → ‖(basis _).coord U (stepLogCoefficient C (A z) n)‖ ≤ b n) →
    HasSum (fun n => iteratedDeriv k (fun z => scalarPart (stepLogCoefficient C (A z) n)) 0)
      (iteratedDeriv k (fun z : ℂ => packet9PreparedShellRoot w g j X (X + z • Y)) 0) := by
  intro C A hEnv
  let p (r : ℕ) (z : ℂ) := scalarPart (stepLogCoefficient C (A z) r)
  let P (s : Finset ℕ) (z : ℂ) := ∑ r ∈ s, p r z
  let Q (z : ℂ) := ∑' r, p r z
  let B := Metric.ball (0 : ℂ) ρ
  have hSmooth (r n : ℕ) : ContDiff ℂ n (p r) :=
    stagedRootLogCoordinate_contDiff w C X Y ∅ r n
  obtain ⟨b, hb, hbBound⟩ := hEnv ∅
  have hDom (r : ℕ) (z : ℂ) (hz : z ∈ B) : ‖p r z‖ ≤ b r :=
    hbBound r z (by simpa only [B, Metric.mem_ball, dist_zero_right] using hz)
  have hQ : ContinuousAt Q 0 :=
    (continuousOn_tsum (fun r => (hSmooth r 0).continuous.continuousOn) hb hDom).continuousAt
      (Metric.ball_mem_nhds 0 hρ)
  have hSeries : ∀ᶠ z in 𝓝 (0 : ℂ),
      ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)),
        Summable (fun n => ‖(basis _).coord U (stepLogCoefficient C (A z) n)‖) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz U
    obtain ⟨bU, hbU, hBU⟩ := hEnv U
    exact hbU.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r =>
      hBU r z (by simpa only [Metric.mem_ball, dist_zero_right] using hz))
  have hEq := packet9PreparedShellRoot_eventuallyEq_of_connectedSeries w g j X Y hX hY
    ⟨hSeries, hQ⟩
  have hCentered :
      iteratedDeriv k (fun z => Q z - Q 0) 0 = iteratedDeriv k Q 0 := by
    rw [show (fun z => Q z - Q 0) = (fun z => -Q 0 + Q z) from
      funext fun z => by rw [sub_eq_add_neg, add_comm]]
    exact iteratedDeriv_const_add hk (-Q 0)
  rw [hEq.iteratedDeriv_eq k, hCentered]
  have hNormal (n : ℕ) :
      TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (P s)) (iteratedDeriv n Q) atTop B := by
    induction n with
    | zero => simpa using (tendstoUniformlyOn_tsum hb hDom).tendstoLocallyUniformlyOn
    | succ n ih =>
      have hs (s : Finset ℕ) : ContDiff ℂ (n + 1) (P s) :=
        ContDiff.sum fun r _ => hSmooth r (n + 1)
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun s =>
        ((hs s).differentiable_iteratedDeriv' n).differentiableOn) Metric.isOpen_ball
  change Tendsto (fun s : Finset ℕ => ∑ r ∈ s, iteratedDeriv k (p r) 0) atTop _
  convert (hNormal k).tendsto_at (Metric.mem_ball_self hρ) using 1
  ext s
  exact (iteratedDeriv_fun_sum fun r _ => (hSmooth r k).contDiffAt).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
