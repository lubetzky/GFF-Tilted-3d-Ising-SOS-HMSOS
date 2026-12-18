-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSourcePrefix
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSeriesSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # Normal Taylor summation for the incoming sampled shell -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem sampledShell_sumPowerSeries
    {d : ℕ} (G : HmsosCanonicalSampledShells d) {E : Finset CoefficientRgEdge}
    (V : CoefficientRgFiniteSource E → Algebra d) (j : ℕ) {R : ℝ} (hR : 0 < R)
    (p : ℕ → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) (Algebra d))
    (hrows : ∀ k, HasFPowerSeriesOnBall
      (fun A => G.logOrder j (G.action (V A) j) k - G.logOrder j (G.action (V 0) j) k)
      (p k) 0 (ENNReal.ofReal R))
    (hmass : Summable fun km : ℕ × ℕ => ‖p km.1 km.2‖ * R ^ km.2)
    (hzero : Summable fun k => ‖G.logOrder j (G.action (V 0) j) k‖) :
    let L (A : CoefficientRgFiniteSource E) (k : ℕ) := G.logOrder j (G.action (V A) j) k
    let W (A : CoefficientRgFiniteSource E) := ∑' k, (L A k - L 0 k)
    let q : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) (Algebra d) :=
      fun m => ∑' k, p k m
    (∀ m, Summable fun k => ‖p k m‖) ∧
    (∀ A ∈ Metric.ball 0 R, Summable fun k => ‖L A k‖) ∧
    HasFPowerSeriesOnBall W q 0 (ENNReal.ofReal R) := by
  intro L W q
  obtain ⟨hm, hs, hW⟩ := hmsosSampledShell_tsum_hasPowerSeriesOnBall
    (fun k A => L A k - L 0 k) hR p hrows hmass
  refine ⟨hm, fun A hA => ((hs A hA).add hzero).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun k => ?_), hW⟩
  simpa only [sub_add_cancel] using norm_add_le (L A k - L 0 k) (L 0 k)

set_option backward.isDefEq.respectTransparency false in
/-- Absolute Taylor mass across the two orders justifies summing the
centered connected coefficients on the same disc. The order-zero source
sector is the source-free connected shell, with its own summability.
The outgoing source field and the scalar removed at this shell are both
analytic there (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.analyticStep_of_taylorMass
    {d : ℕ} (G : HmsosCanonicalSampledShells d) {E : Finset CoefficientRgEdge}
    (V : CoefficientRgFiniteSource E → Algebra d) (j : ℕ) {R : ℝ} (hR : 0 < R)
    (p : ℕ → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) (Algebra d))
    (hrows : ∀ k, HasFPowerSeriesOnBall
      (fun A => G.logOrder j (G.action (V A) j) k - G.logOrder j (G.action (V 0) j) k)
      (p k) 0 (ENNReal.ofReal R))
    (hmass : Summable fun km : ℕ × ℕ => ‖p km.1 km.2‖ * R ^ km.2)
    (hzero : Summable fun k => ‖G.logOrder j (G.action (V 0) j) k‖) :
    (∀ A ∈ Metric.ball 0 R, Summable fun k => ‖G.logOrder j (G.action (V A) j) k‖) ∧
    AnalyticOnNhd ℂ (fun A => G.shellLog (V A) j - G.shellLog (V 0) j) (Metric.ball 0 R) ∧
    AnalyticOnNhd ℂ (fun A => G.action (V A) (j + 1) - G.action (V 0) (j + 1))
      (Metric.ball 0 R) := by
  let L (A : CoefficientRgFiniteSource E) (k : ℕ) := G.logOrder j (G.action (V A) j) k
  let W (A : CoefficientRgFiniteSource E) := ∑' k, (L A k - L 0 k)
  obtain ⟨_, hsum, hW⟩ := sampledShell_sumPowerSeries G V j hR p hrows hmass hzero
  change HasFPowerSeriesOnBall W (fun m => ∑' k, p k m) 0 (ENNReal.ofReal R) at hW
  have hWa : AnalyticOnNhd ℂ W (Metric.ball 0 R) := fun A hA =>
    hW.analyticAt_of_mem (by simpa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] using hA)
  let scalar := (grassmannScalarPart d).toContinuousLinearMap
  let field := (LinearMap.id - (Algebra.linearMap ℂ (Algebra d)).comp
    (grassmannScalarPart d)).toContinuousLinearMap
  have hsplit (A : CoefficientRgFiniteSource E) (hA : A ∈ Metric.ball 0 R) :
      W A = (∑' k, L A k) - ∑' k, L 0 k :=
    (hsum A hA).of_norm.tsum_sub hzero.of_norm
  refine ⟨hsum, ?_, ?_⟩
  · have heq (A : CoefficientRgFiniteSource E) (hA : A ∈ Metric.ball 0 R) :
        (scalar ∘ W) A = G.shellLog (V A) j - G.shellLog (V 0) j := by
      rw [Function.comp_apply, hsplit A hA, map_sub]
      rfl
    exact (analyticOnNhd_congr Metric.isOpen_ball heq).mp (scalar.comp_analyticOnNhd hWa)
  · have heq (A : CoefficientRgFiniteSource E) (hA : A ∈ Metric.ball 0 R) :
        (field ∘ W) A = G.action (V A) (j + 1) - G.action (V 0) (j + 1) := by
      rw [Function.comp_apply, hsplit A hA, map_sub]
      change ((∑' k, L A k) - algebraMap ℂ (Algebra d) (grassmannScalarPart d (∑' k, L A k))) -
        ((∑' k, L 0 k) - algebraMap ℂ (Algebra d) (grassmannScalarPart d (∑' k, L 0 k))) = _
      simp only [Algebra.algebraMap_eq_smul_one]
      rfl
    exact (analyticOnNhd_congr Metric.isOpen_ball heq).mp (field.comp_analyticOnNhd hWa)

set_option backward.isDefEq.respectTransparency false in
/-- The joint Taylor majorant permits taking the ordered source
derivative of the signed physical shell series by summing the
derivatives of its connected orders. The directions may repeat.
This is the readout needed after counting the fixed-order physical
allocations (§5.5.1 [`sec:bulk-sources`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosCanonicalSampledShells.iteratedFDeriv_logOrderSum_of_taylorMass
    {d : ℕ} (G : HmsosCanonicalSampledShells d) {E : Finset CoefficientRgEdge}
    (V : CoefficientRgFiniteSource E → Algebra d) (j : ℕ) {R : ℝ} (hR : 0 < R)
    (p : ℕ → FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) (Algebra d))
    (hrows : ∀ k, HasFPowerSeriesOnBall
      (fun A => G.logOrder j (G.action (V A) j) k - G.logOrder j (G.action (V 0) j) k)
      (p k) 0 (ENNReal.ofReal R))
    (hmass : Summable fun km : ℕ × ℕ => ‖p km.1 km.2‖ * R ^ km.2)
    (hzero : Summable fun k => ‖G.logOrder j (G.action (V 0) j) k‖)
    {m : ℕ} (v : Fin m → CoefficientRgFiniteSource E) :
    let L (k : ℕ) (A : CoefficientRgFiniteSource E) :=
      G.logOrder j (G.action (V A) j) k - G.logOrder j (G.action (V 0) j) k
    Summable (fun k => ‖iteratedFDeriv ℂ m (L k) 0 v‖) ∧
      iteratedFDeriv ℂ m (fun A => ∑' k, L k A) 0 v =
        ∑' k, iteratedFDeriv ℂ m (L k) 0 v := by
  intro L
  clear hzero
  exact hmsosSampledShell_iteratedFDeriv_tsum_of_taylorMass L hR p hrows hmass v

end TiltedIsing.Impl.Transfer

end
