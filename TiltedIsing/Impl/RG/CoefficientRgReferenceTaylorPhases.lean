-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceFlow
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
import TiltedIsing.Impl.RG.CoefficientRgReferenceDirectionalSlope
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
import TiltedIsing.Impl.RG.JetKernelPlaneWaveReconstruction
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Adapted phases under the actual quadratic Taylor subtraction -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Topology

/-- The exact local quadratic symbol and the raw Taylor remainder
carry the phase of the input symbol under a linear chart symmetry.
Covariance near zero determines the subtracted Taylor polynomial.
The remainder identity then holds at every momentum where the input
symmetry holds (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem JetKernel.FiniteAt.quadratic_taylorAndRemainder_symbolPhase
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (u v : Fin 2) (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (c : ℂ) :
    let F (w : Fin 2) (q : ℝ × ℝ) := K.symbol 1 (jetQuadraticLabels w) (fun _ => q)
    let J := JetKernel.localize p s (K.localReadout s)
    let P (w : Fin 2) (q : ℝ × ℝ) := J.symbol 1 (jetQuadraticLabels w) (fun _ => q)
    let R (w : Fin 2) (q : ℝ × ℝ) :=
      (sourceRGRemainder s K).symbol 1 (jetQuadraticLabels w) (fun _ => q)
    (fun q => F u (T q)) =ᶠ[𝓝 0] (fun q => c * F v q) →
    (∀ q, P u (T q) = c * P v q) ∧
      ∀ q, F u (T q) = c * F v q → R u (T q) = c * R v q := by
  intro F J P R hphase
  have hconst : F u 0 = c * F v 0 := by
    have h := mem_of_mem_nhds hphase
    change F u (T 0) = c * F v 0 at h
    simpa only [map_zero] using h
  have hpoly (w : Fin 2) (q : ℝ × ℝ) :
      P w q = F w 0 + deriv (fun t : ℝ => F w (t • q)) 0 := by
    rw [hK.quadratic_symbolLine_deriv_eq_slope hκ hρ hs]
    unfold P J
    rw [JetKernel.localize_quadratic_symbol, Fin.sum_univ_two]
    have hmass : (s : ℂ) * (K.localReadout s).nu w = F w 0 := by
      change (s : ℂ) * (K.symbol 1 (jetQuadraticLabels w) 0 / (s : ℂ)) = _
      rw [← mul_div_assoc, mul_comm (s : ℂ),
        mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
      rfl
    rw [hmass]
    simp only [jetMomentumCoordinate, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
    ring
  have hP (q : ℝ × ℝ) : P u (T q) = c * P v q := by
    have hcont : Tendsto (fun t : ℝ => t • q) (𝓝 0) (𝓝 0) := by
      have h : ContinuousAt (fun t : ℝ => t • q) 0 :=
        (continuous_id.smul continuous_const : Continuous (fun t : ℝ => t • q)).continuousAt
      simpa only [zero_smul] using h.tendsto
    have hl : (fun t : ℝ => F u (t • T q)) =ᶠ[𝓝 0]
        (fun t : ℝ => c * F v (t • q)) := by
      filter_upwards [hphase.comp_tendsto hcont] with t ht
      change F u (T (t • q)) = c * F v (t • q) at ht
      rw [map_smul] at ht
      exact ht
    rw [hpoly, hpoly, hl.deriv_eq, hconst, deriv_const_mul c
      (hK.symbolLine_differentiableAt_zero hκ hρ hs 0 _ _)]
    ring
  refine ⟨hP, ?_⟩
  have hJ : J.FiniteAt κ ρ s := JetKernel.localize_finiteAt p κ ρ s _
  have hR (w : Fin 2) (q : ℝ × ℝ) : R w q = F w q - P w q := by
    change (K.add (J.smul (-1))).symbol 1 (jetQuadraticLabels w) (fun _ => q) = _
    rw [hK.symbol_add (hJ.smul (-1)) hκ.le hρ hs 0, J.symbol_smul]
    simp [F, P, sub_eq_add_neg]
  intro q hq
  rw [hR, hR, hq, hP]
  ring

/-- The trim retains the quadratic phase of the literal Taylor
remainder wherever both momenta lie in the open sampling circle.
The momentum restriction applies to the original and transformed
arguments separately (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgSampledTrim_quadratic_symbolPhase_of_inputPhase
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (u v : Fin 2) (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (c : ℂ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let s := infraredScale D.shell j
    let r := jetEnlargedSamplingRadius D j
    let U := K.trim D.shell j
    let F (w : Fin 2) (q : ℝ × ℝ) := K.symbol 1 (jetQuadraticLabels w) (fun _ => q)
    U.FiniteAt κ ρ s →
    (fun q => F u (T q)) =ᶠ[𝓝 0] (fun q => c * F v q) →
    ∀ q, momentumNorm q < r → momentumNorm (T q) < r → F u (T q) = c * F v q →
      U.symbol 1 (jetQuadraticLabels u) (fun _ => T q) =
        c * U.symbol 1 (jetQuadraticLabels v) (fun _ => q) := by
  intro sampling s r U F hU hphase q hq hT he
  let _ : JetSamplingKernel := sampling
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hr := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hπ : r < Real.pi := by
    change jetEnlargedSamplingRadius D j < Real.pi
    linarith [hr.2, Real.pi_pos]
  have hl : (sourceRGRemainder s K).LowEquivalent r U :=
    sourceRGRemainder_lowEquivalent_sampledTrim D j hκ hρ hK hK (fun _ _ _ => rfl)
  have hrem : (sourceRGRemainder s K).FiniteAt κ ρ s :=
    sourceRGRemainder_finiteAt_of_finiteAt hs hK
  have hsym (w : Fin 2) (p : ℝ × ℝ) (hp : momentumNorm p < r) :
      (sourceRGRemainder s K).symbol 1 (jetQuadraticLabels w) (fun _ => p) =
        U.symbol 1 (jetQuadraticLabels w) (fun _ => p) := by
    let z : ℂ := ⟨p.1, p.2⟩
    have hc : JetPhysicalCarrier D.shell.p r (jetQuadraticLabels w) (fun _ => p) :=
      jetPhysicalCarrier_quadratic w p hp.le
    change (sourceRGRemainder s K).symbol 1 (jetQuadraticLabels w) (fun _ => (z.re, z.im)) =
      U.symbol 1 (jetQuadraticLabels w) (fun _ => (z.re, z.im))
    exact hl.symbol_eq_of_first_interior hr.1 hπ hrem hU hκ.le hρ hs 0 _
      (fun _ => z) hc (by simpa only [z, jetComplexCoordinates_norm] using hp)
  rw [← hsym u (T q) hT, ← hsym v q hq]
  exact (hK.quadratic_taylorAndRemainder_symbolPhase hκ hρ hs u v T c hphase).2 q he

end TiltedIsing.Impl.RG
