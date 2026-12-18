-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlane
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! # Relative momentum jets in the lattice convention -/

public section

open MeasureTheory TiltedIsing.Impl.RG
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

/-- The lattice reconstruction preserves the full mixed Taylor jet of a
pinned signed row at zero relative momentum. The first momentum is fixed
by conservation, and the other momenta vary independently. The same
multiplier `b` can include the derivative labels on a word. This pairing
also applies when the input measure is supported on contacts, and its
order-zero value reads the corresponding local coefficient. -/
theorem nativeJetPlaneSample_iteratedFDeriv_zero
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n d : ℕ)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ u ∂μ.variation, u 0 = 0) (b : (Fin n → ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let ν := μ.map (fun x => e ∘ x)
    let k := (jetF54SamplingKernel G).kernel G.shell j
    let q (p : Fin n → ℝ × ℝ) := Fin.cons (-∑ i, p i) p
    iteratedFDeriv ℝ d (fun p => b p * ∑' y : RGAnchoredPositionTuple n,
      referencePlanar_sampledValue k ν y.val *
        ∏ i, o4WardSamplingPhase (q p i) (rgIntegerDisplacement (y.val i))) 0 =
    iteratedFDeriv ℝ d (fun p => b p * ∫ᵛ x,
      (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q p i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) 0 := by
  intro P e ν k q
  have hqZero (i : Fin (n + 1)) : q 0 i = 0 := by
    refine Fin.cases ?_ (fun a => ?_) i <;> simp [q]
  have hqCont (i : Fin (n + 1)) : Continuous (fun p => q p i) := by
    refine Fin.cases ?_ (fun a => ?_) i
    · simp only [q, Fin.cons_zero]
      exact (continuous_finsetSum _ fun i _ => continuous_apply i).neg
    · simp only [q, Fin.cons_succ]
      exact continuous_apply a
  have hr : 0 < jetEnlargedSamplingRadius G j := by
    unfold jetEnlargedSamplingRadius
    exact mul_pos (zero_lt_one.trans_le (le_max_left _ _))
      (mul_pos (by norm_num) (div_pos G.shell.dStar.property (by positivity)))
  have hplateau : ∀ᶠ p : Fin n → ℝ × ℝ in 𝓝 0,
      ∀ i, ‖q p i‖ ≤ jetEnlargedSamplingRadius G j := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((hqCont i).norm.continuousAt.eventually_lt continuousAt_const
      (by simpa only [hqZero, norm_zero] using hr)).mono (fun _ h => h.le)
  have heq : (fun p => b p * ∑' y : RGAnchoredPositionTuple n,
      referencePlanar_sampledValue k ν y.val *
        ∏ i, o4WardSamplingPhase (q p i) (rgIntegerDisplacement (y.val i))) =ᶠ[𝓝 0]
    fun p => b p * ∫ᵛ x,
      (∏ i, o4WardSamplingPhase (s⁻¹ • P.chartInv (q p i)) (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
    filter_upwards [hplateau] with p hp
    have hsum : ∑ i, q p i = 0 := by simp [q, Fin.sum_univ_succ]
    exact congrArg (b p * ·) (packet7C3PlaneSample_fourier G s hs j n (q p) hp hsum μ hpin).2
  exact (heq.iteratedFDeriv ℝ d).eq_of_nhds

/-- For a contact at the pinned origin, reconstruction preserves the
coefficient and all jets of the external-leg multiplier. With the constant
multiplier this gives the original contact coefficient at order zero. -/
theorem nativeJetPlaneSample_contact_iteratedFDeriv_zero
    (G : AdaptedInfraredCutoffData) (s : ℝ) (hs : 0 < s) (j n d : ℕ)
    (a : ℂ) (b : (Fin n → ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters G
    let e := (nativeUVC3PositionEquiv P s hs).symm
    let μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ := VectorMeasure.dirac 0 a
    let ν := μ.map (fun x => e ∘ x)
    let k := (jetF54SamplingKernel G).kernel G.shell j
    let q (p : Fin n → ℝ × ℝ) := Fin.cons (-∑ i, p i) p
    iteratedFDeriv ℝ d (fun p => b p * ∑' y : RGAnchoredPositionTuple n,
      referencePlanar_sampledValue k ν y.val *
        ∏ i, o4WardSamplingPhase (q p i) (rgIntegerDisplacement (y.val i))) 0 =
    iteratedFDeriv ℝ d (fun p => b p * a) 0 := by
  intro P e μ ν k q
  have hpin : ∀ᵐ x ∂μ.variation, x 0 = 0 := by
    dsimp only [μ]
    rw [VectorMeasure.variation_dirac]
    exact Measure.ae_smul_measure (by simp [ae_dirac_eq]) _
  have h := nativeJetPlaneSample_iteratedFDeriv_zero G s hs j n d μ hpin b
  refine h.trans (congrArg (fun F => iteratedFDeriv ℝ d F 0) ?_)
  funext p
  simp [μ, VectorMeasure.integral_dirac, ContinuousLinearMap.mul_apply',
    o4WardSamplingPhase, momentumPairing]

end TiltedIsing.Impl.Reference.Packet7R1
