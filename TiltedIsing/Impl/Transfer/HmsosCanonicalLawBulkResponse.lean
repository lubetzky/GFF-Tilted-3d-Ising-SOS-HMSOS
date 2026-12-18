-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCumulants
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # The analytic bulk response before identifying a canonical law -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology

/-- The compatible analytic bulk-source response, with the one-source bound
and both decay rates in Theorem 5.34 [`thm:bulk-source-functional`]. The law-side equality is supplied
by the finite-volume comparison and the labelled-partition formula. -/
structure HmsosCanonicalAnalyticBulkResponse where
  sourceFunctional : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSourceFunctional E
  source_restriction_compatible : ∀ (E G : Finset CoefficientRgEdge) (hEG : E ⊆ G)
      (A : CoefficientRgFiniteSource E),
    (sourceFunctional E).limit A =
      (sourceFunctional G).limit (coefficientRgSourceExtend hEG A)
  coefficient : ∀ m : ℕ, (Fin m → CoefficientRgEdge) → ℂ
  translation_covariant : ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge) (d : HexCoord),
    coefficient m (fun i => ((e i).1 + d, (e i).2)) = coefficient m e
  C : ℝ
  C_pos : 0 < C
  s₀ : ℝ
  s₀_pos : 0 < s₀
  one_source_bound : ∀ e : CoefficientRgEdge, ‖coefficient 1 (fun _ => e)‖ ≤ C
  response_decay : ∀ (m : ℕ), 2 ≤ m → ∀ e : Fin m → CoefficientRgEdge,
    ‖coefficient m e‖ ≤ (Nat.factorial m : ℝ) * C ^ m *
      (1 + s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ))
  pair_response_decay : ∀ e : Fin 2 → CoefficientRgEdge,
    ‖coefficient 2 e‖ ≤ C *
      (1 + s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 2 : ℝ))
  coefficient_is_source_derivative : ∀ (E : Finset CoefficientRgEdge)
      (m : ℕ) (_hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge) (he : ∀ i, e i ∈ E),
    coefficient m e =
      iteratedFDeriv ℂ m (sourceFunctional E).limit 0
        (fun i => Pi.single ⟨e i, he i⟩ (1 : ℂ))

/-- If the cofinal matching law has the bulk exponential as its finite-source
germ, its cumulants are the bulk coefficients (§5.5.1 [`sec:bulk-sources`]; Theorem 5.39 [`thm:canonical-local-limit`]).
The identity follows by differentiating the analytic logarithm at zero. -/
@[expose] noncomputable def hmsosCanonicalBulkResponse_of_mgfGerm
    (ν : StationaryErgodicLozengeLaw) (B : HmsosCanonicalAnalyticBulkResponse)
    (hmgf : ∀ E, hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A)) :
    CoefficientRgBulkSourceResponseData ν where
  sourceFunctional := B.sourceFunctional
  source_restriction_compatible := B.source_restriction_compatible
  coefficient := B.coefficient
  cumulant_eq m hm e := by
    classical
    let E := Finset.univ.image e
    have he (i : Fin m) : e i ∈ E := Finset.mem_image_of_mem e (Finset.mem_univ i)
    rw [hmsosCanonicalCumulant_eq_derivative_log_mgf ν E hm e he,
      B.coefficient_is_source_derivative E m hm e he]
    let S := (B.sourceFunctional E).limit
    have hS₀ : S 0 = 0 := (B.sourceFunctional E).vanishes_at_zero
    have hc : ContinuousAt S 0 := ((B.sourceFunctional E).analytic 0
      (by simpa using (B.sourceFunctional E).radius_pos)).continuousAt
    have ht : Tendsto (fun A => (S A).im) (𝓝 0) (𝓝 0) := by
      simpa only [Function.comp_def, hS₀, Complex.zero_im] using
        (Complex.continuous_im.tendsto (S 0)).comp hc
    have hnear : ∀ᶠ A in 𝓝 0, (S A).im ∈ Set.Ioo (-Real.pi) Real.pi :=
      ht.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
    have hg : Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] S := by
      filter_upwards [hmgf E, hnear] with A hA hsmall
      change Complex.log (hmsosPlaneSourceMgf ν.measure E A) = S A
      rw [hA]
      exact Complex.log_exp hsmall.1 hsmall.2.le
    rw [(hg.iteratedFDeriv ℂ m).eq_of_nhds]
  translation_covariant := B.translation_covariant
  C := B.C
  C_pos := B.C_pos
  s₀ := B.s₀
  s₀_pos := B.s₀_pos
  one_source_bound := B.one_source_bound
  response_decay := B.response_decay
  pair_response_decay := B.pair_response_decay
  coefficient_is_source_derivative := B.coefficient_is_source_derivative

end TiltedIsing.Impl.Transfer

end
