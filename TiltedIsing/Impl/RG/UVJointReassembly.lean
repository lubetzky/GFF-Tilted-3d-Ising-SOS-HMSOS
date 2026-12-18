-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVNativeSourceResummation
import Mathlib.Analysis.Analytic.ConvergenceRadius

/-! # A joint source ball for the retained finite-cutoff logarithm -/

public section

open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- A weighted norm budget for the homogeneous projected cumulants
gives a joint coupling and source power series for the actual retained
logarithm. The scalar coordinate supplies the exponential vacuum on
the same ball. -/
theorem packet9UV_signedWeight_hasFPowerSeriesOnBall_of_projectedMajorant
    (D : AdaptedInfraredCutoffData) (L : ℝ) (N : ℤ)
    {m : ℕ} (J : Fin m → ℤˣ → ℝ × ℝ → ℂ) {R : ℝ≥0} (hR : 0 < R)
    (p : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) →
      FormalMultilinearSeries ℂ (ℂ × (Fin m → ℂ)) ℂ) :
    let P := packet7C3Parameters D
    let b := gmt20NativeUVRadius N
    let c := packet7InitialRadius D
    let Q := gmt20NativeRestrictModes b c L
    let C := gmt20NativeUVCovariance P packet7C3UVProfile c L N
    let X (z : ℂ × (Fin m → ℂ)) := substitute
      (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian z.1 L N +
        gmt20SignedUVSourceTerm P packet7C3UVProfile L N J z.2)
    let W (z : ℂ × (Fin m → ℂ)) :=
      gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian z.1 J L N z.2
    (∀ U k z, p U k (fun _ => z) = (basis _).coord U (Q (stepLogCoefficient C (X z) k))) →
    (∀ U, Summable fun k => ‖p U k‖ * (R : ℝ)^k) →
      (∀ z ∈ Metric.eball 0 (R : ℝ≥0∞),
        scalarPart (W z) = Complex.exp (∑' k, p ∅ k (fun _ => z))) ∧
      (∀ U, U.Nonempty →
        HasFPowerSeriesOnBall (fun z => (basis _).coord U (logNormalized (W z)))
          (p U) 0 (R : ℝ≥0∞)) := by
  intro P b c Q C X W hDiag hMass
  have hRad (U) : (R : ℝ≥0∞) ≤ (p U).radius :=
    FormalMultilinearSeries.le_radius_of_summable_norm (p U) (hMass U)
  have hRead (z : ℂ × (Fin m → ℂ)) (hz : z ∈ Metric.eball 0 (R : ℝ≥0∞)) :
      scalarPart (W z) = Complex.exp (∑' k, p ∅ k (fun _ => z)) ∧
        ∀ U, U.Nonempty →
          HasSum (fun k => p U k (fun _ => z)) ((basis _).coord U (logNormalized (W z))) := by
    have hs (U) : Summable fun k => ‖(basis _).coord U (Q (stepLogCoefficient C (X z) k))‖ := by
      exact ((p U).summable_norm_apply (Metric.eball_subset_eball (hRad U) hz)).congr
        (fun k => congrArg norm (hDiag U k z))
    have hh := packet9UV_signedWeight_hasSum_of_projectedOrders D z.1 L N J z.2 hs
    refine ⟨hh.1.trans (congrArg Complex.exp (tsum_congr (fun k => (hDiag ∅ k z).symm))),
      fun U hU => ?_⟩
    exact (hh.2 U hU).congr_fun fun k => hDiag U k z
  refine ⟨fun z hz => (hRead z hz).1, fun U hU => ⟨hRad U, ?_, ?_⟩⟩
  · exact_mod_cast hR
  · intro z hz
    rw [zero_add]
    exact (hRead z hz).2 U hU

end TiltedIsing.Impl.RG.Weak51
