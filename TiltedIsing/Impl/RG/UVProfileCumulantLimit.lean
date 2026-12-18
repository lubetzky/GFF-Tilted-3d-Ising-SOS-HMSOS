-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProfileTransferMass
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Removing the cutoff in a projected Schwartz-profile cumulant -/

public section

open Filter
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- A bound uniform over transfers and the separate signed plane-wave limits give
the cutoff limit of the actual projected cumulant for arbitrary Schwartz profiles.
The same per-word bound controls the finite-cutoff cumulant after multiplying by
the total absolute Fourier weight. -/
theorem packet9UV_profileCumulant_tendsto_of_transferBounds
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) {m n : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (d : ℤˣ → ℂ)
    (s : Fin n → Option (Fin m))
    (read : ∀ N : ℤ, Grassmann.Algebra (irDim (gmt20NativeUVRadius N) L) →ₗ[ℂ] ℂ)
    {K : ℝ} :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let profile i := (s i).map (packet9BareProfileFourier J d)
    let V N := gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian 1 L N
    let I N := gmt20NativeProfileInsertion P packet7C3UVProfile L N
    let C N := Matrix.diagonal (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
    let A (a : Fin n → Option ((ℤ × ℤ) × ℤˣ)) := ∏ i, packet9UV_transferAmplitude D L (profile i) (a i)
    let k N (a : Fin n → Option ((ℤ × ℤ) × ℤˣ)) :=
      read N (gaussianCovarianceJointCumulant (C N) fun i => splitAlg (substitute
        ((a i).elim (V N) fun p => I N (packet8UVPlaneWave L p.2 (packet8UVTransfer D L p.1)))))
    let value N := read N (gaussianCovarianceJointCumulant (C N) fun i =>
      splitAlg (substitute ((profile i).elim (V N) (I N))))
    (∀ᶠ N in atTop, ∀ a, ‖A a * k N a‖ ≤ K * ‖A a‖) →
    ∀ (v : (Fin n → Option ((ℤ × ℤ) × ℤˣ)) → ℂ), (∀ a, A a ≠ 0 → Tendsto (fun N => k N a) atTop (𝓝 (v a))) →
      Tendsto value atTop (𝓝 (∑' a, A a * v a)) ∧
      ∀ᶠ N in atTop, ‖value N‖ ≤ K * ∑' a, ‖A a‖ := by
  intro P c profile V I C A k value hBound v hLim
  have hA : Summable (fun a => ‖A a‖) := by
    simpa only [A, norm_prod] using packet9UV_profileTransferWord_summable D hL J d s
  have hv (N : ℤ) : HasSum (fun a => A a * k N a) (value N) := by
    simpa only [k, value, A, map_smul, smul_eq_mul] using
      packet9UV_cumulant_hasSum_cutoffTransfers D hL N profile (read N)
  refine ⟨?_, hBound.mono fun N hN => ?_⟩
  · have hPoint (a : Fin n → Option ((ℤ × ℤ) × ℤˣ)) :
        Tendsto (fun N => A a * k N a) atTop (𝓝 (A a * v a)) := by
      by_cases ha : A a = 0
      · simpa only [ha, zero_mul] using
          (tendsto_const_nhds : Tendsto (fun _ : ℤ => (0 : ℂ)) atTop (𝓝 0))
      · exact (hLim a ha).const_mul (A a)
    exact (tendsto_tsum_of_dominated_convergence (hA.mul_left K) hPoint hBound).congr
      (fun N => (hv N).tsum_eq)
  · have hNabs : Summable fun a => ‖A a * k N a‖ :=
      (hA.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) hN
    rw [← (hv N).tsum_eq, ← hA.tsum_mul_left K]
    exact (norm_tsum_le_tsum_norm hNabs).trans (hNabs.tsum_le_tsum hN (hA.mul_left K))

end TiltedIsing.Impl.RG.Weak51
