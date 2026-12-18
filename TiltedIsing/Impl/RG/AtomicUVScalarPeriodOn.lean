-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import TiltedIsing.Impl.RG.UVSupportedProfilePeriod

/-! # UV scalar cutoff interchange on a reference chart -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter TiltedIsing.Impl.Reference
open scoped NNReal SchwartzMap Topology

/-- On a fixed reference chart one disc works for the scalar germs and cutoff
interchange of all Fourier-supported lists at all sufficiently large periods. -/
theorem packet9UVScalar_eventually_analytic_and_cutoffLimit_of_supported
    (D : AdaptedInfraredCutoffData) :
    ∃ R : ℝ≥0, 0 < R ∧
      ∀ {m : ℕ} {r : ℝ} {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)},
        Packet9FourierSupportedIn r J → ∀ g : ℝ, ‖(g : ℂ)‖₊ < R →
        ∀ᶠ L : ℝ in atTop,
          AnalyticAt ℂ (packet9UVScalarFun D g J L) 0 ∧
          Tendsto (packet9UVScalarDFAt D g J L) atTop (𝓝 (packet9UVScalarAt D g J L)) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1/64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 1000]
  obtain ⟨R, hR, hGerm⟩ := packet9UV_supportedProfile_periodUniform D ε hε hsmall
  refine ⟨R, hR, ?_⟩
  intro m r J hJ g hg
  have hs : 0 < packet7InitialRadius D / 2 := by
    unfold packet7InitialRadius
    exact div_pos (div_pos (mul_pos (by norm_num) D.shell.dStar.property)
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))) (by norm_num)
  filter_upwards [eventually_ge_atTop (max 1 (1 / (packet7InitialRadius D / 2)))] with L hL
  have hLpos : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have hSize : 1 ≤ (packet7InitialRadius D / 2) * L := by
    rw [mul_comm, ← div_le_iff₀ hs]
    exact (le_max_right _ _).trans hL
  exact (hGerm hLpos hSize hJ (packet9InitialDensity D g) (g : ℂ) hg).imp_right And.left

/-- After the fixed-period cutoff interchange, convergence of the
derivative-first period values gives the UV-first plane limit. -/
theorem packet9PlaneUVLimit_of_cutoffInterchange_and_derivativeFirstPeriod
    {D : AdaptedInfraredCutoffData} {g : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)} {u : ℂ}
    (hCut : ∀ᶠ L : ℝ in atTop,
      Tendsto (packet9UVScalarDFAt D g J L) atTop (𝓝 (packet9UVScalarAt D g J L)))
    (hPlane : Tendsto (packet9UVScalarDFLim D g J) atTop (𝓝 u)) :
    Packet9PlaneUVLimit D g J := by
  have hEq : packet9UVScalarDFLim D g J =ᶠ[atTop] packet9UVScalarAt D g J :=
    hCut.mono fun _ h => h.limUnder_eq
  have h := hPlane.congr' hEq
  unfold Packet9PlaneUVLimit
  rw [packet9PlaneUVScalar_eq_limUnder, h.limUnder_eq]
  exact h

end TiltedIsing.Impl.RG.Weak51
