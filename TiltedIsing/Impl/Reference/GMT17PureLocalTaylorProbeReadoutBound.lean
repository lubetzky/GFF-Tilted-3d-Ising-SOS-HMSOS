-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerGain
import TiltedIsing.Impl.Reference.GMT17PureLocalTreeVertex

/-! # Taylor gain for the actual sampled Fourier probes

The chirality and color restrictions of the finite jet probes only
remove entries. The remaining entries have the exact Fourier
normalization, and the alternating readout retains the derivative gain.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

/-- One Fourier entry of the actual jet probe has the Taylor multiplier
bound with the physical factor (L^{-2}). -/
theorem norm_taylorJetProbe_le (c0 L : ℝ) (N : ℕ) (plus : Bool) (s : TaylorJetSite N)
    (j : Fin (irDim c0 L)) :
    ‖taylorJetProbe c0 L N plus (taylorJetEquiv N s) j‖ ≤
      (L^2)⁻¹ * ‖taylorJetMultiplier s.2 (adaptedMode L ((irEquiv c0 L).symm j).1.1)‖ := by
  unfold taylorJetProbe
  simp only [Equiv.symm_apply_apply, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  by_cases hw : ((irEquiv c0 L).symm j).2 = s.1.2
  · cases plus <;> simp [probeBlack, probeWhite, hw, norm_probeCoeff]
  · cases plus <;> simp [probeBlack, probeWhite, hw, inv_nonneg.mpr (sq_nonneg L)]

/-- The color- and chirality-restricted probe determinant at the corner
modes keeps the derivative gain of the retained word. -/
theorem norm_taylorCornerProbe_det_le_of_gain (c0 : ℝ) {L : ℝ} (hL : 0 < L)
    (N k : ℕ) (hsize : 2 * Real.pi * (2 : ℝ)^k ≤ L) {m : ℕ}
    (site : Fin m → TaylorJetSite N) (plus outPlus : Fin m → Bool)
    (mode : Fin m → Fin (irDim c0 L))
    (hn : ∀ j, ((irEquiv c0 L).symm (mode j)).1.1 ∈
      ({(0, 0), (-1, 0), (0, -1), (-1, -1)} : Finset (ℤ × ℤ)))
    (gain : ℕ) (hg : gain ≤ ∑ i, taylorJetDegree (site i).2) :
    let F : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
      if plus i = outPlus j then taylorJetProbe c0 L N (plus i) (taylorJetEquiv N (site i)) (mode j) else 0
    ‖F.det‖ ≤ (m.factorial : ℝ) * ((L^2)⁻¹)^m *
      ((((2 : ℝ)^k)⁻¹)^(∑ i, taylorJetDegree (site i).2) * (2 * Real.pi * 2^k / L)^gain) := by
  intro F
  have hA : 0 ≤ (L^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  apply norm_taylorCornerReadout_det_le_of_gain hL k hsize F
    (fun _ j => ((irEquiv c0 L).symm (mode j)).1.1) (fun i => (site i).2)
    (fun _ j => hn j) hA _ gain hg
  intro i j
  by_cases h : plus i = outPlus j
  · simpa only [F, Matrix.of_apply, h, ite_true] using norm_taylorJetProbe_le c0 L N (plus i) (site i) (mode j)
  · simp only [F, Matrix.of_apply, h, ite_false, norm_zero]
    exact mul_nonneg hA (norm_nonneg _)

end TiltedIsing.Impl.Reference.GMT20Parameters
