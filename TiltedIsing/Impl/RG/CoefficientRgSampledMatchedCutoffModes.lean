-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # The exact retained finite mode sets of the sampled flow -/

public section

namespace TiltedIsing.Impl.RG

/-- Keep exactly the modes where the physical remaining cutoff is
nonzero, including at the ultraviolet restart (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
The geometric radius bound is only used to estimate a shell. -/
@[expose] noncomputable def coefficientRgRetainedCutoffModes {n : ℕ}
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : Fin n → ℝ × ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => adaptedInfraredCutoff D j (q i) ≠ 0)

/-- The original cutoff equals one on its scale-`j) plateau. -/
theorem coefficientRgAdaptedCutoff_eq_one_of_plateau
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (hq : momentumNorm (D.A q) ≤ infraredScale D.shell j) :
    adaptedInfraredCutoff D j q = 1 := by
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  unfold adaptedInfraredCutoff
  rw [D.A.map_smul]
  apply D.shell.chi_one
  change momentumNorm (s⁻¹ • D.A q) ≤ 1
  rwa [show momentumNorm (s⁻¹ • D.A q) = s⁻¹ * momentumNorm (D.A q)
    from momentumNorm_scale (D.A q) s⁻¹ (inv_pos.mpr hs), inv_mul_eq_div, div_le_one hs]

private theorem momentumNorm_lt_of_adaptedCutoff_ne_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (h : adaptedInfraredCutoff D j q ≠ 0) :
    momentumNorm (D.A q) < 2 * infraredScale D.shell j := by
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  by_contra! hq
  apply h
  unfold adaptedInfraredCutoff
  rw [D.A.map_smul]
  apply D.shell.chi_zero
  change 2 ≤ momentumNorm (s⁻¹ • D.A q)
  rwa [show momentumNorm (s⁻¹ • D.A q) = s⁻¹ * momentumNorm (D.A q)
    from momentumNorm_scale (D.A q) s⁻¹ (inv_pos.mpr hs), inv_mul_eq_div, le_div_iff₀ hs]

/-- A mode retained after integration is in the preceding cutoff's
plateau. This is valid independently of the shape of the transition. -/
theorem coefficientRgRetainedCutoffModes_succ_subset {n : ℕ}
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : Fin n → ℝ × ℝ) :
    coefficientRgRetainedCutoffModes D (j + 1) q ⊆ coefficientRgRetainedCutoffModes D j q := by
  classical
  intro i hi
  have hne := (Finset.mem_filter.mp hi).2
  have hq := momentumNorm_lt_of_adaptedCutoff_ne_zero D (j + 1) (q i) hne
  rw [infraredScale_succ D.shell j] at hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [coefficientRgAdaptedCutoff_eq_one_of_plateau D j (q i) (by linarith)]
    exact one_ne_zero⟩

/-- The exact nonzero cutoff set is contained in the geometric active
set used in the winding bounds. -/
theorem coefficientRgRetainedCutoffModes_subset_adaptedActiveModes {n : ℕ}
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : Fin n → ℝ × ℝ) :
    coefficientRgRetainedCutoffModes D j q ⊆ finiteVolumeAdaptedActiveModes D j q := by
  classical
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (momentumNorm_lt_of_adaptedCutoff_ne_zero D j (q i) (Finset.mem_filter.mp hi).2).le⟩

/-- The sampled running covariance vanishes outside the exact retained
upper cutoff. No lower bound on the multiplier's denominator is needed
for this support identity. -/
theorem jetWickAdaptedRunningMultiplier_eq_zero_of_cutoff_eq_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2)
    (a : ℝ × ℝ → ℂ) (Z c : ℂ) (reference : Bool) (q : ℝ × ℝ)
    (h : adaptedInfraredCutoff D j q = 0) :
    jetWickAdaptedRunningMultiplier D j w a Z c reference q = 0 := by
  have hn : adaptedInfraredCutoff D (j + 1) q = 0 := by
    by_contra hn
    have hq := momentumNorm_lt_of_adaptedCutoff_ne_zero D (j + 1) q hn
    rw [infraredScale_succ D.shell j] at hq
    exact one_ne_zero ((coefficientRgAdaptedCutoff_eq_one_of_plateau D j q (by linarith)).symm.trans h)
  simp [jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff, h, hn]

end TiltedIsing.Impl.RG
