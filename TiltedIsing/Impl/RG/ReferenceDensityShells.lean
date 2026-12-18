-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityTorusSetup
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Source scale shells for the torus reference propagator

The shell symbols below are the successive differences of the smooth radial cutoff on the antiperiodic dual torus used in
the proof of Lemma 5.55 [`lem:reference-density-gaussian`]. Their finite sum reconstructs the cutoff propagator;
when the lower endpoint vanishes on the torus mode and the upper endpoint equals one, the shell
symbols form a partition of unity on that mode.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators
open scoped ContDiff

/-- The physical Euclidean momentum of an antiperiodic torus mode. -/
noncomputable def referenceDensityShellMomentum (L : ℝ) (k : ℤ × ℤ) : ℝ × ℝ :=
  referenceDensityPhysicalModeMomentum L k

/-- The shell and finite-mode setup use the same physical momentum map. -/
theorem referenceDensityShellMomentum_eq_physicalModeMomentum (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityShellMomentum L k = referenceDensityPhysicalModeMomentum L k := rfl

/-- The infrared shell index `j_L = floor(log₂(1/L)) - 1`. -/
noncomputable def referenceDensityTorusIRScaleIndex (L : ℝ) : ℤ :=
  Int.floor (Real.logb 2 (L⁻¹)) - 1

/-- The cumulative smooth cutoff at source scale `h` on an antiperiodic torus mode. The radial
profile is `honeycombShellCutoff`, the smooth profile used in the finite torus setup. -/
noncomputable def referenceDensityScaleCutoff (L : ℝ) (h : ℤ) (k : ℤ × ℤ) : ℝ :=
  honeycombShellCutoff ((2 : ℝ) ^ (-h) • referenceDensityShellMomentum L k)

/-- The smooth annular shell at source scale `h`, equal to the difference of consecutive
cumulative cutoffs. -/
noncomputable def referenceDensityShellCutoff (L : ℝ) (h : ℤ) (k : ℤ × ℤ) : ℝ :=
  referenceDensityScaleCutoff L h k - referenceDensityScaleCutoff L (h - 1) k

/-- The chiral dispersion evaluated at a real two-dimensional momentum. -/
noncomputable def referenceDensityShellDispersion (chirality : Bool) (q : ℝ × ℝ) : ℂ :=
  referenceDensityDiracDispersion chirality ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))

/-- The source-scale shell contribution to the torus propagator. -/
noncomputable def referenceDensityShellPropagator (L : ℝ) (h : ℤ) (chirality : Bool)
    (k : ℤ × ℤ) : ℂ :=
  (referenceDensityShellCutoff L h k : ℂ) /
    referenceDensityShellDispersion chirality (referenceDensityShellMomentum L k)

private theorem referenceDensityDyadicScale_pos (h : ℤ) : 0 < (2 : ℝ) ^ (-h) :=
  zpow_pos (by norm_num) _

private theorem referenceDensityDyadicScale_prev (h : ℤ) :
    (2 : ℝ) ^ (-(h - 1)) = 2 * (2 : ℝ) ^ (-h) := by
  have hexp : -(h - 1) = -h + 1 := by omega
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private theorem referenceDensityDyadicScale_norm (h : ℤ) (q : ℝ × ℝ) :
    momentumNorm ((2 : ℝ) ^ (-h) • q) =
      (2 : ℝ) ^ (-h) * momentumNorm q := by
  change momentumNorm ((2 : ℝ) ^ (-h) * q.1, (2 : ℝ) ^ (-h) * q.2) = _
  exact momentumNorm_scale q _ (referenceDensityDyadicScale_pos h)

/-- The concrete smooth radial profile takes values in `[0,1]`. -/
theorem honeycombShellCutoff_mem_unitInterval (q : ℝ × ℝ) :
    0 ≤ honeycombShellCutoff q ∧ honeycombShellCutoff q ≤ 1 := by
  constructor
  · exact Real.smoothTransition.nonneg _
  · exact Real.smoothTransition.le_one _

/-- Every radial shell cutoff is nonnegative. -/
theorem referenceDensityShellCutoff_nonneg (L : ℝ) (h : ℤ) (k : ℤ × ℤ) :
    0 ≤ referenceDensityShellCutoff L h k := by
  unfold referenceDensityShellCutoff referenceDensityScaleCutoff
  apply sub_nonneg.mpr
  apply honeycombShellCutoff_antitone
  change momentumNorm ((2 : ℝ) ^ (-h) * (referenceDensityShellMomentum L k).1,
      (2 : ℝ) ^ (-h) * (referenceDensityShellMomentum L k).2) ≤
    momentumNorm ((2 : ℝ) ^ (-(h - 1)) * (referenceDensityShellMomentum L k).1,
      (2 : ℝ) ^ (-(h - 1)) * (referenceDensityShellMomentum L k).2)
  rw [momentumNorm_scale (referenceDensityShellMomentum L k) _
      (referenceDensityDyadicScale_pos h),
    referenceDensityDyadicScale_prev,
    momentumNorm_scale (referenceDensityShellMomentum L k) _
      (mul_pos (by norm_num) (referenceDensityDyadicScale_pos h))]
  nlinarith [momentumNorm_nonneg (referenceDensityShellMomentum L k),
    referenceDensityDyadicScale_pos h]

/-- A radial shell cutoff has absolute value at most one. -/
theorem referenceDensityShellCutoff_abs_le_one (L : ℝ) (h : ℤ) (k : ℤ × ℤ) :
    |referenceDensityShellCutoff L h k| ≤ 1 := by
  rw [abs_of_nonneg (referenceDensityShellCutoff_nonneg L h k)]
  unfold referenceDensityShellCutoff
  have hfirst := honeycombShellCutoff_mem_unitInterval
    ((2 : ℝ) ^ (-h) • referenceDensityShellMomentum L k)
  have hsecond := honeycombShellCutoff_mem_unitInterval
    ((2 : ℝ) ^ (-(h - 1)) • referenceDensityShellMomentum L k)
  dsimp [referenceDensityScaleCutoff]
  linarith [hfirst.2, hsecond.1]

/-- A nonzero source-scale shell is supported in its dyadic annulus. This is the support fact used to separate shell pairs whose indices are far apart. -/
theorem referenceDensityShellCutoff_ne_zero_support (L : ℝ) (h : ℤ) (k : ℤ × ℤ)
    (hk : referenceDensityShellCutoff L h k ≠ 0) :
    (2 : ℝ) ^ (h - 1) < momentumNorm (referenceDensityShellMomentum L k) ∧
      momentumNorm (referenceDensityShellMomentum L k) < (2 : ℝ) ^ (h + 1) := by
  constructor
  · by_contra hlow
    have hlow' : momentumNorm (referenceDensityShellMomentum L k) ≤ (2 : ℝ) ^ (h - 1) :=
      le_of_not_gt hlow
    have hprevscale : (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (h - 1) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have hprev : momentumNorm
        ((2 : ℝ) ^ (-(h - 1)) • referenceDensityShellMomentum L k) ≤ 1 := by
      rw [referenceDensityDyadicScale_norm]
      calc
        (2 : ℝ) ^ (-(h - 1)) * momentumNorm (referenceDensityShellMomentum L k) ≤
            (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (h - 1) :=
              mul_le_mul_of_nonneg_left hlow' (le_of_lt (zpow_pos (by norm_num) _))
        _ = 1 := hprevscale
    have hcurrscale : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h - 1) ≤ 1 := by
      have hp := referenceDensityDyadicScale_prev h
      have hprod : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h - 1) = 1 / 2 := by
        calc
          _ = ((2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (h - 1)) / 2 := by
            rw [hp]
            ring
          _ = 1 / 2 := by rw [hprevscale]
      rw [hprod]
      norm_num
    have hcurr : momentumNorm
        ((2 : ℝ) ^ (-h) • referenceDensityShellMomentum L k) ≤ 1 := by
      rw [referenceDensityDyadicScale_norm]
      exact (mul_le_mul_of_nonneg_left hlow' (le_of_lt (zpow_pos (by norm_num) _))).trans
        (by simpa [mul_comm] using hcurrscale)
    have hfirst := honeycombShellCutoff_one _ hcurr
    have hsecond := honeycombShellCutoff_one _ hprev
    apply hk
    unfold referenceDensityShellCutoff referenceDensityScaleCutoff
    rw [hfirst, hsecond]
    simp
  · by_contra hhigh
    have hhigh' : (2 : ℝ) ^ (h + 1) ≤
        momentumNorm (referenceDensityShellMomentum L k) := le_of_not_gt hhigh
    have hscale : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h + 1) = 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have hcurr : 2 ≤ momentumNorm
        ((2 : ℝ) ^ (-h) • referenceDensityShellMomentum L k) := by
      rw [referenceDensityDyadicScale_norm]
      calc
        2 = (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h + 1) := hscale.symm
        _ ≤ (2 : ℝ) ^ (-h) * momentumNorm (referenceDensityShellMomentum L k) :=
          mul_le_mul_of_nonneg_left hhigh' (le_of_lt (zpow_pos (by norm_num) _))
    have hzero := honeycombShellCutoff_zero _ hcurr
    have hnonneg := honeycombShellCutoff_mem_unitInterval
      ((2 : ℝ) ^ (-(h - 1)) • referenceDensityShellMomentum L k)
    have hcut : referenceDensityShellCutoff L h k ≤ 0 := by
      unfold referenceDensityShellCutoff referenceDensityScaleCutoff
      rw [hzero]
      exact sub_nonpos.mpr hnonneg.1
    exact hk (le_antisymm hcut (referenceDensityShellCutoff_nonneg L h k))

/-- The cutoff torus propagator at scale `N`, before restricting to its finite support. -/
noncomputable def referenceDensityScalePropagator (L : ℝ) (N : ℤ) (chirality : Bool)
    (k : ℤ × ℤ) : ℂ :=
  (referenceDensityScaleCutoff L N k : ℂ) /
    referenceDensityShellDispersion chirality (referenceDensityShellMomentum L k)

/-- Consecutive smooth shell cutoffs telescope to the difference of their endpoint cutoffs. -/
theorem referenceDensityShellCutoff_sum_range (L : ℝ) (k : ℤ × ℤ)
    (h₀ : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellCutoff L (h₀ + (i : ℤ)) k) =
      referenceDensityScaleCutoff L (h₀ + (n : ℤ) - 1) k -
        referenceDensityScaleCutoff L (h₀ - 1) k := by
  induction n with
  | zero => simp [referenceDensityShellCutoff]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [referenceDensityShellCutoff]
      rw [show h₀ + ((n + 1 : ℕ) : ℤ) - 1 = h₀ + (n : ℤ) by omega]
      rw [show h₀ + (n : ℤ) - 1 = h₀ - 1 + (n : ℤ) by omega]
      ring

/-- Smoothness of every cumulative torus cutoff, inherited from the radial profile. -/
theorem referenceDensityScaleCutoff_contDiff (L : ℝ) (h : ℤ) :
    ContDiff ℝ ∞ (fun k : ℝ × ℝ =>
      honeycombShellCutoff ((2 : ℝ) ^ (-h) • ((2 * Real.pi / L) • k))) := by
  have hlin : ContDiff ℝ ∞
      (fun k : ℝ × ℝ => (2 : ℝ) ^ (-h) • ((2 * Real.pi / L) • k)) := by
    fun_prop
  exact honeycombShellCutoff_contDiff.comp hlin

/-- Smoothness of each annular shell cutoff. -/
theorem referenceDensityShellCutoff_contDiff (L : ℝ) (h : ℤ) :
    ContDiff ℝ ∞ (fun k : ℝ × ℝ =>
      honeycombShellCutoff ((2 : ℝ) ^ (-h) • ((2 * Real.pi / L) • k)) -
        honeycombShellCutoff ((2 : ℝ) ^ (-(h - 1)) • ((2 * Real.pi / L) • k))) := by
  have h₁ : ContDiff ℝ ∞
      (fun k : ℝ × ℝ => (2 : ℝ) ^ (-h) • ((2 * Real.pi / L) • k)) := by
    fun_prop
  have h₂ : ContDiff ℝ ∞
      (fun k : ℝ × ℝ => (2 : ℝ) ^ (-(h - 1)) • ((2 * Real.pi / L) • k)) := by
    fun_prop
  exact (honeycombShellCutoff_contDiff.comp h₁).sub
    (honeycombShellCutoff_contDiff.comp h₂)

/-- The finite shell sum reconstructs the cutoff propagator when the lower infrared cutoff
vanishes on the torus mode. -/
theorem referenceDensityShellPropagator_sum_eq_scalePropagator
    (L : ℝ) (k : ℤ × ℤ) (chirality : Bool) (h₀ : ℤ) (n : ℕ)
    (hIR : referenceDensityScaleCutoff L (h₀ - 1) k = 0) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellPropagator L (h₀ + (i : ℤ)) chirality k) =
      referenceDensityScalePropagator L (h₀ + (n : ℤ) - 1) chirality k := by
  simp_rw [referenceDensityShellPropagator, referenceDensityScalePropagator]
  rw [← Finset.sum_div]
  have hsum := referenceDensityShellCutoff_sum_range L k h₀ n
  have hsum' :
      (∑ i ∈ Finset.range n,
        (referenceDensityShellCutoff L (h₀ + (i : ℤ)) k : ℂ)) =
      ((referenceDensityScaleCutoff L (h₀ + (n : ℤ) - 1) k -
        referenceDensityScaleCutoff L (h₀ - 1) k : ℝ) : ℂ) := by
    exact_mod_cast hsum
  rw [hsum']
  have hendpoint :
      ((referenceDensityScaleCutoff L (h₀ + (n : ℤ) - 1) k -
        referenceDensityScaleCutoff L (h₀ - 1) k : ℝ) : ℂ) =
        (referenceDensityScaleCutoff L (h₀ + (n : ℤ) - 1) k : ℂ) := by
    rw [hIR]
    simp
  rw [hendpoint]

/-- On a torus mode whose lower cutoff vanishes and whose upper cutoff is one, the source-scale
shell symbols sum to one. This is the partition-of-unity clause of the torus decomposition. -/
theorem referenceDensityShellCutoff_sum_eq_one
    (L : ℝ) (k : ℤ × ℤ) (h₀ : ℤ) (n : ℕ)
    (hIR : referenceDensityScaleCutoff L (h₀ - 1) k = 0)
    (hUV : referenceDensityScaleCutoff L (h₀ + (n : ℤ) - 1) k = 1) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellCutoff L (h₀ + (i : ℤ)) k) = 1 := by
  rw [referenceDensityShellCutoff_sum_range, hIR, hUV]
  norm_num

/-! ### Source-scale torus shell decomposition

The source development consists of these compiled statements:

```lean
theorem referenceDensityShellPropagator_sum_eq_scalePropagator
    (L : ℝ) (k : ℤ × ℤ) (chirality : Bool) (h₀ : ℤ) (n : ℕ)
    (hIR : referenceDensityScaleCutoff L (h₀ - 1) k = 0) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellPropagator L (h₀ + (i : ℤ)) chirality k) =
      referenceDensityScalePropagator L (h₀ + (n : ℤ) - 1) chirality k

theorem referenceDensityShellCutoff_sum_eq_one
    (L : ℝ) (k : ℤ × ℤ) (h₀ : ℤ) (n : ℕ)
    (hIR : referenceDensityScaleCutoff L (h₀ - 1) k = 0)
    (hUV : referenceDensityScaleCutoff L (h₀ + (n : ℤ) - 1) k = 1) :
    (∑ i ∈ Finset.range n,
      referenceDensityShellCutoff L (h₀ + (i : ℤ)) k) = 1
```

- Torus mode and physical scale: `L` and `k` specify the antiperiodic torus momentum.
- Chirality: `chirality` chooses the adapted Dirac dispersion.
- Scale window: `h₀` is the lower source scale and `n` counts the included shells.
- Infrared index: the source choice is `referenceDensityTorusIRScaleIndex L`; the endpoint
  hypotheses record its vanishing on the antiperiodic mode and the upper cutoff value.
- Infrared endpoint: `hIR` says the cutoff below the window vanishes on this torus mode.
- Upper endpoint: `hUV` says the cumulative cutoff at the top of the window is one; it is only
  needed for the partition-of-unity form.
- Conclusion: the shell propagators reconstruct the UV-cutoff propagator, and their cutoff
  weights sum to one under both endpoint conditions.
- This is the shell decomposition; the per-shell bubble estimates
  and the uniform mixed-cutoff sum are separate obligations.
 -/

/-! ### Supporting statement — shell support

```lean
theorem referenceDensityShellCutoff_ne_zero_support (L : ℝ) (h : ℤ) (k : ℤ × ℤ)
    (hk : referenceDensityShellCutoff L h k ≠ 0) :
    (2 : ℝ) ^ (h - 1) < momentumNorm (referenceDensityShellMomentum L k) ∧
      momentumNorm (referenceDensityShellMomentum L k) < (2 : ℝ) ^ (h + 1)
```

- Scale: `h` selects the dyadic shell.
- Carrier: `referenceDensityShellMomentum` is the shared physical antiperiodic momentum.
- Conclusion: nonzero shell weight forces the mode into the annulus `[2^(h-1), 2^(h+1)]`.
  This is the support input for the scale-separation cases.
 -/

end TiltedIsing.Impl.RG
