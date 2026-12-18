-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityShells
public import TiltedIsing.Impl.RG.ReferenceLatticeSquareInstance
import Mathlib.Tactic

/-!
# Source scale shells for a general momentum map

The shell layer of `ReferenceDensityShells.lean` depends on the torus only through the momentum
map `k ↦ q_k` of the antiperiodic modes. This file restates it for an arbitrary momentum map
`q: ℤ × ℤ → ℝ × ℝ`: the cumulative cutoff `χ(2^{-h} q_k)`, the shells, the shell and scale
propagators, their bounds, supports, smoothness and telescoping identities. The general lattice
`ℝ²/Bℤ²` is the instance `q = referenceLatticeModeMomentum B` (`referenceLatticeTorusScaleCutoff`
etc.), and the square torus is the instance `q = referenceDensityShellMomentum L`, by `rfl`
(`referenceDensityScaleCutoff_eq_lattice`, …) at the honeycomb profile. The radial profile is the
admissible profile `χ : ReferenceLatticeProfile`; the square instance uses
`referenceLatticeHoneycombProfile` (`χ = honeycombShellCutoff`). The chiral dispersion
`referenceDensityShellDispersion` and the infrared index `referenceDensityTorusIRScaleIndex` do not
involve the torus shape and are used from
`ReferenceDensityShells.lean` unchanged.

Source: the proof of Lemma 5.55 [`lem:reference-density-gaussian`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators
open scoped ContDiff

/-- The cumulative smooth cutoff `χ(2^{-h} q_k)` at source scale `h` on an antiperiodic torus mode,
for an admissible radial profile `χ`. -/
noncomputable def referenceLatticeScaleCutoff (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ)
    (h : ℤ) (k : ℤ × ℤ) : ℝ :=
  χ.chi ((2 : ℝ) ^ (-h) • q k)

/-- The smooth annular shell at source scale `h`, equal to the difference of consecutive
cumulative cutoffs. -/
noncomputable def referenceLatticeShellCutoff (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ)
    (h : ℤ) (k : ℤ × ℤ) : ℝ :=
  referenceLatticeScaleCutoff χ q h k - referenceLatticeScaleCutoff χ q (h - 1) k

/-- The source-scale shell contribution to the torus propagator. -/
noncomputable def referenceLatticeShellPropagator (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ)
    (h : ℤ) (chirality : Bool)
    (k : ℤ × ℤ) : ℂ :=
  (referenceLatticeShellCutoff χ q h k : ℂ) /
    referenceDensityShellDispersion chirality (q k)

private theorem referenceLatticeDyadicScale_pos (h : ℤ) : 0 < (2 : ℝ) ^ (-h) :=
  zpow_pos (by norm_num) _

private theorem referenceLatticeDyadicScale_prev (h : ℤ) :
    (2 : ℝ) ^ (-(h - 1)) = 2 * (2 : ℝ) ^ (-h) := by
  have hexp : -(h - 1) = -h + 1 := by omega
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private theorem referenceLatticeDyadicScale_norm (h : ℤ) (q : ℝ × ℝ) :
    momentumNorm ((2 : ℝ) ^ (-h) • q) =
      (2 : ℝ) ^ (-h) * momentumNorm q := by
  change momentumNorm ((2 : ℝ) ^ (-h) * q.1, (2 : ℝ) ^ (-h) * q.2) = _
  exact momentumNorm_scale q _ (referenceLatticeDyadicScale_pos h)

/-- Every radial shell cutoff is nonnegative. -/
theorem referenceLatticeShellCutoff_nonneg (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (h : ℤ)
    (k : ℤ × ℤ) :
    0 ≤ referenceLatticeShellCutoff χ q h k := by
  unfold referenceLatticeShellCutoff referenceLatticeScaleCutoff
  apply sub_nonneg.mpr
  apply χ.chi_antitone
  change momentumNorm ((2 : ℝ) ^ (-h) * (q k).1,
      (2 : ℝ) ^ (-h) * (q k).2) ≤
    momentumNorm ((2 : ℝ) ^ (-(h - 1)) * (q k).1,
      (2 : ℝ) ^ (-(h - 1)) * (q k).2)
  rw [momentumNorm_scale (q k) _
      (referenceLatticeDyadicScale_pos h),
    referenceLatticeDyadicScale_prev,
    momentumNorm_scale (q k) _
      (mul_pos (by norm_num) (referenceLatticeDyadicScale_pos h))]
  nlinarith [momentumNorm_nonneg (q k),
    referenceLatticeDyadicScale_pos h]

/-- A radial shell cutoff has absolute value at most one. -/
theorem referenceLatticeShellCutoff_abs_le_one (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ)
    (h : ℤ) (k : ℤ × ℤ) :
    |referenceLatticeShellCutoff χ q h k| ≤ 1 := by
  rw [abs_of_nonneg (referenceLatticeShellCutoff_nonneg χ q h k)]
  unfold referenceLatticeShellCutoff
  have hfirst := χ.chi_mem_unitInterval
    ((2 : ℝ) ^ (-h) • q k)
  have hsecond := χ.chi_mem_unitInterval
    ((2 : ℝ) ^ (-(h - 1)) • q k)
  dsimp [referenceLatticeScaleCutoff]
  linarith [hfirst.2, hsecond.1]

/-- A nonzero source-scale shell is supported in its dyadic annulus. This is the support fact used to separate shell pairs whose indices are far apart. -/
theorem referenceLatticeShellCutoff_ne_zero_support (χ : ReferenceLatticeProfile)
    (q : ℤ × ℤ → ℝ × ℝ) (h : ℤ) (k : ℤ × ℤ)
    (hk : referenceLatticeShellCutoff χ q h k ≠ 0) :
    (2 : ℝ) ^ (h - 1) < momentumNorm (q k) ∧
      momentumNorm (q k) < (2 : ℝ) ^ (h + 1) := by
  constructor
  · by_contra hlow
    have hlow' : momentumNorm (q k) ≤ (2 : ℝ) ^ (h - 1) :=
      le_of_not_gt hlow
    have hprevscale : (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (h - 1) = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have hprev : momentumNorm
        ((2 : ℝ) ^ (-(h - 1)) • q k) ≤ 1 := by
      rw [referenceLatticeDyadicScale_norm]
      calc
        (2 : ℝ) ^ (-(h - 1)) * momentumNorm (q k) ≤
            (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (h - 1) :=
              mul_le_mul_of_nonneg_left hlow' (le_of_lt (zpow_pos (by norm_num) _))
        _ = 1 := hprevscale
    have hcurrscale : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h - 1) ≤ 1 := by
      have hp := referenceLatticeDyadicScale_prev h
      have hprod : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h - 1) = 1 / 2 := by
        calc
          _ = ((2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (h - 1)) / 2 := by
            rw [hp]
            ring
          _ = 1 / 2 := by rw [hprevscale]
      rw [hprod]
      norm_num
    have hcurr : momentumNorm
        ((2 : ℝ) ^ (-h) • q k) ≤ 1 := by
      rw [referenceLatticeDyadicScale_norm]
      exact (mul_le_mul_of_nonneg_left hlow' (le_of_lt (zpow_pos (by norm_num) _))).trans
        (by simpa [mul_comm] using hcurrscale)
    have hfirst := χ.chi_one _ hcurr
    have hsecond := χ.chi_one _ hprev
    apply hk
    unfold referenceLatticeShellCutoff referenceLatticeScaleCutoff
    rw [hfirst, hsecond]
    simp
  · by_contra hhigh
    have hhigh' : (2 : ℝ) ^ (h + 1) ≤
        momentumNorm (q k) := le_of_not_gt hhigh
    have hscale : (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h + 1) = 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp
    have hcurr : 2 ≤ momentumNorm
        ((2 : ℝ) ^ (-h) • q k) := by
      rw [referenceLatticeDyadicScale_norm]
      calc
        2 = (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (h + 1) := hscale.symm
        _ ≤ (2 : ℝ) ^ (-h) * momentumNorm (q k) :=
          mul_le_mul_of_nonneg_left hhigh' (le_of_lt (zpow_pos (by norm_num) _))
    have hzero := χ.chi_zero _ hcurr
    have hnonneg := χ.chi_mem_unitInterval
      ((2 : ℝ) ^ (-(h - 1)) • q k)
    have hcut : referenceLatticeShellCutoff χ q h k ≤ 0 := by
      unfold referenceLatticeShellCutoff referenceLatticeScaleCutoff
      rw [hzero]
      exact sub_nonpos.mpr hnonneg.1
    exact hk (le_antisymm hcut (referenceLatticeShellCutoff_nonneg χ q h k))

/-- The cutoff torus propagator at scale `N`, before restricting to its finite support. -/
noncomputable def referenceLatticeScalePropagator (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ)
    (N : ℤ) (chirality : Bool)
    (k : ℤ × ℤ) : ℂ :=
  (referenceLatticeScaleCutoff χ q N k : ℂ) /
    referenceDensityShellDispersion chirality (q k)

/-- Consecutive smooth shell cutoffs telescope to the difference of their endpoint cutoffs. -/
theorem referenceLatticeShellCutoff_sum_range (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ)
    (k : ℤ × ℤ)
    (h₀ : ℤ) (n : ℕ) :
    (∑ i ∈ Finset.range n,
      referenceLatticeShellCutoff χ q (h₀ + (i : ℤ)) k) =
      referenceLatticeScaleCutoff χ q (h₀ + (n : ℤ) - 1) k -
        referenceLatticeScaleCutoff χ q (h₀ - 1) k := by
  induction n with
  | zero => simp [referenceLatticeShellCutoff]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [referenceLatticeShellCutoff]
      rw [show h₀ + ((n + 1 : ℕ) : ℤ) - 1 = h₀ + (n : ℤ) by omega]
      rw [show h₀ + (n : ℤ) - 1 = h₀ - 1 + (n : ℤ) by omega]
      ring

/-- Smoothness of the cumulative cutoff in momentum space, `v ↦ χ(2^{-h} v)`. On the square torus
the mode coordinate enters through the linear map `(2π/L)•`; on `ℝ²/Bℤ²` through `2πB^{-T}`; in
both cases smoothness follows by composition with a continuous linear map. -/
theorem referenceLatticeScaleCutoff_momentum_contDiff (χ : ReferenceLatticeProfile) (h : ℤ) :
    ContDiff ℝ ∞ (fun v : ℝ × ℝ => χ.chi ((2 : ℝ) ^ (-h) • v)) := by
  have hlin : ContDiff ℝ ∞ (fun v : ℝ × ℝ => (2 : ℝ) ^ (-h) • v) := by
    fun_prop
  exact χ.chi_contDiff.comp hlin

/-- Smoothness of each annular shell cutoff in momentum space. -/
theorem referenceLatticeShellCutoff_momentum_contDiff (χ : ReferenceLatticeProfile) (h : ℤ) :
    ContDiff ℝ ∞ (fun v : ℝ × ℝ =>
      χ.chi ((2 : ℝ) ^ (-h) • v) -
        χ.chi ((2 : ℝ) ^ (-(h - 1)) • v)) :=
  (referenceLatticeScaleCutoff_momentum_contDiff χ h).sub
    (referenceLatticeScaleCutoff_momentum_contDiff χ (h - 1))

/-- Smoothness of the cumulative cutoff in any linear mode coordinate `c ↦ χ(2^{-h} M c)`. -/
theorem referenceLatticeScaleCutoff_linear_contDiff (χ : ReferenceLatticeProfile)
    (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (h : ℤ) :
    ContDiff ℝ ∞ (fun c : ℝ × ℝ => χ.chi ((2 : ℝ) ^ (-h) • M c)) :=
  (referenceLatticeScaleCutoff_momentum_contDiff χ h).comp M.contDiff

/-- Smoothness of each annular shell cutoff in any linear mode coordinate. -/
theorem referenceLatticeShellCutoff_linear_contDiff (χ : ReferenceLatticeProfile)
    (M : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (h : ℤ) :
    ContDiff ℝ ∞ (fun c : ℝ × ℝ =>
      χ.chi ((2 : ℝ) ^ (-h) • M c) -
        χ.chi ((2 : ℝ) ^ (-(h - 1)) • M c)) :=
  (referenceLatticeShellCutoff_momentum_contDiff χ h).comp M.contDiff

/-- The finite shell sum reconstructs the cutoff propagator when the lower infrared cutoff
vanishes on the torus mode. -/
theorem referenceLatticeShellPropagator_sum_eq_scalePropagator
    (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (k : ℤ × ℤ) (chirality : Bool) (h₀ : ℤ)
    (n : ℕ)
    (hIR : referenceLatticeScaleCutoff χ q (h₀ - 1) k = 0) :
    (∑ i ∈ Finset.range n,
      referenceLatticeShellPropagator χ q (h₀ + (i : ℤ)) chirality k) =
      referenceLatticeScalePropagator χ q (h₀ + (n : ℤ) - 1) chirality k := by
  simp_rw [referenceLatticeShellPropagator, referenceLatticeScalePropagator]
  rw [← Finset.sum_div]
  have hsum := referenceLatticeShellCutoff_sum_range χ q k h₀ n
  have hsum' :
      (∑ i ∈ Finset.range n,
        (referenceLatticeShellCutoff χ q (h₀ + (i : ℤ)) k : ℂ)) =
      ((referenceLatticeScaleCutoff χ q (h₀ + (n : ℤ) - 1) k -
        referenceLatticeScaleCutoff χ q (h₀ - 1) k : ℝ) : ℂ) := by
    exact_mod_cast hsum
  rw [hsum']
  have hendpoint :
      ((referenceLatticeScaleCutoff χ q (h₀ + (n : ℤ) - 1) k -
        referenceLatticeScaleCutoff χ q (h₀ - 1) k : ℝ) : ℂ) =
        (referenceLatticeScaleCutoff χ q (h₀ + (n : ℤ) - 1) k : ℂ) := by
    rw [hIR]
    simp
  rw [hendpoint]

/-- On a torus mode whose lower cutoff vanishes and whose upper cutoff is one, the source-scale
shell symbols sum to one. This is the partition-of-unity clause of the torus decomposition. -/
theorem referenceLatticeShellCutoff_sum_eq_one
    (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (k : ℤ × ℤ) (h₀ : ℤ) (n : ℕ)
    (hIR : referenceLatticeScaleCutoff χ q (h₀ - 1) k = 0)
    (hUV : referenceLatticeScaleCutoff χ q (h₀ + (n : ℤ) - 1) k = 1) :
    (∑ i ∈ Finset.range n,
      referenceLatticeShellCutoff χ q (h₀ + (i : ℤ)) k) = 1 := by
  rw [referenceLatticeShellCutoff_sum_range, hIR, hUV]
  norm_num

/-! ### Source-scale torus shell decomposition

The source development consists of these compiled statements:

```lean
theorem referenceLatticeShellPropagator_sum_eq_scalePropagator
    (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (k : ℤ × ℤ) (chirality : Bool) (h₀ : ℤ)
    (n : ℕ)
    (hIR : referenceLatticeScaleCutoff χ q (h₀ - 1) k = 0) :
    (∑ i ∈ Finset.range n,
      referenceLatticeShellPropagator χ q (h₀ + (i : ℤ)) chirality k) =
      referenceLatticeScalePropagator χ q (h₀ + (n : ℤ) - 1) chirality k

theorem referenceLatticeShellCutoff_sum_eq_one
    (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (k : ℤ × ℤ) (h₀ : ℤ) (n : ℕ)
    (hIR : referenceLatticeScaleCutoff χ q (h₀ - 1) k = 0)
    (hUV : referenceLatticeScaleCutoff χ q (h₀ + (n : ℤ) - 1) k = 1) :
    (∑ i ∈ Finset.range n,
      referenceLatticeShellCutoff χ q (h₀ + (i : ℤ)) k) = 1
```

- Torus mode and physical scale: `q` and `k` specify the antiperiodic torus momentum.
- Chirality: `chirality` chooses the adapted Dirac dispersion.
- Scale window: `h₀` is the lower source scale and `n` counts the included shells.
- Infrared index: the source choice is `referenceDensityTorusIRScaleIndex q`; the endpoint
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
theorem referenceLatticeShellCutoff_ne_zero_support (χ : ReferenceLatticeProfile)
    (q : ℤ × ℤ → ℝ × ℝ) (h : ℤ) (k : ℤ × ℤ)
    (hk : referenceLatticeShellCutoff χ q h k ≠ 0) :
    (2 : ℝ) ^ (h - 1) < momentumNorm (q k) ∧
      momentumNorm (q k) < (2 : ℝ) ^ (h + 1)
```

- Scale: `h` selects the dyadic shell.
- Carrier: `referenceDensityShellMomentum` is the shared physical antiperiodic momentum.
- Conclusion: nonzero shell weight forces the mode into the annulus `[2^(h-1), 2^(h+1)]`.
  This is the support input for the scale-separation cases.
 -/


/-! ### Instances: the lattice `ℝ²/Bℤ²` and the square torus -/

/-- The cumulative cutoff at source scale `h` on `ℝ²/Bℤ²`. -/
noncomputable abbrev referenceLatticeTorusScaleCutoff (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (h : ℤ)
    (k : ℤ × ℤ) : ℝ :=
  referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum B) h k

/-- The annular shell at source scale `h` on `ℝ²/Bℤ²`. -/
noncomputable abbrev referenceLatticeTorusShellCutoff (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (h : ℤ)
    (k : ℤ × ℤ) : ℝ :=
  referenceLatticeShellCutoff χ (referenceLatticeModeMomentum B) h k

/-- The shell propagator at source scale `h` on `ℝ²/Bℤ²`. -/
noncomputable abbrev referenceLatticeTorusShellPropagator (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (h : ℤ)
    (chirality : Bool) (k : ℤ × ℤ) : ℂ :=
  referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k

/-- The scale propagator at source scale `N` on `ℝ²/Bℤ²`. -/
noncomputable abbrev referenceLatticeTorusScalePropagator (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℤ)
    (chirality : Bool) (k : ℤ × ℤ) : ℂ :=
  referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B) N chirality k

theorem referenceDensityScaleCutoff_eq_lattice (L : ℝ) (h : ℤ) (k : ℤ × ℤ) :
    referenceDensityScaleCutoff L h k =
      referenceLatticeScaleCutoff referenceLatticeHoneycombProfile
        (referenceDensityShellMomentum L) h k := rfl

theorem referenceDensityShellCutoff_eq_lattice (L : ℝ) (h : ℤ) (k : ℤ × ℤ) :
    referenceDensityShellCutoff L h k =
      referenceLatticeShellCutoff referenceLatticeHoneycombProfile
        (referenceDensityShellMomentum L) h k := rfl

theorem referenceDensityShellPropagator_eq_lattice (L : ℝ) (h : ℤ) (chirality : Bool)
    (k : ℤ × ℤ) :
    referenceDensityShellPropagator L h chirality k =
      referenceLatticeShellPropagator referenceLatticeHoneycombProfile
        (referenceDensityShellMomentum L) h chirality k := rfl

theorem referenceDensityScalePropagator_eq_lattice (L : ℝ) (N : ℤ) (chirality : Bool)
    (k : ℤ × ℤ) :
    referenceDensityScalePropagator L N chirality k =
      referenceLatticeScalePropagator referenceLatticeHoneycombProfile
        (referenceDensityShellMomentum L) N chirality k := rfl

/-- At `B = L • 1` the lattice momentum map is the square shell momentum map. -/
theorem referenceLatticeModeMomentum_smul_one_eq_shellMomentum {L : ℝ} (hL : L ≠ 0) :
    referenceLatticeModeMomentum (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      referenceDensityShellMomentum L :=
  funext fun k => referenceLatticeModeMomentum_smul_one_eq hL k

theorem referenceLatticeTorusScaleCutoff_smul_one_eq {L : ℝ} (hL : L ≠ 0) (h : ℤ) (k : ℤ × ℤ) :
    referenceLatticeTorusScaleCutoff referenceLatticeHoneycombProfile (L • 1) h k =
      referenceDensityScaleCutoff L h k := by
  rw [referenceLatticeTorusScaleCutoff, referenceLatticeModeMomentum_smul_one_eq_shellMomentum hL]
  rfl

theorem referenceLatticeTorusShellCutoff_smul_one_eq {L : ℝ} (hL : L ≠ 0) (h : ℤ) (k : ℤ × ℤ) :
    referenceLatticeTorusShellCutoff referenceLatticeHoneycombProfile (L • 1) h k =
      referenceDensityShellCutoff L h k := by
  rw [referenceLatticeTorusShellCutoff, referenceLatticeModeMomentum_smul_one_eq_shellMomentum hL]
  rfl

theorem referenceLatticeTorusShellPropagator_smul_one_eq {L : ℝ} (hL : L ≠ 0) (h : ℤ)
    (chirality : Bool) (k : ℤ × ℤ) :
    referenceLatticeTorusShellPropagator referenceLatticeHoneycombProfile (L • 1) h chirality k =
      referenceDensityShellPropagator L h chirality k := by
  rw [referenceLatticeTorusShellPropagator,
    referenceLatticeModeMomentum_smul_one_eq_shellMomentum hL]
  rfl

theorem referenceLatticeTorusScalePropagator_smul_one_eq {L : ℝ} (hL : L ≠ 0) (N : ℤ)
    (chirality : Bool) (k : ℤ × ℤ) :
    referenceLatticeTorusScalePropagator referenceLatticeHoneycombProfile (L • 1) N chirality k =
      referenceDensityScalePropagator L N chirality k := by
  rw [referenceLatticeTorusScalePropagator,
    referenceLatticeModeMomentum_smul_one_eq_shellMomentum hL]
  rfl

end TiltedIsing.Impl.RG
