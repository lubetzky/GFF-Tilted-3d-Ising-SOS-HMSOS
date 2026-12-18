-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBBFPushforward
public import TiltedIsing.Impl.RG.ReferenceUVBubbleMoment
import Mathlib.Tactic

/-! # Dilation covariance of the reference shell kernels (O2, route (b))

The antiperiodic modes of the tori of sides `L` and `L' = 2^s L` carry the same integer labels,
with momenta `p_{L'}(k) = 2^{-s} p_L(k)`. Hence the cutoffs at scale `h` on `L` and at scale
`h - s` on `L'` agree mode by mode, the retained modes at the ultraviolet indices `M` and
`M' = M - s` agree, the chiral dispersion is linear in the momentum, and the shell kernel obeys
`K_{L', M', j - s}(2^s x) = 2^{-s} K_{L, M, j}(x)`. Summing over the band and taking the
black–white entries gives `C_L(x, y) = 2^s · C_{L'}(2^s x, 2^s y)` for the occurrence
covariance of the reference coefficients.

## Statement
* All declarations are helpers (no source line): they are consequences of the definitions of
  the antiperiodic momenta `(2π/L)(ℤ² + (1/2,1/2))`, the radial cutoffs and
  the Dirac dispersion. Premises: `0 < L`, and `(M' : ℤ) + s = M` for the ultraviolet index.
  No constants.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The momenta on the dilated torus are the momenta of `L` divided by `2^s`. -/
theorem referenceDensityPhysicalModeMomentum_dilate (L : ℝ) (hL : 0 < L) (s : ℤ)
    (k : ℤ × ℤ) :
    referenceDensityPhysicalModeMomentum ((2 : ℝ)^s * L) k =
      ((2 : ℝ)^s)⁻¹ • referenceDensityPhysicalModeMomentum L k := by
  unfold referenceDensityPhysicalModeMomentum
  rw [smul_smul]
  congr 1
  have h2 : (0 : ℝ) < (2 : ℝ)^s := zpow_pos (by norm_num) s
  field_simp

/-- The cumulative cutoff at scale `h - s` on the dilated torus is the cutoff at scale `h`. -/
theorem referenceDensityScaleCutoff_dilate (L : ℝ) (hL : 0 < L) (s h : ℤ) (k : ℤ × ℤ) :
    referenceDensityScaleCutoff ((2 : ℝ)^s * L) (h - s) k =
      referenceDensityScaleCutoff L h k := by
  unfold referenceDensityScaleCutoff referenceDensityShellMomentum
  rw [referenceDensityPhysicalModeMomentum_dilate L hL s k, smul_smul]
  congr 2
  rw [show -(h - s) = -h + s by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc,
    mul_inv_cancel₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) s).ne', mul_one]

/-- The shell cutoff at scale `h - s` on the dilated torus is the shell cutoff at scale `h`. -/
theorem referenceDensityShellCutoff_dilate (L : ℝ) (hL : 0 < L) (s h : ℤ) (k : ℤ × ℤ) :
    referenceDensityShellCutoff ((2 : ℝ)^s * L) (h - s) k =
      referenceDensityShellCutoff L h k := by
  unfold referenceDensityShellCutoff
  rw [referenceDensityScaleCutoff_dilate L hL s h k,
    show h - s - 1 = (h - 1) - s by ring, referenceDensityScaleCutoff_dilate L hL s (h - 1) k]

/-- The chiral dispersion is real-linear in the momentum. -/
theorem referenceDensityShellDispersion_smul (ω : Bool) (c : ℝ) (q : ℝ × ℝ) :
    referenceDensityShellDispersion ω (c • q) = c * referenceDensityShellDispersion ω q := by
  unfold referenceDensityShellDispersion referenceDensityDiracDispersion
  cases ω <;> simp <;> ring

/-- The shell propagator on the dilated torus at scale `h - s` is `2^s` times the propagator. -/
theorem referenceDensityShellPropagator_dilate (L : ℝ) (hL : 0 < L) (s h : ℤ) (ω : Bool)
    (k : ℤ × ℤ) :
    referenceDensityShellPropagator ((2 : ℝ)^s * L) (h - s) ω k =
      ((2 : ℝ)^s : ℂ) * referenceDensityShellPropagator L h ω k := by
  unfold referenceDensityShellPropagator
  rw [referenceDensityShellCutoff_dilate L hL s h k, referenceDensityShellMomentum,
    referenceDensityPhysicalModeMomentum_dilate L hL s k, referenceDensityShellDispersion_smul,
    referenceDensityShellMomentum]
  have h2 : ((2 : ℝ)^s : ℂ) ≠ 0 := by
    exact_mod_cast (zpow_pos (by norm_num : (0 : ℝ) < 2) s).ne'
  push_cast
  rw [div_mul_eq_div_div_swap, div_inv_eq_mul]
  ring

/-- The ultraviolet cutoff multiplier on the dilated torus at index `M'` with `M' + s = M`
is the multiplier on `L` at index `M`. -/
theorem referenceDensityCutoffMultiplier_dilate (L : ℝ) (hL : 0 < L) (s : ℤ) (M M' : ℕ)
    (hM : (M' : ℤ) + s = M) (k : ℤ × ℤ) :
    referenceDensityCutoffMultiplier ((2 : ℝ)^s * L) M' k =
      referenceDensityCutoffMultiplier L M k := by
  unfold referenceDensityCutoffMultiplier referenceDensityPhysicalCutoffScale
    referenceDensityUVScale
  rw [referenceDensityPhysicalModeMomentum_dilate L hL s k, smul_smul]
  congr 2
  have hz : (2 : ℝ)^(M : ℕ) = (2 : ℝ)^(M' : ℕ) * (2 : ℝ)^s := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), hM]
  rw [hz, mul_inv]

/-- The retained modes agree under the dilation. -/
theorem referenceDensityRetainedModeSet_dilate (L : ℝ) (hL : 0 < L) (s : ℤ) (M M' : ℕ)
    (hM : (M' : ℤ) + s = M) :
    referenceDensityRetainedModeSet ((2 : ℝ)^s * L) M' = referenceDensityRetainedModeSet L M := by
  ext k
  simp only [referenceDensityRetainedModeSet, Set.mem_ofPred_eq,
    referenceDensityCutoffMultiplier_dilate L hL s M M' hM k]

/-- **Dilation of a shell kernel.** `K_{L', M', j - s}(2^s x) = 2^{-s} K_{L, M, j}(x)` for
`L' = 2^s L` and `M' + s = M`. -/
theorem referenceDensityFiniteTorusShellKernel_dilate (L : ℝ) (hL : 0 < L) (s : ℤ)
    (hL' : 0 < (2 : ℝ)^s * L) (M M' : ℕ) (hM : (M' : ℤ) + s = M) (j : ℤ) (ω : Bool)
    (x : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel ((2 : ℝ)^s * L) hL' M' (j - s) ω ((2 : ℝ)^s • x) =
      ((2 : ℝ)^s : ℂ)⁻¹ * referenceDensityFiniteTorusShellKernel L hL M j ω x := by
  unfold referenceDensityFiniteTorusShellKernel
  have hset := referenceDensityRetainedModeSet_dilate L hL s M M' hM
  have hsum : ∀ g : ℤ × ℤ → ℂ,
      (∑ k : ReferenceDensityRetainedMode ((2 : ℝ)^s * L) hL' M', g k.1) =
        ∑ k : ReferenceDensityRetainedMode L hL M, g k.1 := by
    intro g
    let e : ReferenceDensityRetainedMode ((2 : ℝ)^s * L) hL' M' ≃
        ReferenceDensityRetainedMode L hL M :=
      Equiv.subtypeEquivRight (fun k => by rw [hset])
    exact Fintype.sum_equiv e (fun k => g k.1) (fun k => g k.1) (fun _ => rfl)
  have hphase (k : ℤ × ℤ) :
      referenceDensityTorusRawFourierPhase ((2 : ℝ)^s * L) k ((2 : ℝ)^s • x) =
        referenceDensityTorusRawFourierPhase L k x := by
    unfold referenceDensityTorusRawFourierPhase referenceDensityShellMomentum
    rw [referenceDensityPhysicalModeMomentum_dilate L hL s k]
    have h2 : (2 : ℝ)^s ≠ 0 := (zpow_pos (by norm_num : (0 : ℝ) < 2) s).ne'
    congr 2
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  rw [hsum (fun k => Complex.exp (referenceDensityTorusRawFourierPhase ((2 : ℝ)^s * L) k
      ((2 : ℝ)^s • x)) * referenceDensityShellPropagator ((2 : ℝ)^s * L) (j - s) ω k)]
  simp only [hphase, referenceDensityShellPropagator_dilate L hL s j ω]
  have h2 : ((2 : ℝ)^s : ℂ) ≠ 0 := by
    exact_mod_cast (zpow_pos (by norm_num : (0 : ℝ) < 2) s).ne'
  have hfac : ∀ k : ReferenceDensityRetainedMode L hL M,
      Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
        (((2 : ℝ)^s : ℂ) * referenceDensityShellPropagator L j ω k.1) =
      ((2 : ℝ)^s : ℂ) * (Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
        referenceDensityShellPropagator L j ω k.1) := fun k => by ring
  rw [Finset.sum_congr rfl (fun k _ => hfac k), ← Finset.mul_sum]
  push_cast
  field_simp

/-- **Dilation of the band covariance.** -/
theorem referenceUV_spatialBand_dilate (L : ℝ) (hL : 0 < L) (s : ℤ)
    (hL' : 0 < (2 : ℝ)^s * L) (M M' : ℕ) (hM : (M' : ℤ) + s = M) (h : ℤ) (n : ℕ)
    (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_spatialBand ((2 : ℝ)^s * L) hL' M' (h - s) n ω ((2 : ℝ)^s • x) =
      ((2 : ℝ)^s : ℂ)⁻¹ * referenceUV_spatialBand L hL M h n ω x := by
  unfold referenceUV_spatialBand
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show h - s + 1 + (i : ℤ) = (h + 1 + (i : ℤ)) - s by ring]
  exact referenceDensityFiniteTorusShellKernel_dilate L hL s hL' M M' hM _ ω x

/-- **Dilation of the occurrence covariance.** `C_L(x, y) = 2^s · C_{L'}(2^s x, 2^s y)`. -/
theorem referenceUV_torusOccurrenceCovariance_dilate (L : ℝ) (hL : 0 < L) (s : ℤ)
    (hL' : 0 < (2 : ℝ)^s * L) (M M' : ℕ) (hM : (M' : ℤ) + s = M) (h : ℤ) (n : ℕ)
    {p : ℕ} (χ χ' : Fin p → Bool) (x y : Fin p → ℝ × ℝ) :
    referenceUV_torusOccurrenceCovariance L hL M h n χ χ' x y =
      ((2 : ℝ)^s : ℂ) • referenceUV_torusOccurrenceCovariance ((2 : ℝ)^s * L) hL' M' (h - s) n
        χ χ' (fun i => (2 : ℝ)^s • x i) (fun i => (2 : ℝ)^s • y i) := by
  ext i j
  simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs
  · rw [← smul_sub, referenceUV_spatialBand_dilate L hL s hL' M M' hM h n]
    have h2 : ((2 : ℝ)^s : ℂ) ≠ 0 := by
      exact_mod_cast (zpow_pos (by norm_num : (0 : ℝ) < 2) s).ne'
    field_simp
  · simp

end TiltedIsing.Impl.RG
