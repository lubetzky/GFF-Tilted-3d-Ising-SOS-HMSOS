-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLaterShellChart
public import TiltedIsing.Impl.RG.O4ReferenceMassFourierTransport
import Mathlib.Tactic

/-! # Exact Fourier factors for the change of units between S5 shells -/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference

/-- Halving the spatial lift and the period leaves the phase of
every antiperiodic integer index unchanged. -/
theorem o4RawFourierPhase_half_dilate (S : ℝ) (hS : 0 < S)
    (p : ℤ × ℤ) (x : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase (S/2) p ((1/2 : ℝ) • x) =
      referenceDensityTorusRawFourierPhase S p x := by
  unfold referenceDensityTorusRawFourierPhase referenceDensityShellMomentum
    referenceDensityPhysicalModeMomentum
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 2
  field_simp [hS.ne']
  <;> ring

open GMT20Parameters TwoBlock in
/-- The field probes in adjacent unit charts use the same labeled
finite mode and their phase is unchanged at the dilated point.
Only the normalization by the inverse torus area changes, by four. -/
theorem o4MatchingChartAt_positionProbe_succ
    (D : AdaptedInfraredCutoffData) (N j : ℕ) (L : ℝ) (hL : 0 < L)
    (p : ℤ × ℤ) (χ ω : Bool) (x : ℝ × ℝ)
    (hp : p ∈ irModes (o4UVRadius D N) L) :
    let F (j : ℕ) := o4MatchingChartAt D j
    let S (j : ℕ) := (F j).shell.dStar.val*L
    let hS (j : ℕ) := mul_pos (F j).shell.dStar.property hL
    let k (j : ℕ) : ReferenceDensityRetainedMode (S j) (hS j) (N+j) :=
      ⟨p,(o4UVMode_mem_iff_retained (F j) L hL (N+j) p).mp
        ((o4MatchingChartAt_uvRadius D N j).symm ▸ hp)⟩
    let i (j : ℕ) := referenceDensityTorusFieldModeEquiv (S j) (hS j) (N+j) (χ,k j)
    referenceUV_positionProbe (S (j+1)) (hS (j+1)) (N+(j+1)) ω ((1/2 : ℝ) • x) (i (j+1)) =
      4 * referenceUV_positionProbe (S j) (hS j) (N+j) ω x (i j) := by
  intro F S hS k i
  have hs : S (j+1) = S j/2 := by
    change ((F j).shell.dStar.val/2)*L = _
    unfold S
    ring
  have hphase :
      referenceDensityTorusRawFourierPhase (S (j+1)) p ((1/2 : ℝ) • x) =
        referenceDensityTorusRawFourierPhase (S j) p x := by
    rw [hs]
    exact o4RawFourierPhase_half_dilate (S j) (hS j) p x
  have harea : (((S (j+1) : ℝ) : ℂ)^2)⁻¹ = 4 * (((S j : ℝ) : ℂ)^2)⁻¹ := by
    rw [hs, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hn := Complex.ofReal_ne_zero.mpr (hS j).ne'
    field_simp
    norm_num
  simp only [referenceUV_positionProbe, i, referenceDensityTorusDecode, Equiv.symm_apply_apply,
    k, hphase, harea]
  split_ifs <;> simp only [mul_assoc, mul_zero]

/-- In a degree with the same number of black and white fields, the
exact change of Fourier units and the change in free Haar area give
the engineering factor for the pinned coefficient. -/
theorem o4PinnedCoefficient_half_factor (n : ℕ) :
    (1/4 : ℂ) * 4^(n+n) * (4 * (1/2)^n) = 8^n := by
  rw [pow_add]
  have hpow : (4 : ℂ)^n * 4^n * (1/2)^n = (8 : ℂ)^n := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  calc
    _ = (4 : ℂ)^n * 4^n * (1/2)^n := by ring
    _ = _ := hpow

end TiltedIsing.Impl.RG
