-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLocalInputs
public import TiltedIsing.Impl.RG.ReferenceDensityNormalizationDictionary
import TiltedIsing.Impl.RG.ReferencePlanarTorusMultiplier
import TiltedIsing.Impl.Reference.GMT17PureLocalImageIdentity
import Mathlib.Tactic

/-! # The S5 initial band at unit matching scale

This is the contraction part of the bridge from the S5 mode moments to
the spatial two-chirality expansion. §5.4.1 [`sec:infrared-scales`]; §5.7.1 [`sec:sharp-source-flow`].
The side scales by \(s_0\). The Fourier generator covariance scales by
\(s_0^3\), from two powers in the volume and one in the inverse symbol.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

/-- The profile in a matched member is the profile of the same
Kasteleyn moving first integration. -/
theorem o4MatchedMember_shell_profile [LinearOrder FieldOccurrence]
    {MP : CoefficientRgMatchedFlowParameters} {D : AdaptedInfraredCutoffData}
    {O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ}
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : ℝ × ℝ}
    {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
    (h : O.IsMatchedFlowMember MP F β hβ ξ hξ w) :
    D.shell.chi = honeycombShellCutoff := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, C, K, htie⟩ := h
  obtain ⟨hb, W, hs, hbs, _, _, y, _, _, _, _, _, _, _, _, _, _, _, hchi, _⟩ := htie
  exact funext hchi

private theorem o4Mode_eq_matchingScale_smul (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (n : ℤ × ℤ) :
    adaptedMode L n = s • referenceDensityShellMomentum (s * L) n := by
  unfold adaptedMode referenceDensityShellMomentum referenceDensityPhysicalModeMomentum
    referenceDensityModeCoordinate
  ext <;> dsimp <;> field_simp <;> ring

/-- S5's lower and upper cutoffs have the same dyadic indices as the 
unit-coordinate band after the change of period. -/
theorem o4GaussianCutoff_eq_scaleCutoff_of_profile (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (L : ℝ) (hL : 0 < L)
    (N j : ℕ) (n : ℤ × ℤ) :
    (gmt20MatchingParameters D).irCutoff (o4UVRadius D N) j (adaptedMode L n) =
      referenceDensityScaleCutoff (D.shell.dStar.val * L) ((N : ℤ) - j) n := by
  let s := D.shell.dStar.val
  have hs : 0 < s := D.shell.dStar.property
  let q := referenceDensityShellMomentum (s * L) n
  let c := (2 : ℝ) ^ (-((N : ℤ) - j))
  have hc : 0 < c := zpow_pos (by norm_num) _
  let x := c * momentumNorm q
  have hx : 0 ≤ x := mul_nonneg hc.le (momentumNorm_nonneg _)
  have harg :
      2 * ((2 : ℝ)^j * planeNorm (adaptedMode L n)) / o4UVRadius D N = x := by
    rw [o4Mode_eq_matchingScale_smul s L hs hL]
    change 2 * ((2 : ℝ)^j * momentumNorm (s • q)) /
      ((2 : ℝ)^N * (2 * s)) = x
    rw [show momentumNorm (s • q) = s * momentumNorm q from momentumNorm_scale q s hs]
    dsimp [x, c]
    rw [neg_sub, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    field_simp
  have haxis : honeycombShellCutoff (x, 0) = honeycombShellCutoff (c • q) := by
    apply honeycombShellCutoff_radial
    rw [show momentumNorm (c • q) = c * momentumNorm q from momentumNorm_scale q c hc]
    change Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = x
    simp [Real.sqrt_sq_eq_abs, abs_of_nonneg hx]
  change (if 2 * ((2 : ℝ)^j * planeNorm (adaptedMode L n)) / o4UVRadius D N ≤ 1 then 1
      else D.shell.chi (2 * ((2 : ℝ)^j * planeNorm (adaptedMode L n)) / o4UVRadius D N, 0)) =
    honeycombShellCutoff (c • q)
  rw [harg, hχ, ← haxis]
  split_ifs with h
  · symm
    apply honeycombShellCutoff_one
    unfold momentumNorm
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg hx] using h
  · rfl

/-- The contraction used by the actual scale-zero marked weight, in the
unit-coordinate band and with its Fourier volume factor. The Bool chooses
the chirality of the contracted mode independently of the source label. -/
theorem o4GaussianUVModeCovariance_eq_of_profile (D : AdaptedInfraredCutoffData)
    (hχ : D.shell.chi = honeycombShellCutoff) (L : ℝ) (hL : 0 < L)
    (N : ℕ) (n : ℤ × ℤ) (ω : Bool) :
    let s := D.shell.dStar.val
    let b := o4UVRadius D N
    let P := gmt20MatchingParameters D
    ((s * L : ℝ) : ℂ)^2 *
        (referenceDensityScalePropagator (s * L) N ω n -
          referenceDensityScalePropagator (s * L) 0 ω n) =
      (s : ℂ)^3 * ((L : ℂ)^2 *
        ((P.irCutoff b 0 (adaptedMode L n) - P.irCutoff b N (adaptedMode L n) : ℝ) : ℂ) /
          P.dispersion (if ω then 1 else -1) (P.modeMomentum L n)) := by
  intro s b P
  have hs : 0 < s := D.shell.dStar.property
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let d := referenceDensityShellDispersion ω (referenceDensityShellMomentum (s * L) n)
  have hdisp :
      P.dispersion (if ω then 1 else -1) (P.modeMomentum L n) = (s : ℂ) * d := by
    rw [modeMomentum, dispersion_chart, show P.sqrtDisc = 1 from gmt20MatchingParameters_sqrtDisc D,
      o4Mode_eq_matchingScale_smul s L hs hL]
    cases ω <;>
      simp [d, referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Complex.ofReal_mul] <;> ring
  have hUpper := o4GaussianCutoff_eq_scaleCutoff_of_profile D hχ L hL N 0 n
  have hLower := o4GaussianCutoff_eq_scaleCutoff_of_profile D hχ L hL N N n
  simp only [Nat.cast_zero, sub_zero, sub_self] at hUpper hLower
  change ((s * L : ℝ) : ℂ)^2 * (_ - _) =
    (s : ℂ)^3 * ((L : ℂ)^2 * ((P.irCutoff b 0 (adaptedMode L n) -
      P.irCutoff b N (adaptedMode L n) : ℝ) : ℂ) / _)
  rw [hdisp, hUpper, hLower]
  simp only [referenceDensityScalePropagator, Complex.ofReal_mul, Complex.ofReal_sub]
  set u : ℂ := (referenceDensityScaleCutoff (s * L) (N : ℤ) n : ℂ)
  set v : ℂ := (referenceDensityScaleCutoff (s * L) 0 n : ℂ)
  change ((s : ℂ) * (L : ℂ))^2 * (u / d - v / d) =
    (s : ℂ)^3 * ((L : ℂ)^2 * (u - v) / ((s : ℂ) * d))
  by_cases hd : d = 0
  · simp [hd]
  · field_simp [hs', hd] <;> ring

/-- The smooth S5 interaction transfer is exactly the Fourier
coefficient at the corresponding periodic mode. The period of the
unit-coordinate torus is \(s_0 L\). -/
theorem o4GaussianTransfer_eq_widthTorusFourier (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (hΔ : 0 < o4Det D) (a d : ℤ × ℤ) :
    let s := D.shell.dStar.val
    let hs := D.shell.dStar.property
    let Δ := o4Det D
    let w := s / Real.sqrt Δ
    let hw := div_pos hs (Real.sqrt_pos.mpr hΔ)
    let T := Real.sqrt Δ * L
    let hT := mul_pos (Real.sqrt_pos.mpr hΔ) hL
    letI : Fact (0 < w * T) := ⟨mul_pos hw hT⟩
    referenceUV_potentialFourier (w * T) (referencePlanar_widthTorusPotential T w hT hw) (a - d) =
      (Real.exp (-(planeNorm (adaptedMode L a - adaptedMode L d))^2 / (4 * Δ)) : ℂ) := by
  intro s hs Δ w hw T hT
  letI : Fact (0 < w * T) := ⟨mul_pos hw hT⟩
  have hroot : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hside : w * T = s * L := by
    change (s / Real.sqrt Δ) * (Real.sqrt Δ * L) = s * L
    field_simp
  rw [referencePlanar_p115TorusPotential_fourier_momentum s Δ T hs hΔ hT]
  let k : ℝ × ℝ := (2 * Real.pi / (w * T) * (a - d).1, 2 * Real.pi / (w * T) * (a - d).2)
  change (Real.exp (-(s * planeNorm k / Real.sqrt Δ)^2 / 4) : ℂ) = _
  have hs0 : s ≠ 0 := D.shell.dStar.property.ne'
  have hfreq : s * (2 * Real.pi / (s * L)) = 2 * Real.pi / L := by
    field_simp [hs0, hL.ne']
  have hk : s • k = adaptedMode L a - adaptedMode L d := by
    dsimp only [k]
    rw [hside]
    ext <;>
      simp only [adaptedMode, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub,
        Prod.snd_sub, Int.cast_sub] <;> rw [← mul_assoc, hfreq] <;> ring
  have hnorm : planeNorm (s • k) = s * planeNorm k := momentumNorm_scale k s hs
  rw [← hk, hnorm, div_pow, Real.sq_sqrt hΔ.le]
  congr 2
  ring

/-- The S5 and retained-mode sets coincide after scaling the
period. In both models the boundary of the cutoff ball has zero weight. -/
theorem o4UVMode_mem_iff_retained (D : AdaptedInfraredCutoffData)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (n : ℤ × ℤ) :
    n ∈ irModes (o4UVRadius D N) L ↔
      n ∈ referenceDensityRetainedModeSet (D.shell.dStar.val * L) N := by
  let s := D.shell.dStar.val
  let c : ℝ := (2 : ℝ)^N
  let p := referenceDensityShellMomentum (s * L) n
  let q := c⁻¹ • p
  have hs : 0 < s := D.shell.dStar.property
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < o4UVRadius D N :=
    mul_pos hc (gmt20MatchingRadius_pos D)
  have hS5 : n ∈ irModes (o4UVRadius D N) L ↔
      planeNorm (adaptedMode L n) < o4UVRadius D N := by
    constructor
    · classical
      intro hi
      unfold irModes at hi
      exact (Finset.mem_filter.mp hi).2
    · intro hp
      by_contra hi
      exact (not_le_of_gt hp) (le_planeNorm_of_not_mem_irModes hb hL hi)
  rw [hS5]
  change planeNorm (adaptedMode L n) < c * (2 * s) ↔ honeycombShellCutoff q ≠ 0
  have hscaled : momentumNorm q = c⁻¹ * momentumNorm p :=
    momentumNorm_scale p c⁻¹ (inv_pos.mpr hc)
  have hmom : planeNorm (adaptedMode L n) = s * momentumNorm p := by
    rw [o4Mode_eq_matchingScale_smul s L hs hL]
    exact momentumNorm_scale p s hs
  have hq : honeycombShellCutoff q ≠ 0 ↔ momentumNorm q < 2 := by
    rw [honeycombShellCutoff, ne_eq, Real.smoothTransition.zero_iff_nonpos, not_le,
      ← (sq_lt_sq₀ (momentumNorm_nonneg q) (by norm_num : (0 : ℝ) ≤ 2))]
    have hsq : momentumNorm q ^ 2 = q.1 ^ 2 + q.2 ^ 2 := Real.sq_sqrt (by positivity)
    rw [hsq]
    constructor <;> intro h <;> linarith
  rw [hmom, hq, hscaled, inv_mul_eq_div, div_lt_iff₀ hc,
    show c * (2 * s) = s * (2 * c) by ring]
  exact ⟨fun h => lt_of_not_ge fun h' => (not_lt_of_ge (mul_le_mul_of_nonneg_left h' hs.le)) h,
    fun h => mul_lt_mul_of_pos_left h hs⟩

end TiltedIsing.Impl.RG
