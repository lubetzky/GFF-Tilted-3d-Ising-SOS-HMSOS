-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellGram
public import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
import all TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell
import all TiltedIsing.Impl.RG.O4ReferenceMarkedModeTransport
import all TiltedIsing.Impl.RG.O4ReferenceAbsorbedShellCutoff
import TiltedIsing.Impl.RG.O4ReferenceMassFourierEndpoint
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import Mathlib.Tactic

/-! # Removing the UV ambient radius from the absorbed position shell -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference GMT20Parameters

/-- The absorbed position kernel uses just the infrared radius.
Changing the UV ambient mode set leaves this kernel unchanged at
fixed scalar absorption. -/
theorem o4PositionPropagator_eq_matchingRadius
    (D : AdaptedInfraredCutoffData) (N j : ℕ) (L : ℝ) (hL : 0 < L)
    (z : ℂ) (w : ℤˣ) (x : ℝ × ℝ) :
    (gmt20MatchingParameters D).positionPropagator (o4UVRadius D N) L (N+j) z w x =
      (gmt20MatchingParameters D).positionPropagator (gmt20MatchingRadius D) L j z w x := by
  classical
  let b := gmt20MatchingRadius D
  let P := gmt20MatchingParameters D
  have hb : 0 < b := gmt20MatchingRadius_pos D
  have hbN : b ≤ o4UVRadius D N := by
    unfold o4UVRadius
    exact le_mul_of_one_le_left hb.le (one_le_pow₀ (by norm_num))
  have hs : irModes b L ⊆ irModes (o4UVRadius D N) L := by
    intro n hn
    have hlt := (Finset.mem_filter.mp hn).2
    by_contra he
    exact (not_le_of_gt (hlt.trans_le hbN))
      (le_planeNorm_of_not_mem_irModes (hb.trans_le hbN) hL he)
  have hm (q : ℝ × ℝ) :
      P.shellMultiplier (o4UVRadius D N) (N+j) z w q =
        P.shellMultiplier b j z w q := by
    unfold GMT20Parameters.shellMultiplier absorbedShell irShell
    rw [o4IRCutoff_add_uvIndex D N j q, show N+j+1 = N+(j+1) by omega,
      o4IRCutoff_add_uvIndex D N (j+1) q]
  dsimp only [P,b] at hm
  unfold GMT20Parameters.positionPropagator
  simp_rw [hm]
  congr 1
  refine (Finset.sum_subset hs fun n _ hn => ?_).symm
  rw [P.shellMultiplier_eq_zero_of_le b hb j z w (le_planeNorm_of_not_mem_irModes hb hL hn),
    zero_mul]

/-- The position kernel has the same fixed-period Fourier
coefficients as the S5 absorbed position propagator. The factor
(s_0^{-1}) and the reflected displacement implement the spatial
convention. The right-hand side is independent of UV ambient depth. -/
theorem o4SpatialWeightedShellKernel_absorbed_eq_positionPropagator
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (N j : ℕ) (L : ℝ) (hL : 0 < L) (z : ℂ) (ω : Bool) (x : ℝ × ℝ) :
    let s := D.shell.dStar.val
    let S := s*L
    let hS := mul_pos D.shell.dStar.property hL
    let P := gmt20MatchingParameters D
    o4SpatialWeightedShellKernel S hS N (-(j : ℤ)) ω
        (o4SpatialAbsorptionFactor (-(j : ℤ)) z) x =
      (s : ℂ)⁻¹ * P.positionPropagator (gmt20MatchingRadius D) L j z
        (if ω then 1 else -1) (-(s⁻¹ • x)) := by
  classical
  intro s S hS P
  rw [← o4PositionPropagator_eq_matchingRadius D N j L hL]
  let c := if ω then (1 : ℤˣ) else -1
  let e := o4SpatialRetainedModeEquiv D N L hL
  let f (k : ℤ × ℤ) := P.shellMultiplier (o4UVRadius D N) (N+j) z c (adaptedMode L k)
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.shell.dStar.property.ne'
  have hL₀ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hcoeff (k : ℤ × ℤ) :
      referenceDensityShellPropagator S (-(j : ℤ)) ω k *
        o4SpatialAbsorptionFactor (-(j : ℤ)) z (referenceDensityShellMomentum S k) =
        (s : ℂ) * f k := by
    have h := o4GaussianAbsorbedModeCovariance_eq_spatial D hχ N j L hL z k ω
    change (s : ℂ)^3 * ((L : ℂ)^2 * P.absorbedShell (o4UVRadius D N) (N+j) z (adaptedMode L k) /
        P.dispersion c (P.modeMomentum L k)) =
      (S : ℂ)^2 * referenceDensityShellPropagator S (-(j : ℤ)) ω k *
        o4SpatialAbsorptionFactor (-(j : ℤ)) z (referenceDensityShellMomentum S k) at h
    let v := referenceDensityShellPropagator S (-(j : ℤ)) ω k
    let a := o4SpatialAbsorptionFactor (-(j : ℤ)) z (referenceDensityShellMomentum S k)
    have hh : (s : ℂ)^3 * ((L : ℂ)^2 * f k) = (S : ℂ)^2 * v * a := by
      rw [← show (s : ℂ)^3 * ((L : ℂ)^2 * P.absorbedShell (o4UVRadius D N) (N+j) z
        (adaptedMode L k) / P.dispersion c (P.modeMomentum L k)) = (S : ℂ)^2 * v * a from h]
      dsimp [f, GMT20Parameters.shellMultiplier, modeMomentum]
      ring
    have hS' : (S : ℂ)^2 = (s : ℂ)^2 * (L : ℂ)^2 := by
      dsimp only [S]
      rw [Complex.ofReal_mul, mul_pow]
    rw [hS'] at hh
    change v*a = (s : ℂ)*f k
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hL₀))
    linear_combination -hh
  have hphase (k : ℤ × ℤ) : referenceDensityTorusRawFourierPhase S k x =
      Complex.I * (momentumPairing (adaptedMode L k) (-(s⁻¹ • x)) : ℂ) := by
    rw [o4Mode_eq_matchingScale_smul s L D.shell.dStar.property hL]
    unfold referenceDensityTorusRawFourierPhase momentumPairing
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
    push_cast
    field_simp
    dsimp only [S]
    ring
  unfold o4SpatialWeightedShellKernel GMT20Parameters.positionPropagator
  rw [← Equiv.sum_comp e]
  change ((S : ℂ)^2)⁻¹ * (∑ k : {n // n ∈ irModes (o4UVRadius D N) L},
      Complex.exp (referenceDensityTorusRawFourierPhase S k.val x) *
        (referenceDensityShellPropagator S (-(j : ℤ)) ω k.val *
          o4SpatialAbsorptionFactor (-(j : ℤ)) z (referenceDensityShellMomentum S k.val))) = _
  simp_rw [hcoeff, hphase _]
  push_cast
  have hmul (k : ℤ × ℤ) :
    Complex.exp (Complex.I * (momentumPairing (adaptedMode L k) (-(s⁻¹ • x)) : ℂ)) *
      ((s : ℂ) * f k) =
        (s : ℂ) * (f k *
          Complex.exp (Complex.I * (momentumPairing (adaptedMode L k) (-(s⁻¹ • x)) : ℂ))) := by ring
  simp_rw [hmul]
  rw [← Finset.mul_sum]
  dsimp only [S]
  rw [Complex.ofReal_mul]
  field_simp
  rw [← Finset.attach_eq_univ]
  simpa only [one_div] using
    Finset.sum_attach (irModes (o4UVRadius D N) L) (fun n => f n *
      Complex.exp (Complex.I * (momentumPairing (adaptedMode L n) (-(s⁻¹ • x)) : ℂ)))

/-- At fixed UV cutoff and scalar absorption, the position
shell has its planar limit at every displacement. This uses the
actual absorbed symbol and holds for either chirality. -/
theorem o4SpatialAbsorbedShell_period_tendsto
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (N j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2) (ω : Bool) (x : ℝ × ℝ) :
    let s := D.shell.dStar.val
    let P := gmt20MatchingParameters D
    let d := -(s⁻¹ • x)
    Tendsto (fun L : ℝ => if hL : 0 < L then
      o4SpatialWeightedShellKernel (s*L) (mul_pos D.shell.dStar.property hL) N (-(j : ℤ)) ω
        (o4SpatialAbsorptionFactor (-(j : ℤ)) z) x else 0) atTop
      (𝓝 ((s : ℂ)⁻¹ * shellInverseFourierInterpolation
        (P.shellMultiplier (gmt20MatchingRadius D) j z (if ω then 1 else -1)) d)) := by
  intro s P d
  let b := gmt20MatchingRadius D
  let w := if ω then (1 : ℤˣ) else -1
  have hz' : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  obtain ⟨C,hC,H⟩ := P.norm_positionPropagator_sub_planar_le b
    (gmt20MatchingRadius_pos D) j hz'
  have hp : Tendsto (fun L : ℝ => P.positionPropagator b L j z w d) atTop
      (𝓝 (shellInverseFourierInterpolation (P.shellMultiplier b j z w) d)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun L : ℝ => C / L^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*|d.1|),
      eventually_ge_atTop (2*|d.2|)] with L hL h₁ h₂
    exact H L hL w d (by linarith) (by linarith)
  apply (hp.const_mul ((s : ℂ)⁻¹)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [dite_eq_left hL]
  exact (o4SpatialWeightedShellKernel_absorbed_eq_positionPropagator D hχ N j L hL z ω x).symm

end TiltedIsing.Impl.RG
