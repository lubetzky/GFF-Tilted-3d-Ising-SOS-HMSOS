-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBetaTransfer
import Mathlib.Tactic

/-!
# The change of variables `p = A q` between the project's reference recursion and GMT17

The identification of the project's normalized reference beta
`TiltedIsing.Impl.RG.normalizedPureReferenceBeta` with the defined GMT17 functional
`GMT20Parameters.pureLocalBeta` is internal. The identification has three steps:
the change of variables `p = Aq`, with constant field rescaling, identifies the continuum integrations
and their zero-momentum jets; induction over the integrations identifies their scalar normalization
recursion; and Lemma 5.19 [`lem:all-order-reference-sampling`] identifies the lattice functional with
the continuum one. This file proves the dictionary part of the first step and the induction of the
second step. In the paper, the reference beta function is compared with the printed GMT17 flow in
Lemma 5.23 [`lem:reference-localization-comparison`].

## Statement

* `gmt20ProfileOfShell S: GMT20AdmissibleProfile` — the project's shell profile `χ`
 (§5.4.1 [`sec:infrared-scales`]: even, radial, nonincreasing, Gevrey-2, `1` on the unit ball, `0` outside the
 ball of radius two) read on the half-axis, `r ↦ χ(r, 0)` for `r ≥ 0` and `1` for `r ≤ 1`.
* `gmt20MatchingParameters D`: `ᾱ¹ = β̄² = 1`, `ᾱ² = β̄¹ = 0` (`Δ = 1`), `Z = 1`, profile
 `gmt20ProfileOfShell D.shell`; `gmt20MatchingRadius D = 2 d_*`. In adapted momenta the GMT
 functional depends on the velocities only through `√Δ` (GMT20 (4.6)), so isotropic velocities
 are the matching choice in the chart `p = A q`.
* `irCutoff_matching`: `χ̄_j(A q) = χ(A q / s_j)` (GMT20 (6.6) with `c₀ = 2 d_*`; §5.4.1 [`sec:infrared-scales`]);
 `irShell_matching`: the GMT shell `f_j = χ̄_j - χ̄_{j+1}` is the project's shell cutoff.
* `linearDispersion_eq_gmt20Dispersion`: `L_ω(q) = i ω D̄_ω(M A q)`, `ω = ±1` (GMT20 (4.6)); the
 chirality phases `-iω` are a constant field rescaling.
* `criticalCanonicalShell_eq_gmt20AbsorbedShell`: every shell of the canonical reference pairing
 (shell `0` the matching shell, unabsorbed; shell `j ≥ 1` absorbed, §5.4.2 [`sec:critical-flow`]) is
 `-iω f̃_j(A q)/D̄_ω(M A q)` with GMT17's absorbed shell `f̃_j = f_j (1+z_j)/(1+z_j χ̄_j)`
 (GMT17 (6.45)) at the same index `j`. Hence both functionals integrate the same `j + 1` shells
 at step `j`: the scale dictionary is `j ↦ j`.
* `normalizedPureReferenceBeta_eq_pureLocalBeta_of_jet_transport` (an induction over the
 integrations carried out in Lean; `pureLocalBeta` is an auxiliary GMT recursion started from the
 zero potential, with local quartic endpoints only, and is not the GMT function of
 Lemma 5.23 [`lem:reference-localization-comparison`], which compares the reference beta function with the full
 GMT17 increment, see the docstring of the theorem):
 if the GMT scalar ratios are real and satisfy the project's scalar recursion, and the GMT
 local quartic value after step `j` is `ρ` times the project's quartic readout, then
 `normalizedPureReferenceBeta D t j = ρ⁻¹ Re(pureLocalBeta (ρ t) j)`. A conditional helper.
* NOT proved here: the two per-step jet identities (`hscalar`, `hquartic`). They need the
 graph expansion of every coefficient of the localized recursion (D2/D5, through
 `criticalReferenceWickGraph_tsum_eq_continuum_of_connected`) AND the identification of the
 infinite-volume limits `limitLocalValues` of the finite-torus Grassmann recursion with the
 continuum integrals; the latter is not in the source (GMT20 Remark 10(1), App. B, in prose).
-/

@[expose] public section

open scoped ContDiff
open Filter Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-! ### The project's profile is a GMT20 admissible profile -/

private theorem momentumNorm_axis (r : ℝ) : momentumNorm (r, 0) = |r| := by
  simp [momentumNorm, Real.sqrt_sq_eq_abs]

private theorem shell_chi_axis_nonneg (S : InfraredShellData) (r : ℝ) : 0 ≤ S.chi (r, 0) := by
  have h2 : S.chi (max 2 |r|, 0) = 0 := by
    apply S.chi_zero
    rw [momentumNorm_axis, abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_left 2 |r|))]
    exact le_max_left _ _
  have hle : momentumNorm (r, 0) ≤ momentumNorm (max 2 |r|, 0) := by
    rw [momentumNorm_axis, momentumNorm_axis,
      abs_of_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_left 2 |r|))]
    exact le_max_right _ _
  simpa [h2] using S.chi_antitone (r, 0) (max 2 |r|, 0) hle

private theorem shell_chi_axis_le_one (S : InfraredShellData) (r : ℝ) : S.chi (r, 0) ≤ 1 := by
  have h0 : S.chi (0, 0) = 1 := S.chi_one (0, 0) (by rw [momentumNorm_axis]; simp)
  rw [← h0]
  exact S.chi_antitone (0, 0) (r, 0) (by rw [momentumNorm_axis, momentumNorm_axis]; simp)

private theorem shell_chi_axis_eq (S : InfraredShellData) {r : ℝ} (hr : 0 ≤ r) :
    (if r ≤ 1 then (1 : ℝ) else S.chi (r, 0)) = S.chi (r, 0) := by
  split_ifs with h
  · exact (S.chi_one (r, 0) (by rw [momentumNorm_axis, abs_of_nonneg hr]; exact h)).symm
  · rfl

private theorem shell_chi_axis_contDiff (S : InfraredShellData) :
    ContDiff ℝ ∞ (fun r : ℝ => S.chi (r, 0)) :=
  S.chi_gevreyTwo.1.comp (contDiff_id.prodMk contDiff_const)

/-- The project's radial shell profile on the half-axis, extended by `1` to `r ≤ 1`. -/
noncomputable def gmt20ProfileOfShell (S : InfraredShellData) : GMT20AdmissibleProfile where
  toFun r := if r ≤ 1 then 1 else S.chi (r, 0)
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro r
    rcases lt_or_ge r 1 with h | h
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [le_of_lt (Set.mem_Iio.mp hy)]
    · refine (shell_chi_axis_contDiff S).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < r by linarith)] with y hy
      exact shell_chi_axis_eq S (le_of_lt (Set.mem_Ioi.mp hy))
  nonneg r := by
    split_ifs
    · norm_num
    · exact shell_chi_axis_nonneg S r
  le_one r := by
    split_ifs
    · exact le_rfl
    · exact shell_chi_axis_le_one S r
  eq_one r hr := if_pos hr
  eq_zero r hr := by
    rw [if_neg (by linarith)]
    exact S.chi_zero (r, 0) (by rw [momentumNorm_axis, abs_of_nonneg (by linarith)]; exact hr)
  antitone := by
    intro a b hab
    dsimp only
    by_cases hb : b ≤ 1
    · simp [hb, le_trans hab hb]
    · rw [if_neg hb]
      by_cases ha : a ≤ 1
      · rw [if_pos ha]
        exact shell_chi_axis_le_one S b
      · rw [if_neg ha]
        apply S.chi_antitone
        rw [momentumNorm_axis, momentumNorm_axis, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]
        exact hab
  gevrey := by
    obtain ⟨C, R, hC, hR, hb⟩ := S.chi_gevreyTwo.2
    set K : ℝ := max (max C R) 1 with hK
    have hK1 : 1 ≤ K := le_max_right _ _
    have hKC : C ≤ K := (le_max_left _ _).trans (le_max_left _ _)
    have hKR : R ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨K, lt_of_lt_of_le one_pos hK1, fun m r => ?_⟩
    have hfac : (1 : ℝ) ≤ (m.factorial : ℝ) ^ 2 :=
      one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos m))
    have hKpow : (1 : ℝ) ≤ K ^ (m + 1) := one_le_pow₀ hK1
    rcases lt_or_ge r 1 with h | h
    · have heq : (fun r : ℝ => if r ≤ 1 then (1 : ℝ) else S.chi (r, 0)) =ᶠ[𝓝 r]
          fun _ => (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds h] with y hy
        simp [le_of_lt (Set.mem_Iio.mp hy)]
      rw [heq.iteratedDeriv_eq m, iteratedDeriv_const]
      have h1 : |(if m = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
      exact h1.trans (by nlinarith)
    · have heq : (fun r : ℝ => if r ≤ 1 then (1 : ℝ) else S.chi (r, 0)) =ᶠ[𝓝 r]
          fun r => S.chi (r, 0) := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < r by linarith)] with y hy
        exact shell_chi_axis_eq S (le_of_lt (Set.mem_Ioi.mp hy))
      rw [heq.iteratedDeriv_eq m]
      have hcomp : (fun r : ℝ => S.chi (r, 0)) = S.chi ∘ (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
        funext y; rfl
      have hsm : ContDiff ℝ (m : ℕ∞ω) S.chi := S.chi_gevreyTwo.1.of_le (by simp)
      have hval : iteratedDeriv m (fun r : ℝ => S.chi (r, 0)) r =
          iteratedFDeriv ℝ m S.chi (r, 0) (fun _ => ((1 : ℝ), (0 : ℝ))) := by
        rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
          ContinuousLinearMap.iteratedFDeriv_comp_right _ hsm r le_rfl]
        rfl
      rw [hval, ← Real.norm_eq_abs]
      have hop := (iteratedFDeriv ℝ m S.chi (r, 0)).le_opNorm (fun _ => ((1 : ℝ), (0 : ℝ)))
      have hone : ∏ _i : Fin m, ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp
      rw [hone, mul_one] at hop
      have hCR : C * R ^ m ≤ K ^ (m + 1) := by
        rw [pow_succ']
        exact mul_le_mul hKC (pow_le_pow_left₀ hR.le hKR m) (by positivity)
          (by linarith)
      calc ‖iteratedFDeriv ℝ m S.chi (r, 0) (fun _ => ((1 : ℝ), (0 : ℝ)))‖
          ≤ ‖iteratedFDeriv ℝ m S.chi (r, 0)‖ := hop
        _ ≤ C * R ^ m * (m.factorial : ℝ) ^ 2 := hb m (r, 0)
        _ ≤ K ^ (m + 1) * (m.factorial : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hCR (by positivity)

/-! ### The matching parameters -/

/-- GMT20 parameters matching the project's cutoff datum `D` in the chart `p = A q`: isotropic
velocities (`Δ = 1`), `Z = 1`, and the project's profile. -/
noncomputable def gmt20MatchingParameters (D : AdaptedInfraredCutoffData) : GMT20Parameters where
  alpha1 := 1
  alpha2 := 0
  beta1 := 0
  beta2 := 1
  discriminant_pos := by norm_num
  Z := 1
  Z_pos := one_pos
  chi := gmt20ProfileOfShell D.shell

/-- The matching infrared radius `c₀ = 2 d_*`: then `χ̄_0(A q) = χ(A q / d_*)`. -/
noncomputable def gmt20MatchingRadius (D : AdaptedInfraredCutoffData) : ℝ :=
  2 * D.shell.dStar.val

theorem gmt20MatchingRadius_pos (D : AdaptedInfraredCutoffData) : 0 < gmt20MatchingRadius D :=
  mul_pos two_pos D.shell.dStar.property

theorem gmt20MatchingParameters_sqrtDisc (D : AdaptedInfraredCutoffData) :
    (gmt20MatchingParameters D).sqrtDisc = 1 := by
  simp [GMT20Parameters.sqrtDisc, GMT20Parameters.discriminant, gmt20MatchingParameters]

/-- The chirality `ω` of the project's Fermi label: `0 ↦ +1`, `1 ↦ -1`. -/
def gmt20Chirality : Fin 2 → ℤˣ := ![1, -1]

private theorem momentumNorm_smul (c : ℝ) (u : ℝ × ℝ) :
    momentumNorm (c • u) = |c| * momentumNorm u := by
  unfold momentumNorm
  have h : (c • u).1 ^ 2 + (c • u).2 ^ 2 = c ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- GMT20 (6.6) in the chart `p = A q`, `c₀ = 2 d_*`: `χ̄_j(A q) = χ(A q / s_j)`. -/
theorem irCutoff_matching (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    (gmt20MatchingParameters D).irCutoff (gmt20MatchingRadius D) j (D.A q) =
      adaptedInfraredCutoff D j q := by
  have hd := D.shell.dStar.property
  set x : ℝ := (2 : ℝ) ^ j * momentumNorm (D.A q) / D.shell.dStar.val with hx
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg (by positivity) (momentumNorm_nonneg _)) hd.le
  have hl : (gmt20MatchingParameters D).irCutoff (gmt20MatchingRadius D) j (D.A q) =
      (if x ≤ 1 then (1 : ℝ) else D.shell.chi (x, 0)) := by
    change (gmt20ProfileOfShell D.shell).toFun
      (2 * ((2 : ℝ) ^ j * momentumNorm (D.A q)) / (2 * D.shell.dStar.val)) = _
    have harg : 2 * ((2 : ℝ) ^ j * momentumNorm (D.A q)) / (2 * D.shell.dStar.val) = x := by
      rw [hx]
      field_simp
    rw [harg]
    rfl
  rw [hl, shell_chi_axis_eq D.shell hx0]
  unfold adaptedInfraredCutoff
  rw [map_smul]
  apply D.shell.chi_radial
  rw [momentumNorm_axis, abs_of_nonneg hx0, momentumNorm_smul, hx]
  have hs : 0 < infraredScale D.shell j := div_pos hd (by positivity)
  rw [abs_of_pos (inv_pos.mpr hs)]
  unfold infraredScale
  field_simp

/-- The GMT single-scale cutoff `f_j = χ̄_j - χ̄_{j+1}` is the project's shell cutoff. -/
theorem irShell_matching (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    (gmt20MatchingParameters D).irShell (gmt20MatchingRadius D) j (D.A q) =
      adaptedInfraredShellCutoff D j q := by
  unfold GMT20Parameters.irShell adaptedInfraredShellCutoff
  rw [irCutoff_matching, irCutoff_matching]

/-- GMT20 (4.6) in the chart `p = A q`: the project's linear symbol is
`L_ω(q) = i ω D̄_ω(M A q)`. -/
theorem linearDispersion_eq_gmt20Dispersion (D : AdaptedInfraredCutoffData) (w : Fin 2)
    (q : ℝ × ℝ) :
    linearDispersion D.shell w q = Complex.I * (((gmt20Chirality w : ℤˣ) : ℤ) : ℂ) *
      (gmt20MatchingParameters D).dispersion (gmt20Chirality w)
        ((gmt20MatchingParameters D).chart (D.A q)) := by
  rw [GMT20Parameters.dispersion_chart, gmt20MatchingParameters_sqrtDisc,
    linearDispersion_eq_referenceIsotropicDirac]
  fin_cases w
  · simp only [referenceIsotropicDirac, gmt20Chirality]
    simp
    linear_combination ((D.A q).1 : ℂ) * Complex.I_sq
  · simp only [referenceIsotropicDirac, gmt20Chirality]
    simp
    linear_combination (-((D.A q).1 : ℂ)) * Complex.I_sq

private theorem chirality_sq (w : Fin 2) : ((((gmt20Chirality w : ℤˣ) : ℤ) : ℂ)) ^ 2 = 1 := by
  fin_cases w <;> simp [gmt20Chirality]

private theorem absorbed_algebra (a f c Dbar u : ℂ) (hu : u ^ 2 = 1) :
    a * (f / (c * (Complex.I * u * Dbar))) = -(Complex.I * u) * (f * a / c / Dbar) := by
  have hinv : (Complex.I * u)⁻¹ = -(Complex.I * u) := by
    apply inv_eq_of_mul_eq_one_right
    linear_combination (-u ^ 2) * Complex.I_sq + hu
  have hinv' : (Complex.I * u * Dbar)⁻¹ = -(Complex.I * u) * Dbar⁻¹ := by
    rw [mul_inv, hinv]
  simp only [div_eq_mul_inv]
  rw [mul_inv c, hinv']
  ring

/-- Every shell of the canonical reference pairing (shell `0` the matching shell, shell `j ≥ 1`
absorbed with `z_j`) is, in the chart `p = A q`, the GMT17 absorbed propagator
`-iω f̃_j(A q)/D̄_ω(M A q)` at the same index `j` (GMT17 (6.45), (6.72)–(6.73); manuscript
§5.4.2 [`sec:critical-flow`]). -/
theorem criticalCanonicalShell_eq_gmt20AbsorbedShell (D : AdaptedInfraredCutoffData)
    (z Z : ℕ → ℝ) (hz : z 0 = 0) (hZ : Z 0 = 1) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalCausalShells (criticalHalfCutoff D)
        (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) true)
        z Z true j w q =
      -(Complex.I * (((gmt20Chirality w : ℤˣ) : ℤ) : ℂ)) *
        ((gmt20MatchingParameters D).absorbedShell (gmt20MatchingRadius D) j (z j : ℂ) (D.A q) /
          (gmt20MatchingParameters D).dispersion (gmt20Chirality w)
            ((gmt20MatchingParameters D).chart (D.A q))) := by
  rw [criticalCausalShells_eq_outer D z Z hz hZ true j]
  simp only [jetWickAdaptedRunningMultiplier, ite_true]
  rw [linearDispersion_eq_gmt20Dispersion D w q]
  unfold GMT20Parameters.absorbedShell
  rw [irShell_matching, irCutoff_matching]
  exact absorbed_algebra _ _ _ _ _ (chirality_sq w)

/-! ### Induction over the integrations: reduction to the per-step jet identities -/

private theorem twoPointKernel_zero (c0 L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) :
    GMT20Parameters.twoPointKernel c0 L 0 n w = 0 := by
  classical
  unfold GMT20Parameters.twoPointKernel GMT20Parameters.pairCoeff
  split_ifs <;> simp

/-- Before the first integration the scalar ratio is zero (`Z̄_0 = 1`). -/
theorem pureLocalScalarRatio_zero_index (P : GMT20Parameters) (c0 t : ℝ) :
    P.pureLocalScalarRatio c0 t 0 = 0 := by
  have hgrad : ((GMT20Parameters.limitLocalValues c0 (P.pureLocalPotential c0 t 0)).grad 1).2
      = 0 := by
    simp only [GMT20Parameters.pureLocalPotential, GMT20Parameters.limitLocalValues,
      GMT20Parameters.finiteLocalValues, twoPointKernel_zero, sub_self, add_zero, mul_zero]
    exact tendsto_const_nhds.limUnder_eq
  simp only [GMT20Parameters.pureLocalScalarRatio, GMT20Parameters.scalarRatio, hgrad, neg_zero,
    zero_div]

/-- An induction over the integrations, carried out in Lean: if the GMT scalar ratios on the history
`ρ t` are real and satisfy the project's scalar recursion on the history `t`, and the GMT local
quartic value after step `j` is `ρ` times the project's quartic readout, then the two normalized
betas agree in coupling units `ρ` at the same index `j`. A conditional helper. The paper does not
use `pureLocalBeta`, whose recursion starts from the zero potential and has local quartic endpoints
only. Lemma 5.23 [`lem:reference-localization-comparison`] instead bounds by `C|t|² 2^{-j/2}`, for small real `t`, the
difference between the reference quartic increment `B̂_j^R(t,…,t)` and `Δ/4` times the full
massless quartic increment of GMT17 (6.49)–(6.53) at the constant normalized quartic history
`4t/Δ`, with the full scalar ratios recomputed on that history and the bare plaquette parameter
fixed by GMT17 (6.50) (eq. (5.16) [`eq:reference-beta-difference`]). -/
theorem normalizedPureReferenceBeta_eq_pureLocalBeta_of_jet_transport
    (D : AdaptedInfraredCutoffData) (P : GMT20Parameters) (c0 ρ t : ℝ) (hρ : ρ ≠ 0)
    (z : ℕ → ℝ) (hz : ∀ k, P.pureLocalScalarRatio c0 (ρ * t) k = (z k : ℂ))
    (hscalar : ∀ j, z (j + 1) = (criticalCanonicalNormalizationJet D (fun _ => t)).scalarJet j
      (fun _ => t) (fun i => z i.val))
    (hquartic : ∀ j,
      (GMT20Parameters.limitLocalValues c0 (P.pureLocalPotential c0 (ρ * t) (j + 1))).quartic =
        ((ρ * ((criticalCanonicalReferenceUnrescaled D (fun _ => t) z j).localReadout
          (infraredScale D.shell (j + 1))).quartic.re : ℝ) : ℂ))
    (j : ℕ) :
    normalizedPureReferenceBeta D (fun _ => t) j = ρ⁻¹ * (P.pureLocalBeta c0 (ρ * t) j).re := by
  have hz0 : z 0 = 0 := by
    have h := hz 0
    rw [pureLocalScalarRatio_zero_index] at h
    exact_mod_cast h.symm
  let K := criticalCanonicalNormalizationJet D (fun _ => t)
  let R := criticalCausalNormalization K
  have hR : R.z = z := by
    funext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => exact R.z_zero.trans hz0.symm
      | succ m =>
        rw [(R.step m).1, hscalar m]
        have hh : (fun i : Fin (m + 1) => R.z i.val) = fun i => z i.val :=
          funext fun i => ih i.val i.isLt
        rw [hh]
        rfl
  change _ / (1 + R.z (j + 1)) ^ 2 - t = _
  rw [show (criticalCausalNormalization (criticalCanonicalNormalizationJet D (fun _ => t))).z =
    R.z from rfl, hR, sourceRGAction_localPart_mk]
  unfold GMT20Parameters.pureLocalBeta
  rw [hquartic j, hz (j + 1)]
  set X := ((criticalCanonicalReferenceUnrescaled D (fun _ => t) z j).localReadout
    (infraredScale D.shell (j + 1))).quartic.re
  have hc : ((ρ * X : ℝ) : ℂ) / (1 + (z (j + 1) : ℂ)) ^ 2 - ((ρ * t : ℝ) : ℂ) =
      ((ρ * X / (1 + z (j + 1)) ^ 2 - ρ * t : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hc, Complex.ofReal_re]
  field_simp

/-- The corrected identification follows from the per-step jet identities on every
small history. A conditional helper: `hjets` is the open part. -/
theorem normalizedBetaGMT17IdentificationOn_of_jet_transport (D : AdaptedInfraredCutoffData)
    (P : GMT20Parameters) (c0 ρ ε₀ : ℝ) (hρ : ρ ≠ 0)
    (hjets : ∀ t : ℝ, |t| < ε₀ → ∃ z : ℕ → ℝ,
      (∀ k, P.pureLocalScalarRatio c0 (ρ * t) k = (z k : ℂ)) ∧
      (∀ j, z (j + 1) = (criticalCanonicalNormalizationJet D (fun _ => t)).scalarJet j
        (fun _ => t) (fun i => z i.val)) ∧
      ∀ j,
        (GMT20Parameters.limitLocalValues c0 (P.pureLocalPotential c0 (ρ * t) (j + 1))).quartic =
          ((ρ * ((criticalCanonicalReferenceUnrescaled D (fun _ => t) z j).localReadout
            (infraredScale D.shell (j + 1))).quartic.re : ℝ) : ℂ)) :
    NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀ := by
  intro t ht j
  obtain ⟨z, hz, hscalar, hquartic⟩ := hjets t ht
  exact normalizedPureReferenceBeta_eq_pureLocalBeta_of_jet_transport D P c0 ρ t hρ z hz
    hscalar hquartic j

/-- A one-shell jet identification for real prescribed prefixes implies
that the square-carrier scalar history is real and equals the canonical
history. The comparison uses only agreement through the incoming scale. -/
theorem normalizedBetaGMT17IdentificationOn_of_causalJetComparison
    (D : AdaptedInfraredCutoffData) (P : GMT20Parameters) (c0 ρ ε₀ : ℝ) (hρ : ρ ≠ 0)
    (hjet : ∀ t : ℝ, |t| < ε₀ → ∀ (j : ℕ) (z : ℕ → ℝ),
      (∀ k ≤ j, P.pureLocalScalarRatio c0 (ρ*t) k = (z k : ℂ)) →
      let U := criticalCanonicalReferenceUnrescaled D (fun _ => t) z j
      P.pureLocalScalarRatio c0 (ρ*t) (j+1) = (criticalReferenceScalarReadout D j U : ℂ) ∧
      (GMT20Parameters.limitLocalValues c0 (P.pureLocalPotential c0 (ρ*t) (j+1))).quartic =
        ((ρ * (U.localReadout (infraredScale D.shell (j+1))).quartic.re : ℝ) : ℂ)) :
    NormalizedBetaGMT17IdentificationOn D P c0 ρ ε₀ := by
  apply normalizedBetaGMT17IdentificationOn_of_jet_transport D P c0 ρ ε₀ hρ
  intro t ht
  let J := criticalCanonicalNormalizationJet D (fun _ => t)
  let H := criticalCausalNormalization J
  have hstep (j : ℕ) : H.z (j+1) = criticalReferenceScalarReadout D j
      (criticalCanonicalReferenceUnrescaled D (fun _ => t) H.z j) := by
    have hl k (hk : k ≤ j) : criticalExtendPrefix (fun _ : Fin (j+1) => t) k = t :=
      dite_eq_left (Nat.lt_succ_of_le hk)
    have hz k (hk : k ≤ j) :
        criticalExtendPrefix (fun i : Fin (j+1) => H.z i.val) k = H.z k :=
      dite_eq_left (Nat.lt_succ_of_le hk)
    have he := criticalCanonicalReferenceUnrescaled_congr_prefix D j hl hz
    exact (H.step j).1.trans (congrArg (criticalReferenceScalarReadout D j) he)
  have hmatch k : P.pureLocalScalarRatio c0 (ρ*t) k = (H.z k : ℂ) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rw [pureLocalScalarRatio_zero_index,H.z_zero,Complex.ofReal_zero]
      | succ j =>
        rw [hstep]
        exact (hjet t ht j H.z (fun k hk => ih k (Nat.lt_succ_of_le hk))).1
  exact ⟨H.z,hmatch,fun j => (H.step j).1,
    fun j => (hjet t ht j H.z (fun k _ => hmatch k)).2⟩

end TiltedIsing.Impl.Reference
