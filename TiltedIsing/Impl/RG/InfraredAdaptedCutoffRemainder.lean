-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderJets
public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderSymbolJets
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
public import TiltedIsing.Impl.RG.InfraredCovarianceMomentumPowers
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Tactic

/-! # Linear comparison and quadratic remainder for adapted infrared shells

The definitions and bounds in this module implement the comparison part of §5.4.1 [`sec:infrared-scales`]
the source and the covariance estimates of
`lem:infrared-covariance`, transported to the fixed adapted chart.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff FourierTransform Topology InnerProductSpace

namespace TiltedIsing.Impl.RG

/-- The linear comparison multiplier for the adapted shell `χ(Aq/s_j)/L_ω(q)`.
The totalized quotient is zero where the linear denominator vanishes; the adapted shell also
vanishes on a neighborhood of that zero. -/
@[expose] noncomputable def adaptedLinearInfraredShellMultiplier
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  if _h : linearDispersion D.shell flavor q ≠ 0 then
    (adaptedInfraredShellCutoff D j q : ℂ) / linearDispersion D.shell flavor q
  else 0

/-- The adapted linear comparison covariance `g^lin_{j,ω}`. -/
@[expose] noncomputable def adaptedLinearInfraredShellCovarianceInterpolation
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℝ × ℝ) : ℂ :=
  shellInverseFourierInterpolation (adaptedLinearInfraredShellMultiplier D j flavor) x

/-- The sampled lattice kernel of the adapted linear comparison covariance. -/
@[expose] noncomputable def adaptedLinearInfraredShellCovariance
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  shellInverseFourier (adaptedLinearInfraredShellMultiplier D j flavor) x

/-- The continuous covariance remainder `r_{j,ω}=g_{j,ω}-g^lin_{j,ω}`. -/
@[expose] noncomputable def adaptedInfraredShellRemainderInterpolation
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℝ × ℝ) : ℂ :=
  adaptedInfraredShellCovarianceInterpolation D j flavor x -
    adaptedLinearInfraredShellCovarianceInterpolation D j flavor x

/-- The lattice covariance remainder `r_{j,ω}=g_{j,ω}-g^lin_{j,ω}`. -/
@[expose] noncomputable def adaptedInfraredShellRemainder
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) : ℂ :=
  shellInverseFourier (fun q => adaptedInfraredShellMultiplier D j flavor q -
    adaptedLinearInfraredShellMultiplier D j flavor q) x

/-- The scale-one adapted linear multiplier. -/
@[expose] noncomputable def adaptedRescaledLinearShellMultiplier
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  (infraredScale D.shell j : ℂ) *
    adaptedLinearInfraredShellMultiplier D j flavor (infraredScale D.shell j • q)

/-- The normalized difference of the actual and linear scale-one multipliers. -/
@[expose] noncomputable def adaptedRescaledShellRemainderSymbol
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ) : ℂ :=
  ((adaptedRescaledShellMultiplier D j flavor q -
    adaptedRescaledLinearShellMultiplier D j flavor q) /
      (infraredScale D.shell j : ℂ))

/-- Elliptic momentum annulus selected by the adapted cutoff at scale `j`. -/
@[expose] def adaptedInfraredMomentumAnnulus (D : AdaptedInfraredCutoffData) (j : ℕ) :
    Set (ℝ × ℝ) :=
  {q | infraredScale D.shell j / 2 ≤ momentumNorm (D.A q) ∧
    momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j}

/-- Complex `L²` space on the adapted elliptic momentum annulus. -/
noncomputable abbrev AdaptedInfraredMomentumL2 (D : AdaptedInfraredCutoffData) (j : ℕ) :=
  Lp ℂ 2 (volume.restrict (adaptedInfraredMomentumAnnulus D j))

/-- A concrete annular Gram representation of an adapted lattice kernel. -/
def HasAdaptedInfraredGramRepresentation (D : AdaptedInfraredCutoffData) (j : ℕ)
    (f : ℤ × ℤ → ℂ) (bound : ℝ) : Prop :=
  ∃ A B : (ℤ × ℤ) → AdaptedInfraredMomentumL2 D j,
    (∀ x y, f (x - y) = ⟪A x, B y⟫_ℂ) ∧
    (∀ x, ‖A x‖ ≤ bound) ∧ (∀ y, ‖B y‖ ≤ bound)

/-- Pointwise derivative decay and weighted lattice bounds for the adapted covariance remainder. -/
@[expose] def AdaptedInfraredRemainderSpatialEstimates (D : AdaptedInfraredCutoffData)
    (m : ℕ) (C c : ℝ) : Prop :=
  ∀ a b : ℕ, a + b = m → ∀ j flavor,
    (∀ x, ‖shellMultiPartial (adaptedInfraredShellRemainderInterpolation D j flavor)
      (a, b) x‖ ≤ C * infraredScale D.shell j ^ (2 + m) *
        Real.exp (-c * Real.sqrt (infraredScale D.shell j * momentumNorm x))) ∧
    (let g := fun x : ℤ × ℤ => shellMultiPartial
      (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) (x.1, x.2)
     Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
       (infraredScale D.shell j * momentumNorm (x.1, x.2))) * ‖g x‖) ∧
     infraredWeightedL1 (infraredScale D.shell j) c g ≤
       C * infraredScale D.shell j ^ m)

/-- The linear differential has norm `|Aq|` in either flavor. -/
theorem adaptedLinearDispersion_norm (D : AdaptedInfraredCutoffData)
    (flavor : Fin 2) (q : ℝ × ℝ) :
    ‖linearDispersion D.shell flavor q‖ = momentumNorm (D.A q) := by
  fin_cases flavor
  · exact D.linear_plus_norm q
  · change ‖linearDispersion D.shell 1 q‖ = momentumNorm (D.A q)
    rw [D.linear_minus_reflection, norm_neg, norm_star, D.linear_plus_norm]

/-- Nonzero adapted shell cutoff values lie in the adapted elliptic annulus. -/
theorem adaptedRescaledShellCutoff_ne_zero_implies_window
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ)
    (h : adaptedRescaledShellCutoff D j q ≠ 0) :
    1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2 := by
  exact adaptedRescaledShellCutoff_window D j q h

/-- The linear scale-one multiplier is the adapted profile divided by the linear dispersion. -/
theorem adaptedRescaledLinearShellMultiplier_eq_normalized
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    adaptedRescaledLinearShellMultiplier D j flavor = fun q =>
      (adaptedRescaledShellCutoff D j q : ℂ) *
        (linearDispersion D.shell flavor q)⁻¹ := by
  funext q
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcut := adaptedInfraredShellCutoff_rescale D j q
  rw [adaptedRescaledLinearShellMultiplier, adaptedLinearInfraredShellMultiplier,
    hcut]
  change (s : ℂ) * (if h : linearDispersion D.shell flavor (s • q) ≠ 0 then
      ((adaptedRescaledShellCutoff D j q : ℂ) /
        linearDispersion D.shell flavor (s • q)) else 0) = _
  by_cases h : linearDispersion D.shell flavor (s • q) = 0
  · have hL : linearDispersion D.shell flavor q = 0 := by
      have he := (D.shell.differential flavor).map_smul s q
      change D.shell.differential flavor (s • q) = 0 at h
      rw [h] at he
      exact (smul_eq_zero.mp he.symm).resolve_left hs.ne'
    simp [h, hL]
  · have hne : linearDispersion D.shell flavor (s • q) ≠ 0 := fun he => h he
    have hscale : linearDispersion D.shell flavor (s • q) =
        (s : ℂ) * linearDispersion D.shell flavor q :=
      (D.shell.differential flavor).map_smul s q
    rw [dif_pos hne, hscale]
    field_simp [hsC, hne]

/-- The linear adapted multiplier is smooth and compactly supported in its elliptic annulus. -/
theorem adaptedRescaledLinearShellMultiplier_contDiff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (adaptedRescaledLinearShellMultiplier D j flavor) := by
  let f := linearDispersion D.shell flavor
  let ann := {q : ℝ × ℝ | 1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2}
  let U := {q | f q ≠ 0}
  let V := annᶜ
  have hf : ContDiff ℝ ∞ f := (D.shell.differential flavor).contDiff
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hc : Continuous (fun q : ℝ × ℝ => momentumNorm (D.A q)) := by
    unfold momentumNorm
    fun_prop
  have hann : IsClosed ann := by
    exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
  have hV : IsOpen V := hann.isOpen_compl
  have hcut : ContDiff ℝ ∞ (fun q => (adaptedRescaledShellCutoff D j q : ℂ)) :=
    (adaptedRescaledShellCutoff_isGevreyTwo D j).1
  have hOnU : ContDiffOn ℝ ∞ (adaptedRescaledLinearShellMultiplier D j flavor) U := by
    have hinv : ContDiffOn ℝ ∞ (fun q => (f q)⁻¹) U :=
      hf.contDiffOn.inv (fun _ hq => hq)
    have hp := hcut.contDiffOn.mul hinv
    apply hp.congr
    intro q hq
    rw [adaptedRescaledLinearShellMultiplier_eq_normalized]
  have hzeroV : ∀ q ∈ V,
      adaptedRescaledLinearShellMultiplier D j flavor q = 0 := by
    intro q hq
    rw [adaptedRescaledLinearShellMultiplier_eq_normalized]
    have hcut0 : adaptedRescaledShellCutoff D j q = 0 := by
      by_contra hz
      exact hq (adaptedRescaledShellCutoff_ne_zero_implies_window D j q hz)
    simp [hcut0]
  have hOnV : ContDiffOn ℝ ∞ (adaptedRescaledLinearShellMultiplier D j flavor) V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    exact hzeroV q hq
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hq : q ∈ ann
      · left
        change f q ≠ 0
        apply norm_pos_iff.mp
        rw [adaptedLinearDispersion_norm]
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hq.1
      · exact Or.inr hq
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hU hV

/-- Uniformly on an arbitrary fixed product-norm ball, the normalized quadratic Taylor
remainder has factorial-square jets. -/
theorem normalizedRescaledDispersionRemainder_uniform_derivatives_on_ball
    (D : InfraredShellData) (radius : ℝ) (hradius : 0 ≤ radius) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ j flavor q, ‖q‖ ≤ radius → ∀ n : ℕ,
      ‖iteratedFDeriv ℝ n (normalizedRescaledDispersionRemainder D j flavor) q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ) ^ 2 := by
  obtain ⟨hf, A₀, R₀, hA₀, hR₀, hb⟩ := D.D_gevreyTwo
  let M := A₀ * R₀ ^ 2 * (Nat.factorial 2 : ℝ) ^ 2
  let S := max D.dStar.1 1
  let B := max (R₀ * S) 1
  let A := A₀ + M * (radius + 1) ^ 2 + M * (radius + 1) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hS : 1 ≤ S := le_max_right _ _
  have hB : 1 ≤ B := le_max_right _ _
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, B, hA, lt_of_lt_of_le zero_lt_one hB, ?_⟩
  intro j flavor q hq n
  let s := infraredScale D j
  have hs : 0 < s := by simp [s, infraredScale, D.dStar.property]
  have hsS : s ≤ S := (infraredScale_le_dStar D j).trans (le_max_left _ _)
  have hq' : ‖q‖ ≤ radius + 1 := hq.trans (le_add_of_nonneg_right (by norm_num))
  have hderiv := (D.hasDifferential flavor).fderiv
  have htaylor := infrared_quadratic_taylor_bound hf M hM.le (hb 2)
    (D.p flavor) (s • q)
  rw [D.zero, sub_zero, hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at htaylor
  have hs' : 0 < infraredScale D j := by simpa [s] using hs
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, normalizedRescaledDispersionRemainder,
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    change ‖D.D (D.p flavor + infraredScale D j • q) -
      D.differential flavor (infraredScale D j • q)‖ /
        |infraredScale D j| ^ 2 ≤ A
    rw [abs_of_pos hs']
    apply (div_le_iff₀ (sq_pos_of_pos hs')).mpr
    calc
      _ ≤ M * (s * ‖q‖) ^ 2 := htaylor
      _ ≤ M * (s * (radius + 1)) ^ 2 := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hq' hs.le) 2
        · exact hM.le
      _ = M * s ^ 2 * (radius + 1) ^ 2 := by ring
      _ ≤ A * s ^ 2 := by
        have hfac : M * (radius + 1) ^ 2 ≤ A := by dsimp [A]; nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hfac (sq_nonneg s)]
  rcases n with _ | n
  · rw [norm_iteratedFDeriv_one, normalizedRescaledDispersionRemainder_fderiv,
      norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hvar := infrared_fderiv_sub_le hf M (hb 2) (D.p flavor) (s • q)
    rw [hderiv, norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hvar
    have hlow : s⁻¹ * ‖fderiv ℝ D.D (D.p flavor + s • q) - D.differential flavor‖ ≤
        M * (radius + 1) := by
      apply (inv_mul_le_iff₀ hs).mpr
      nlinarith [mul_le_mul_of_nonneg_left hq' (show 0 ≤ M * s by positivity)]
    norm_num only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, pow_one, one_pow, mul_one]
    have hcoef : M * (radius + 1) ≤ A := by dsimp [A]; nlinarith
    have hbound : M * (radius + 1) ≤ A * B := by
      calc
        _ ≤ A := hcoef
        _ ≤ A * B := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hB)]
    exact hlow.trans hbound
  · let F := fun y : ℝ × ℝ => D.D (D.p flavor + y) - D.differential flavor y
    have hF : ContDiff ℝ ∞ F :=
      (hf.comp (contDiff_const.add contDiff_id)).sub (D.differential flavor).contDiff
    have he : normalizedRescaledDispersionRemainder D j flavor =
        fun y => ((s : ℂ) ^ 2)⁻¹ • F (s • y) := by
      funext y
      simp only [normalizedRescaledDispersionRemainder, F, localDispersion,
        linearDispersion, smul_eq_mul, div_eq_mul_inv, s]
      ring
    have hFs : ContDiff ℝ ∞ (fun y => F (s • y)) := hF.comp (contDiff_id.const_smul s)
    rw [he, iteratedFDeriv_const_smul_apply'
      (hFs.contDiffAt.of_le (by simp)), norm_smul,
      norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hdil := infrared_iteratedFDeriv_translate_scale_bound hF 0 s hs (n + 2) q
    simp only [zero_add] at hdil
    have hhigh : ‖iteratedFDeriv ℝ (n + 2) F (s • q)‖ ≤
        A₀ * R₀ ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
      change ‖iteratedFDeriv ℝ (n + 2)
        (fun y => D.D (D.p flavor + y) - D.differential flavor y) (s • q)‖ ≤ _
      have hshift : ContDiff ℝ ∞ (fun y => D.D (D.p flavor + y)) :=
        hf.comp (contDiff_const.add contDiff_id)
      rw [infrared_iteratedFDeriv_sub_linear_high hshift]
      rw [iteratedFDeriv_comp_add_left]
      exact hb _ _
    have hpow : s ^ n ≤ S ^ n := pow_le_pow_left₀ hs.le hsS n
    calc
      _ ≤ (s ^ 2)⁻¹ *
          ((A₀ * R₀ ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2) * s ^ (n + 2)) :=
        mul_le_mul_of_nonneg_left
          (hdil.trans (mul_le_mul_of_nonneg_right hhigh (by positivity))) (by positivity)
      _ = A₀ * R₀ ^ 2 * (R₀ ^ n * s ^ n) *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        rw [pow_add]
        field_simp
        ring
      _ ≤ A₀ * R₀ ^ 2 * (R₀ ^ n * S ^ n) *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        have hcoeff : 0 ≤ A₀ * R₀ ^ 2 * R₀ ^ n := by positivity
        have h := mul_le_mul_of_nonneg_left hpow hcoeff
        nlinarith [mul_nonneg hcoeff (sq_nonneg (Nat.factorial (n + 2) : ℝ))]
      _ = A₀ * R₀ ^ 2 * (R₀ * S) ^ n *
          (Nat.factorial (n + 2) : ℝ) ^ 2 := by rw [mul_pow]
      _ ≤ A * B ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 := by
        have hpowB : (R₀ * S) ^ n ≤ B ^ n :=
          pow_le_pow_left₀ (by positivity) (le_max_left _ _) n
        have hBpow : B ^ n ≤ B ^ (n + 2) := by gcongr; omega
        have hcoef : A₀ * R₀ ^ 2 ≤ A := by
          dsimp [A, M]
          nlinarith [sq_nonneg (Nat.factorial 2 : ℝ)]
        have hfirst : A₀ * R₀ ^ 2 * (R₀ * S) ^ n ≤ A * B ^ n := by
          exact mul_le_mul hcoef hpowB (by positivity) (by positivity)
        have hsecond : A * B ^ n ≤ A * B ^ (n + 2) :=
          mul_le_mul_of_nonneg_left hBpow hA.le
        calc
          _ ≤ A * B ^ n * (Nat.factorial (n + 2) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hfirst (by positivity)
          _ ≤ A * B ^ (n + 2) * (Nat.factorial (n + 2) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hsecond (by positivity)


/-- Uniform Gevrey jets for the linear reciprocal denominator on an adapted elliptic shell.
The lower bound is `|L_ω(q)|=|Aq|`; derivatives of the linear map are bounded on the fixed
`A⁻¹`-controlled ball. -/
theorem adaptedLinearDispersion_inverse_uniform_jets (D : AdaptedInfraredCutoffData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ flavor q,
      1 / 2 ≤ momentumNorm (D.A q) → momentumNorm (D.A q) ≤ 2 → ∀ a b : ℕ,
      ‖shellMultiPartial (fun y => (linearDispersion D.shell flavor y)⁻¹) (a, b) q‖ ≤
        C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  let radius := 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hradius : 0 ≤ radius := by dsimp [radius]; positivity
  let A₀ := 1 + ∑ flavor : Fin 2,
    ((radius + 1) * ‖D.shell.differential flavor‖ + ‖D.shell.differential flavor‖)
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hderiv (flavor : Fin 2) (q : ℝ × ℝ) (hq : ‖q‖ ≤ radius) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (linearDispersion D.shell flavor) q‖ ≤ A₀ := by
    change ‖iteratedFDeriv ℝ n (D.shell.differential flavor) q‖ ≤ A₀
    rcases n with _ | n
    · simp only [norm_iteratedFDeriv_zero]
      have h := (D.shell.differential flavor).le_opNorm q
      have hnorm : ‖q‖ ≤ radius + 1 := hq.trans (by linarith)
      have hterm := Finset.single_le_sum
        (f := fun i : Fin 2 => (radius + 1) * ‖D.shell.differential i‖ +
          ‖D.shell.differential i‖)
        (fun _ _ => by positivity) (Finset.mem_univ flavor)
      dsimp [A₀]
      nlinarith [mul_le_mul_of_nonneg_left hnorm (norm_nonneg (D.shell.differential flavor))]
    · rcases n with _ | n
      · rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one,
          (D.shell.differential flavor).fderiv]
        have hterm := Finset.single_le_sum
          (f := fun i : Fin 2 => (radius + 1) * ‖D.shell.differential i‖ +
            ‖D.shell.differential i‖)
          (fun _ _ => by positivity) (Finset.mem_univ flavor)
        dsimp [A₀]
        have hcoef : ‖D.shell.differential flavor‖ ≤
            (radius + 1) * ‖D.shell.differential flavor‖ +
              ‖D.shell.differential flavor‖ := by
          have hr : 1 ≤ radius + 1 := by linarith [hradius]
          calc
            ‖D.shell.differential flavor‖ =
                1 * ‖D.shell.differential flavor‖ := by ring
            _ ≤ (radius + 1) * ‖D.shell.differential flavor‖ :=
              mul_le_mul_of_nonneg_right hr (norm_nonneg _)
            _ ≤ (radius + 1) * ‖D.shell.differential flavor‖ +
                ‖D.shell.differential flavor‖ := le_add_of_nonneg_right (norm_nonneg _)
        linarith
      · have hz : ‖iteratedFDeriv ℝ (n + 1 + 1) (D.shell.differential flavor) q‖ = 0 := by
          rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
          rw [show fderiv ℝ (⇑(D.shell.differential flavor)) =
            (fun _ => D.shell.differential flavor) by
              funext y; exact (D.shell.differential flavor).fderiv]
          simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        simpa only [show n + 1 + 1 = n + 2 by omega, hz] using (by positivity :
          (0 : ℝ) ≤ A₀)
  let R₀ := 4 * (1 + 2 * A₀)
  have hR₀ : 0 < R₀ := by dsimp [R₀]; positivity
  refine ⟨2, R₀, by norm_num, hR₀, ?_⟩
  intro flavor q hlo hupp a b
  let f := linearDispersion D.shell flavor
  let U := {y | f y ≠ 0}
  have hf : ContDiff ℝ ∞ f := (D.shell.differential flavor).contDiff
  have hU : IsOpen U := isOpen_ne_fun hf.continuous continuous_const
  have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr; exact momentumProductNorm_le _
  have hqball : ‖q‖ ≤ radius := by
    dsimp [radius]
    calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
        hqnorm.trans (mul_le_mul_of_nonneg_left hupp (norm_nonneg _))
      _ ≤ 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
        nlinarith [le_max_left ‖D.A.symm.toContinuousLinearMap‖ 1]
  have hq : q ∈ U := by
    change f q ≠ 0
    apply norm_pos_iff.mp
    rw [adaptedLinearDispersion_norm]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hlo
  have hlinlower : (1 / 2 : ℝ) ≤ ‖f q‖ := by
    rw [adaptedLinearDispersion_norm]
    exact hlo
  have hjets : ∀ a' b', ‖shellMultiPartial f (a', b') q‖ ≤
      A₀ * 1 ^ (a' + b') * (Nat.factorial (a' + b') : ℝ) ^ 2 := by
    intro a' b'
    exact (shellMultiPartial_norm_le_iteratedFDeriv hU hf.contDiffOn q hq a' b').trans
      (calc
        _ ≤ A₀ * (Nat.factorial (a' + b') : ℝ) ^ 2 := by
          have hfact : (1 : ℝ) ≤ (Nat.factorial (a' + b') : ℝ) := by
            have hfactN : 1 ≤ Nat.factorial (a' + b') :=
              Nat.succ_le_iff.mpr (Nat.factorial_pos _)
            exact_mod_cast hfactN
          nlinarith [hderiv flavor q hqball (a' + b'), sq_nonneg
            ((Nat.factorial (a' + b') : ℝ) - 1)]
        _ = A₀ * 1 ^ (a' + b') * (Nat.factorial (a' + b') : ℝ) ^ 2 := by
          simp [one_pow, mul_one])
  have hinv := shellMultiPartial_inverse_gevreyTwo hU hf.contDiffOn (fun _ hx => hx)
    q hq (1 / 2) A₀ 1 (by norm_num) hA₀ zero_lt_one hlinlower hjets a b
  simpa [R₀] using hinv

/-- Exact cancellation formula for the adapted actual-minus-linear shell symbol. -/
theorem adaptedRescaledShellRemainderSymbol_eq_taylor_factors
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hd : adaptedNormalizedRescaledDispersion D j flavor q ≠ 0)
    (hl : linearDispersion D.shell flavor q ≠ 0) :
    adaptedRescaledShellRemainderSymbol D j flavor q =
      -(adaptedRescaledShellCutoff D j q : ℂ) *
        normalizedRescaledDispersionRemainder D.shell j flavor q *
        (adaptedNormalizedRescaledDispersion D j flavor q)⁻¹ *
        (linearDispersion D.shell flavor q)⁻¹ := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hdiff : adaptedNormalizedRescaledDispersion D j flavor q -
      linearDispersion D.shell flavor q = (s : ℂ) *
        normalizedRescaledDispersionRemainder D.shell j flavor q := by
    simp only [adaptedNormalizedRescaledDispersion, normalizedRescaledDispersionRemainder,
      localDispersion, linearDispersion]
    change D.shell.D (D.shell.p flavor + s • q) / (s : ℂ) -
      D.shell.differential flavor q = _
    change D.shell.D (D.shell.p flavor + s • q) / (s : ℂ) -
      D.shell.differential flavor q = (s : ℂ) *
        ((D.shell.D (D.shell.p flavor + s • q) -
          D.shell.differential flavor (s • q)) / (s : ℂ) ^ 2)
    have hm : D.shell.differential flavor (s • q) = (s : ℂ) *
        D.shell.differential flavor q := by
      simpa [RCLike.real_smul_eq_coe_mul] using
        (D.shell.differential flavor).map_smul s q
    rw [hm]
    field_simp [hsC]
  rw [adaptedRescaledShellRemainderSymbol,
    adaptedRescaledShellMultiplier_eq_normalized,
    adaptedRescaledLinearShellMultiplier_eq_normalized]
  field_simp [hsC, hd, hl]
  have hdiff' : linearDispersion D.shell flavor q -
      adaptedNormalizedRescaledDispersion D j flavor q =
        -(s : ℂ) * normalizedRescaledDispersionRemainder D.shell j flavor q := by
    linear_combination -hdiff
  rw [hdiff']
  rw [show infraredScale D.shell j = s by rfl]
  field_simp [hsC]
  <;> ring

/-- The cancellation identity holds on a neighborhood, so all coordinate derivatives are the
derivatives of the Taylor-factor product. -/
theorem adaptedRescaledShellRemainderSymbol_partial_eq_taylor_factors
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (hd : adaptedNormalizedRescaledDispersion D j flavor q ≠ 0)
    (hl : linearDispersion D.shell flavor q ≠ 0) (a b : ℕ) :
    shellMultiPartial (adaptedRescaledShellRemainderSymbol D j flavor) (a, b) q =
      shellMultiPartial (fun y => -(adaptedRescaledShellCutoff D j y : ℂ) *
        normalizedRescaledDispersionRemainder D.shell j flavor y *
        (adaptedNormalizedRescaledDispersion D j flavor y)⁻¹ *
        (linearDispersion D.shell flavor y)⁻¹) (a, b) q := by
  have hdc : Continuous (adaptedNormalizedRescaledDispersion D j flavor) :=
    (normalizedRescaledLocalDispersion_contDiff D.shell j flavor).continuous
  have hlc : Continuous (linearDispersion D.shell flavor) :=
    (D.shell.differential flavor).continuous
  have he : adaptedRescaledShellRemainderSymbol D j flavor =ᶠ[𝓝 q]
      (fun y => -(adaptedRescaledShellCutoff D j y : ℂ) *
        normalizedRescaledDispersionRemainder D.shell j flavor y *
        (adaptedNormalizedRescaledDispersion D j flavor y)⁻¹ *
        (linearDispersion D.shell flavor y)⁻¹) := by
    filter_upwards [hdc.continuousAt.eventually_ne hd, hlc.continuousAt.eventually_ne hl]
      with y hdy hly
    exact adaptedRescaledShellRemainderSymbol_eq_taylor_factors D j flavor y hdy hly
  simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
    ← infraredDirectionalJet_eq_partialY]
  exact (infraredDirectionalJet_congr (1, 0) a
    (infraredDirectionalJet_congr (0, 1) b he)).eq_of_nhds

/-- Uniform factorial-square coordinate jets for the normalized nonlinear-minus-linear adapted
symbol. The constants depend on the fixed invertible map and its inverse, but not on `j`. -/
theorem adaptedRescaledShellRemainderSymbol_uniform_coordinate_jets
    (D : AdaptedInfraredCutoffData) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ j flavor q a b,
      ‖shellMultiPartial (adaptedRescaledShellRemainderSymbol D j flavor) (a, b) q‖ ≤
        C * R ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨Ccut, Rcut, hCcut, hRcut, hcut⟩ :=
    (adaptedRescaledShellCutoff_isGevreyTwo D 0).2
  let radius := 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hradius : 0 ≤ radius := by dsimp [radius]; positivity
  obtain ⟨Ce, Re, hCe, hRe, he⟩ :=
    normalizedRescaledDispersionRemainder_uniform_derivatives_on_ball D.shell radius hradius
  obtain ⟨Cd, Rd, hCd, hRd, hd⟩ := adaptedNormalizedDispersion_inverse_uniform_jets D
  obtain ⟨Cl, Rl, hCl, hRl, hl⟩ := adaptedLinearDispersion_inverse_uniform_jets D
  let S := max (max Rcut Re) (max Rd Rl)
  have hS : 0 < S := by dsimp [S]; positivity
  have hRcutS : Rcut ≤ S := le_trans (le_max_left _ _) (le_max_left _ _)
  have hReS : Re ≤ S := le_trans (le_max_right _ _) (le_max_left _ _)
  have hRdS : Rd ≤ S := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRlS : Rl ≤ S := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨Ccut * (Ce * (Cd * Cl)), 8 * S, by positivity, by positivity, ?_⟩
  intro j flavor q a b
  let ann := {x : ℝ × ℝ | 1 / 2 ≤ momentumNorm (D.A x) ∧ momentumNorm (D.A x) ≤ 2}
  by_cases hq : q ∈ ann
  · have hball : ‖q‖ ≤ radius := by
      dsimp [ann, radius] at hq ⊢
      calc
        ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
          calc
            ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
            _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
              D.A.symm.toContinuousLinearMap.le_opNorm _
            _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
              gcongr; exact momentumProductNorm_le _
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 :=
          mul_le_mul_of_nonneg_left hq.2 (norm_nonneg _)
        _ ≤ 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
          nlinarith [le_max_left ‖D.A.symm.toContinuousLinearMap‖ 1]
    let d := adaptedNormalizedRescaledDispersion D j flavor
    let l := linearDispersion D.shell flavor
    let e := normalizedRescaledDispersionRemainder D.shell j flavor
    let U := {x : ℝ × ℝ | d x ≠ 0 ∧ l x ≠ 0}
    have hdSmooth : ContDiff ℝ ∞ d := normalizedRescaledLocalDispersion_contDiff D.shell j flavor
    have hlSmooth : ContDiff ℝ ∞ l := (D.shell.differential flavor).contDiff
    have heSmooth : ContDiff ℝ ∞ e := normalizedRescaledDispersionRemainder_contDiff D.shell j flavor
    have hcutSmooth : ContDiff ℝ ∞ (fun x => (adaptedRescaledShellCutoff D j x : ℂ)) :=
      (adaptedRescaledShellCutoff_isGevreyTwo D 0).1
    have hU : IsOpen U := (isOpen_ne_fun hdSmooth.continuous continuous_const).inter
      (isOpen_ne_fun hlSmooth.continuous continuous_const)
    obtain ⟨δ, hδ, hdlower⟩ := adaptedNormalizedDispersion_uniform_lower D
    have hqd : d q ≠ 0 := by
      change adaptedNormalizedRescaledDispersion D j flavor q ≠ 0
      exact norm_pos_iff.mp (hδ.trans_le (hdlower j flavor q hq.1 hq.2))
    have hql : l q ≠ 0 := by
      change linearDispersion D.shell flavor q ≠ 0
      have hnorm : 0 < ‖linearDispersion D.shell flavor q‖ := by
        rw [adaptedLinearDispersion_norm]
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hq.1
      exact norm_pos_iff.mp hnorm
    have hmem : q ∈ U := ⟨hqd, hql⟩
    have hdi : ContDiffOn ℝ ∞ (fun y => (d y)⁻¹) U :=
      hdSmooth.contDiffOn.inv (fun _ hx => hx.1)
    have hli : ContDiffOn ℝ ∞ (fun y => (l y)⁻¹) U :=
      hlSmooth.contDiffOn.inv (fun _ hx => hx.2)
    have hcutjet (u v : ℕ) : ‖shellMultiPartial
        (fun y => (adaptedRescaledShellCutoff D j y : ℂ)) (u, v) q‖ ≤
        Ccut * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hj := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        hcutSmooth.contDiffOn q (Set.mem_univ q) u v
      have hsource : ‖iteratedFDeriv ℝ (u + v)
          (fun y => (adaptedRescaledShellCutoff D j y : ℂ)) q‖ ≤
          Ccut * Rcut ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
        simpa [adaptedRescaledShellCutoff] using hcut (u + v) q
      have hrate : Rcut ^ (u + v) ≤ (4 * S) ^ (u + v) :=
        pow_le_pow_left₀ (le_of_lt hRcut) (by linarith [hRcutS, hS]) _
      exact hj.trans (hsource.trans (by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hCcut.le)
          (sq_nonneg (Nat.factorial (u + v) : ℝ))))
    have hejet (u v : ℕ) : ‖shellMultiPartial e (u, v) q‖ ≤
        Ce * (2 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hder := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        heSmooth.contDiffOn q (Set.mem_univ q) u v
      have hsource := he j flavor q hball (u + v)
      have hrate : Re ^ (u + v) ≤ (2 * S) ^ (u + v) := by
        have hRe2S : Re ≤ 2 * S := by linarith [hReS, hS]
        exact pow_le_pow_left₀ hRe.le hRe2S _
      calc
        _ ≤ ‖iteratedFDeriv ℝ (u + v) e q‖ := hder
        _ ≤ Ce * Re ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := hsource
        _ ≤ Ce * (2 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrate hCe.le)
            (sq_nonneg (Nat.factorial (u + v) : ℝ))
    have hdjet (u v : ℕ) : ‖shellMultiPartial (fun y => (d y)⁻¹) (u, v) q‖ ≤
        Cd * S ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hh := hd j flavor q hq.1 hq.2 u v
      change ‖shellMultiPartial (fun y =>
        (adaptedNormalizedRescaledDispersion D j flavor y)⁻¹) (u, v) q‖ ≤ _
      have hrate : Rd ^ (u + v) ≤ S ^ (u + v) :=
        pow_le_pow_left₀ (le_of_lt hRd) hRdS _
      calc
        _ ≤ Cd * Rd ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := hh
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hCd.le)
          (sq_nonneg (Nat.factorial (u + v) : ℝ))
    have hlj (u v : ℕ) : ‖shellMultiPartial (fun y => (l y)⁻¹) (u, v) q‖ ≤
        Cl * S ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hh := hl flavor q hq.1 hq.2 u v
      change ‖shellMultiPartial (fun y =>
        (linearDispersion D.shell flavor y)⁻¹) (u, v) q‖ ≤ _
      have hrate : Rl ^ (u + v) ≤ S ^ (u + v) :=
        pow_le_pow_left₀ (le_of_lt hRl) hRlS _
      calc
        _ ≤ Cl * Rl ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := hh
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hrate hCl.le)
          (sq_nonneg (Nat.factorial (u + v) : ℝ))
    let i := fun y => (d y)⁻¹ * (l y)⁻¹
    have hi : ContDiffOn ℝ ∞ i U := hdi.mul hli
    have hijet (u v : ℕ) : ‖shellMultiPartial i (u, v) q‖ ≤
        (Cd * Cl) * (2 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      exact shellMultiPartial_mul_gevreyTwo_bound hU hdi hli q hmem Cd Cl S
        hCd.le hCl.le hS.le hdjet hlj u v
    let t := fun y => e y * i y
    have ht : ContDiffOn ℝ ∞ t U := heSmooth.contDiffOn.mul hi
    have htjet (u v : ℕ) : ‖shellMultiPartial t (u, v) q‖ ≤
        (Ce * (Cd * Cl)) * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hh := shellMultiPartial_mul_gevreyTwo_bound hU heSmooth.contDiffOn hi q hmem
        Ce (Cd * Cl) (2 * S) hCe.le (mul_nonneg hCd.le hCl.le) (by positivity)
        (fun u v => by exact hejet u v)
        hijet u v
      simpa [t, show 2 * (2 * S) = 4 * S by ring] using hh
    let cutNeg := fun y => -(adaptedRescaledShellCutoff D j y : ℂ)
    have hcutNegContDiff : ContDiff ℝ ∞ cutNeg := by
      simpa [cutNeg] using hcutSmooth.neg
    have hcutNegSmooth : ContDiffOn ℝ ∞ cutNeg U := by
      exact hcutNegContDiff.contDiffOn
    have hcutNegJet (u v : ℕ) : ‖shellMultiPartial cutNeg (u, v) q‖ ≤
        Ccut * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      have hder := shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        hcutNegContDiff.contDiffOn q (Set.mem_univ q) u v
      have hneg : ‖iteratedFDeriv ℝ (u + v) cutNeg q‖ =
          ‖iteratedFDeriv ℝ (u + v)
            (fun y => (adaptedRescaledShellCutoff D j y : ℂ)) q‖ := by
        rw [show cutNeg = -(fun y => (adaptedRescaledShellCutoff D j y : ℂ)) by rfl,
          iteratedFDeriv_neg_apply]
        simp
      calc
        _ ≤ ‖iteratedFDeriv ℝ (u + v) cutNeg q‖ := hder
        _ = _ := hneg
        _ ≤ Ccut * Rcut ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
          have hcut' := hcut (u + v) q
          have hcut'' : ‖iteratedFDeriv ℝ (u + v)
              (fun y => (adaptedRescaledShellCutoff D j y : ℂ)) q‖ ≤
              Ccut * Rcut ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
            simpa [adaptedRescaledShellCutoff] using hcut'
          exact hcut''
        _ ≤ Ccut * (4 * S) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
          have hrate : Rcut ^ (u + v) ≤ (4 * S) ^ (u + v) :=
            pow_le_pow_left₀ (le_of_lt hRcut) (by linarith [hRcutS, hS]) _
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrate hCcut.le)
            (sq_nonneg (Nat.factorial (u + v) : ℝ))
    have hprod := shellMultiPartial_mul_gevreyTwo_bound hU hcutNegSmooth ht q hmem
      Ccut (Ce * (Cd * Cl)) (4 * S) hCcut.le (by positivity) (by positivity)
      hcutNegJet htjet a b
    have hfactors := adaptedRescaledShellRemainderSymbol_partial_eq_taylor_factors
      D j flavor q hqd hql a b
    have hfun : (fun y => -(adaptedRescaledShellCutoff D j y : ℂ) *
        normalizedRescaledDispersionRemainder D.shell j flavor y *
        (adaptedNormalizedRescaledDispersion D j flavor y)⁻¹ *
        (linearDispersion D.shell flavor y)⁻¹) = fun y => cutNeg y * t y := by
      funext y
      dsimp [cutNeg, t, i, d, l, e]
      ring
    rw [hfactors, hfun]
    convert hprod using 1 <;> ring
  · have hclosed : IsClosed ann := by
      have hc : Continuous (fun x : ℝ × ℝ => momentumNorm (D.A x)) := by
        unfold momentumNorm; fun_prop
      exact (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hzero : adaptedRescaledShellRemainderSymbol D j flavor =ᶠ[𝓝 q]
        (fun _ => (0 : ℂ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hq] with y hy
      have hc : adaptedRescaledShellCutoff D j y = 0 := by
        by_contra hn
        exact hy (adaptedRescaledShellCutoff_window D j y hn)
      rw [adaptedRescaledShellRemainderSymbol,
        adaptedRescaledShellMultiplier_eq_normalized,
        adaptedRescaledLinearShellMultiplier_eq_normalized]
      change (((adaptedRescaledShellCutoff D j y : ℝ) : ℂ) *
          (adaptedNormalizedRescaledDispersion D j flavor y)⁻¹ -
        ((adaptedRescaledShellCutoff D j y : ℝ) : ℂ) *
          (linearDispersion D.shell flavor y)⁻¹) /
          (infraredScale D.shell j : ℂ) = 0
      rw [hc]
      simp
    have hderiv : shellMultiPartial (adaptedRescaledShellRemainderSymbol D j flavor)
        (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hzero)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hderiv, norm_zero]
    positivity

/-- A fixed-radius coordinate jet bound used to transfer every spatial derivative to Fourier
decay. -/
def AdaptedRemainderBallJets (f : ℝ × ℝ → ℂ) (A B R : ℝ) : Prop :=
  ∀ q, ‖q‖ ≤ R → ∀ a b,
    ‖shellMultiPartial f (a, b) q‖ ≤
      A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2

theorem adaptedRemainderBallJets_mul {f g : ℝ × ℝ → ℂ} {A B C R S : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R)
    (hfj : AdaptedRemainderBallJets f A B S)
    (hgj : AdaptedRemainderBallJets g C R S) :
    AdaptedRemainderBallJets (fun q => f q * g q) (A * C) (2 * (B + R)) S := by
  intro q hq a b
  apply shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hf.contDiffOn hg.contDiffOn
    q (Set.mem_univ q) A C (B + R) hA.le hC.le (by positivity)
  · intro u v
    exact (hfj q hq u v).trans (by gcongr; linarith)
  · intro u v
    exact (hgj q hq u v).trans (by gcongr; linarith)

theorem adaptedRemainderLinearCoordinate_ballJets (l : (ℝ × ℝ) →L[ℝ] ℂ)
    {R : ℝ} (hR : 0 ≤ R) :
    AdaptedRemainderBallJets l ((R + 1) * ‖l‖ + 1) 1 R := by
  intro q hq a b
  apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ l.contDiff.contDiffOn
    q (Set.mem_univ q) a b).trans
  generalize h : a + b = n
  cases n with
  | zero =>
      simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one,
        one_pow, mul_one]
      exact (l.le_opNorm q).trans (by
        calc
          ‖l‖ * ‖q‖ ≤ ‖l‖ * R := mul_le_mul_of_nonneg_left hq (norm_nonneg _)
          _ ≤ (R + 1) * ‖l‖ + 1 := by nlinarith [norm_nonneg l, hR])
  | succ n =>
      cases n with
      | zero =>
          rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one, l.fderiv]
          norm_num only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
          nlinarith [norm_nonneg l,
            mul_nonneg (add_nonneg hR (by norm_num : 0 ≤ (1 : ℝ))) (norm_nonneg l)]
      | succ n =>
          have hz : ‖iteratedFDeriv ℝ (n + 1 + 1) l q‖ = 0 := by
            rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
            rw [show fderiv ℝ (⇑l) = (fun _ => l) by funext y; exact l.fderiv]
            simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
          rw [hz]
          positivity

theorem adaptedRemainderLinearPower_ballJets (l : (ℝ × ℝ) →L[ℝ] ℂ) (n : ℕ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      AdaptedRemainderBallJets (fun q => (l q) ^ n) A B R := by
  induction n with
  | zero =>
      refine ⟨1, 1, by positivity, by positivity, ?_⟩
      intro q hq a b
      apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (1 : ℂ))).contDiffOn
        q (Set.mem_univ q) a b).trans
      cases h : a + b with
      | zero => simp [h, norm_iteratedFDeriv_zero]
      | succ k => simp [h, iteratedFDeriv_succ_const]
  | succ n ih =>
      obtain ⟨A, B, hA, hB, hj⟩ := ih
      let C := (R + 1) * ‖l‖ + 1
      have hC : 0 < C := by dsimp [C]; nlinarith [hR, norm_nonneg l]
      refine ⟨A * C, 2 * (B + 1), mul_pos hA hC, by positivity, ?_⟩
      have hl : AdaptedRemainderBallJets l C 1 R := adaptedRemainderLinearCoordinate_ballJets l hR
      simpa only [pow_succ] using adaptedRemainderBallJets_mul (l.contDiff.pow n)
        l.contDiff hA hB hC (by positivity) hj hl

theorem adaptedRemainderMomentumPower_ballJets (a b : ℕ) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      AdaptedRemainderBallJets (infraredMomentumPower a b) A B R := by
  let lx : (ℝ × ℝ) →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let ly : (ℝ × ℝ) →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨A, B, hA, hB, hx⟩ := adaptedRemainderLinearPower_ballJets lx a hR
  obtain ⟨C, S, hC, hS, hy⟩ := adaptedRemainderLinearPower_ballJets ly b hR
  exact ⟨A * C, 2 * (B + S), mul_pos hA hC, by positivity,
    adaptedRemainderBallJets_mul (lx.contDiff.pow a) (ly.contDiff.pow b)
      hA hB hC hS hx hy⟩

/-- The linear comparison symbol has the same elliptic support window. -/
theorem adaptedRescaledLinearShellMultiplier_ne_zero_implies_window
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (h : adaptedRescaledLinearShellMultiplier D j flavor q ≠ 0) :
    1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2 := by
  rw [adaptedRescaledLinearShellMultiplier_eq_normalized] at h
  have hcut : adaptedRescaledShellCutoff D j q ≠ 0 := by
    intro hz
    apply h
    simp [hz]
  exact adaptedRescaledShellCutoff_window D j q hcut

theorem adaptedRescaledShellRemainderSymbol_contDiff (D : AdaptedInfraredCutoffData)
    (j : ℕ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (adaptedRescaledShellRemainderSymbol D j flavor) := by
  have h := (adaptedRescaledShellMultiplier_contDiff D j flavor).sub
    (adaptedRescaledLinearShellMultiplier_contDiff D j flavor)
  have h' := h.div_const (infraredScale D.shell j : ℂ)
  change ContDiff ℝ ∞ (fun x =>
    (adaptedRescaledShellMultiplier D j flavor x -
      adaptedRescaledLinearShellMultiplier D j flavor x) /
        (infraredScale D.shell j : ℂ))
  exact h'

/-- The normalized adapted nonlinear-minus-linear symbol is supported in its closed elliptic
annulus, hence in a ball controlled by `‖A⁻¹‖`. -/
theorem adaptedRescaledShellRemainderSymbol_support_ball (D : AdaptedInfraredCutoffData) :
    ∀ j flavor, Function.support (adaptedRescaledShellRemainderSymbol D j flavor) ⊆
      Metric.closedBall (0 : ℝ × ℝ) (2 * max ‖D.A.symm.toContinuousLinearMap‖ 1) := by
  intro j flavor q hq
  have hne : adaptedRescaledShellRemainderSymbol D j flavor q ≠ 0 :=
    Function.mem_support.mp hq
  have hdiff : adaptedRescaledShellMultiplier D j flavor q -
      adaptedRescaledLinearShellMultiplier D j flavor q ≠ 0 := by
    intro hz
    apply hne
    simp [adaptedRescaledShellRemainderSymbol, hz]
  have hwindow : 1 / 2 ≤ momentumNorm (D.A q) ∧ momentumNorm (D.A q) ≤ 2 :=
    if hactual : adaptedRescaledShellMultiplier D j flavor q ≠ 0 then
      adaptedRescaledShellMultiplier_ne_zero_implies_window D j flavor q hactual
    else
      have hlinear : adaptedRescaledLinearShellMultiplier D j flavor q ≠ 0 := by
        intro hzero
        have hactualZero : adaptedRescaledShellMultiplier D j flavor q = 0 := by
          by_contra hn
          exact hactual hn
        apply hdiff
        simp [hactualZero, hzero]
      adaptedRescaledLinearShellMultiplier_ne_zero_implies_window D j flavor q hlinear
  have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr; exact momentumProductNorm_le _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 := by gcongr; exact hwindow.2
  have hbound : ‖q‖ ≤ 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
    calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * 2 := hqnorm
      _ ≤ 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
        nlinarith [le_max_left ‖D.A.symm.toContinuousLinearMap‖ 1]
  simpa [Metric.mem_closedBall, dist_zero_right] using hbound

/-- Uniform stretched-exponential Fourier bounds for the adapted covariance remainder after
every fixed momentum monomial. -/
theorem adaptedRescaledShellRemainderSymbol_momentumPower_uniform_fourier_decay
    (D : AdaptedInfraredCutoffData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (fun q => infraredMomentumPower a b q *
          adaptedRescaledShellRemainderSymbol D j flavor q) w‖ ≤
        C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hj⟩ :=
    adaptedRescaledShellRemainderSymbol_uniform_coordinate_jets D
  let R := 2 * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨P, S, hP, hS, hp⟩ := adaptedRemainderMomentumPower_ballJets a b (le_of_lt hR)
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) R) (isCompact_closedBall _ _)
    (P * A) (2 * (S + B)) (by positivity) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro j flavor w
  let f := adaptedRescaledShellRemainderSymbol D j flavor
  have hf : ContDiff ℝ ∞ f := adaptedRescaledShellRemainderSymbol_contDiff D j flavor
  have hfj : AdaptedRemainderBallJets f A B R := by
    intro q _ u v
    exact hj j flavor q u v
  have hprod := adaptedRemainderBallJets_mul (infraredMomentumPower_contDiff a b) hf
    hP hS hA hB hp hfj
  have hsprod : Function.support (fun q => infraredMomentumPower a b q * f q) ⊆
      Metric.closedBall (0 : ℝ × ℝ) R :=
    (Function.support_mul_subset_right _ _).trans
      (adaptedRescaledShellRemainderSymbol_support_ball D j flavor)
  have hjprod (u v : ℕ) (q : ℝ × ℝ) :
      ‖shellMultiPartial (fun q => infraredMomentumPower a b q * f q) (u, v) q‖ ≤
        (P * A) * (2 * (S + B)) ^ (u + v) *
          (Nat.factorial (u + v) : ℝ) ^ 2 := by
    by_cases hq : ‖q‖ ≤ R
    · exact hprod q hq u v
    · have hq' : q ∉ Metric.closedBall (0 : ℝ × ℝ) R := by simpa using hq
      have hz : (fun q => infraredMomentumPower a b q * f q) =ᶠ[𝓝 q]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [(Metric.isClosed_closedBall :
          IsClosed (Metric.closedBall (0 : ℝ × ℝ) R)).isOpen_compl.mem_nhds hq'] with y hy
        exact Function.notMem_support.mp (fun h => hy (hsprod h))
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) u
        (infraredDirectionalJet_congr (0, 1) v hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
      positivity
  apply hdec _ ((infraredMomentumPower_contDiff a b).mul hf) hsprod
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjprod n 0 q
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjprod 0 n q

/-- The physical linear multiplier is the dilation of its normalized adapted multiplier. -/
theorem adaptedLinearInfraredShellMultiplier_eq_rescaled
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    adaptedLinearInfraredShellMultiplier D j flavor = fun q =>
      (infraredScale D.shell j : ℂ)⁻¹ *
        adaptedRescaledLinearShellMultiplier D j flavor
          ((infraredScale D.shell j)⁻¹ • q) := by
  funext q
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hcancel : s • (s⁻¹ • q) = q := by
    ext <;> simp [smul_smul, ne_of_gt hs]
  have hscale : adaptedRescaledLinearShellMultiplier D j flavor (s⁻¹ • q) =
      (s : ℂ) * adaptedLinearInfraredShellMultiplier D j flavor q := by
    change (s : ℂ) * adaptedLinearInfraredShellMultiplier D j flavor
      (s • (s⁻¹ • q)) = _
    rw [hcancel]
  change adaptedLinearInfraredShellMultiplier D j flavor q =
    (s : ℂ)⁻¹ * adaptedRescaledLinearShellMultiplier D j flavor (s⁻¹ • q)
  rw [hscale]
  field_simp [hsC]

/-- The physical linear multiplier is smooth and compactly supported. -/
theorem adaptedLinearInfraredShellMultiplier_contDiff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    ContDiff ℝ ∞ (adaptedLinearInfraredShellMultiplier D j flavor) := by
  rw [adaptedLinearInfraredShellMultiplier_eq_rescaled]
  let s := infraredScale D.shell j
  have hmap : ContDiff ℝ ∞ (fun q : ℝ × ℝ => s⁻¹ • q) :=
    contDiff_id.const_smul _
  have hG := adaptedRescaledLinearShellMultiplier_contDiff D j flavor
  exact (hG.comp hmap).const_smul ((s : ℂ)⁻¹)

/-- A nonzero physical linear multiplier lies in the dilated adapted annulus. -/
theorem adaptedLinearInfraredShellMultiplier_ne_zero_implies_window
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (q : ℝ × ℝ)
    (h : adaptedLinearInfraredShellMultiplier D j flavor q ≠ 0) :
    infraredScale D.shell j / 2 ≤ momentumNorm (D.A q) ∧
      momentumNorm (D.A q) ≤ 2 * infraredScale D.shell j := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hy : adaptedRescaledLinearShellMultiplier D j flavor (s⁻¹ • q) ≠ 0 := by
    rw [adaptedRescaledLinearShellMultiplier]
    change (s : ℂ) * adaptedLinearInfraredShellMultiplier D j flavor
      (s • (s⁻¹ • q)) ≠ 0
    have hcancel : s • (s⁻¹ • q) = q := by
      ext <;> simp [smul_smul, ne_of_gt hs]
    rw [hcancel]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') h
  have hwindow := adaptedRescaledLinearShellMultiplier_ne_zero_implies_window
    D j flavor (s⁻¹ • q) hy
  have hAmap : D.A (s⁻¹ • q) = s⁻¹ • D.A q := D.A.map_smul _ _
  have hscale : momentumNorm (s⁻¹ • D.A q) = s⁻¹ * momentumNorm (D.A q) :=
    momentumNorm_scale (D.A q) s⁻¹ (by positivity)
  rw [hAmap, hscale] at hwindow
  constructor
  · have h := mul_le_mul_of_nonneg_left hwindow.1 hs.le
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      s / 2 = s * (1 / 2) := by ring
      _ ≤ s * (s⁻¹ * momentumNorm (D.A q)) := h
      _ = momentumNorm (D.A q) := by rw [← mul_assoc, hinv, one_mul]
  · have h := mul_le_mul_of_nonneg_left hwindow.2 hs.le
    have hinv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
    calc
      momentumNorm (D.A q) = s * (s⁻¹ * momentumNorm (D.A q)) := by
        rw [← mul_assoc, hinv, one_mul]
      _ ≤ s * 2 := h
      _ = 2 * s := by ring

/-- Compact support of the physical linear multiplier inside the dilated elliptic shell. -/
theorem adaptedLinearInfraredShellMultiplier_hasCompactSupport
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    HasCompactSupport (adaptedLinearInfraredShellMultiplier D j flavor) := by
  let s := infraredScale D.shell j
  let R := 2 * s * max ‖D.A.symm.toContinuousLinearMap‖ 1
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hR : 0 < R := by dsimp [R]; positivity
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) R)
  intro q hq
  have hw := adaptedLinearInfraredShellMultiplier_ne_zero_implies_window D j flavor q
    (Function.mem_support.mp hq)
  have hqnorm : ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ *
      (2 * infraredScale D.shell j) := by
    calc
      ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
        D.A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * momentumNorm (D.A q) := by
        gcongr; exact momentumProductNorm_le _
      _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * (2 * s) := by
        gcongr
        exact hw.2
  have hbound : ‖q‖ ≤ R := by
    dsimp [R]
    calc
      ‖q‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * (2 * s) := by simpa [s] using hqnorm
      _ ≤ 2 * s * max ‖D.A.symm.toContinuousLinearMap‖ 1 := by
        nlinarith [le_max_left ‖D.A.symm.toContinuousLinearMap‖ 1,
          mul_nonneg (le_of_lt hs) (norm_nonneg D.A.symm.toContinuousLinearMap)]
  simpa [Metric.mem_closedBall, dist_zero_right] using hbound

theorem adaptedLinearInfraredShellMultiplier_integrable
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    Integrable (adaptedLinearInfraredShellMultiplier D j flavor) := by
  exact (adaptedLinearInfraredShellMultiplier_contDiff D j flavor).continuous
    |>.integrable_of_hasCompactSupport (adaptedLinearInfraredShellMultiplier_hasCompactSupport D j flavor)

/-- Inverse Fourier interpolation is linear on integrable symbols. -/
theorem shellInverseFourierInterpolation_sub {m n : ℝ × ℝ → ℂ}
    (hm : Integrable m) (hn : Integrable n) :
    shellInverseFourierInterpolation (fun q => m q - n q) =
      fun x => shellInverseFourierInterpolation m x - shellInverseFourierInterpolation n x := by
  funext x
  have hint (f : ℝ × ℝ → ℂ) (hf : Integrable f) :
      Integrable (fun q => f q * Complex.exp
        (Complex.I * (momentumPairing q x : ℂ))) := by
    apply hf.mul_bdd
    · unfold momentumPairing; fun_prop
    · filter_upwards with q
      exact (Complex.norm_exp_I_mul_ofReal _).le
  simp only [shellInverseFourierInterpolation, sub_mul, ← Measure.volume_eq_prod]
  rw [integral_sub (hint m hm) (hint n hn), smul_sub]

/-- The rescaled difference symbol is the physical actual-minus-linear multiplier at momentum
`s_j q`. -/
theorem adaptedRescaledShellRemainderSymbol_eq_physicalDifference
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) :
    adaptedRescaledShellRemainderSymbol D j flavor = fun q =>
      adaptedInfraredShellMultiplier D j flavor (infraredScale D.shell j • q) -
        adaptedLinearInfraredShellMultiplier D j flavor (infraredScale D.shell j • q) := by
  funext q
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [adaptedRescaledShellRemainderSymbol,
    adaptedRescaledShellMultiplier, adaptedRescaledLinearShellMultiplier]
  change ((s : ℂ) * adaptedInfraredShellMultiplier D j flavor (s • q) -
    (s : ℂ) * adaptedLinearInfraredShellMultiplier D j flavor (s • q)) /
      (s : ℂ) = _
  field_simp [hsC]
  simp [s]

/-- The continuous remainder interpolation is the inverse transform of the actual multiplier
difference. -/
theorem adaptedInfraredShellRemainderInterpolation_eq_inverseFourier
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2) (x : ℝ × ℝ) :
    adaptedInfraredShellRemainderInterpolation D j flavor x =
      shellInverseFourierInterpolation
        (fun q => adaptedInfraredShellMultiplier D j flavor q -
          adaptedLinearInfraredShellMultiplier D j flavor q) x := by
  change shellInverseFourierInterpolation (adaptedInfraredShellMultiplier D j flavor) x -
      shellInverseFourierInterpolation (adaptedLinearInfraredShellMultiplier D j flavor) x =
    shellInverseFourierInterpolation
      (fun q => adaptedInfraredShellMultiplier D j flavor q -
        adaptedLinearInfraredShellMultiplier D j flavor q) x
  exact (congrFun (shellInverseFourierInterpolation_sub
      ((adaptedInfraredShellMultiplier_contDiff D j flavor).continuous.integrable_of_hasCompactSupport
        (adaptedInfraredShellMultiplier_hasCompactSupport D j flavor))
      (adaptedLinearInfraredShellMultiplier_integrable D j flavor)) x).symm

/-- Every derivative of the adapted continuous covariance remainder has its exact scale factor
`s_j^(2+m)`. -/
theorem adaptedInfraredShellRemainderInterpolation_multiPartial_rescale
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2)
    (a b : ℕ) (x : ℝ × ℝ) :
    shellMultiPartial (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) x =
      (infraredScale D.shell j : ℂ) ^ (2 + (a + b)) *
        shellInverseFourierInterpolation
          (fun q => infraredMomentumPower a b q *
            adaptedRescaledShellRemainderSymbol D j flavor q)
          (infraredScale D.shell j • x) := by
  let s := infraredScale D.shell j
  have hs : 0 < s := by simp [s, infraredScale, D.shell.dStar.property]
  have hmult : ContDiff ℝ ∞ (fun q =>
      adaptedInfraredShellMultiplier D j flavor q -
        adaptedLinearInfraredShellMultiplier D j flavor q) :=
    (adaptedInfraredShellMultiplier_contDiff D j flavor).sub
      (adaptedLinearInfraredShellMultiplier_contDiff D j flavor)
  have hcompact : HasCompactSupport (fun q =>
      adaptedInfraredShellMultiplier D j flavor q -
        adaptedLinearInfraredShellMultiplier D j flavor q) := by
    exact (adaptedInfraredShellMultiplier_hasCompactSupport D j flavor).sub
      (adaptedLinearInfraredShellMultiplier_hasCompactSupport D j flavor)
  rw [show adaptedInfraredShellRemainderInterpolation D j flavor =
      shellInverseFourierInterpolation
        (fun q => adaptedInfraredShellMultiplier D j flavor q -
          adaptedLinearInfraredShellMultiplier D j flavor q) by
        funext y; exact adaptedInfraredShellRemainderInterpolation_eq_inverseFourier D j flavor y,
    shellInverseFourierInterpolation_multiPartial hmult hcompact,
    shellInverseFourierInterpolation_momentum_rescale _ _ hs]
  have heq : (fun q => infraredMomentumPower a b q *
      adaptedRescaledShellRemainderSymbol D j flavor q) =
      fun q => infraredMomentumPower a b q *
        (adaptedInfraredShellMultiplier D j flavor (s • q) -
          adaptedLinearInfraredShellMultiplier D j flavor (s • q)) := by
    funext q
    rw [adaptedRescaledShellRemainderSymbol_eq_physicalDifference]
  rw [heq]

/-- Uniform stretched-exponential pointwise bounds for every fixed spatial derivative of the
adapted covariance remainder. -/
theorem adaptedInfraredShellRemainder_uniform_bound_multiPartial
    (D : AdaptedInfraredCutoffData) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor x,
      ‖shellMultiPartial (adaptedInfraredShellRemainderInterpolation D j flavor) (a, b) x‖ ≤
        C * infraredScale D.shell j ^ (2 + (a + b)) *
          Real.exp (-c * Real.sqrt (infraredScale D.shell j * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hb⟩ :=
    adaptedRescaledShellRemainderSymbol_momentumPower_uniform_fourier_decay D a b
  let N : ℝ := ((2 * Real.pi) ^ 2)⁻¹
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨N * C, c / Real.sqrt B, mul_pos hN hC,
    div_pos hc (Real.sqrt_pos.mpr hB), ?_⟩
  intro j flavor x
  let s := infraredScale D.shell j
  have hs : 0 < s := by dsimp [s, infraredScale]; exact div_pos D.shell.dStar.property (by positivity)
  let w : ℝ × ℝ := (-(s • x).1 / (2 * Real.pi), -(s • x).2 / (2 * Real.pi))
  have hw : ‖w‖ = s / (2 * Real.pi) * ‖x‖ := by
    have heq : w = (-s / (2 * Real.pi)) • x := by
      ext <;> simp [w, div_mul_eq_mul_div]
    rw [heq, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hs,
      abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have harg : (s * momentumNorm x) / B ≤ ‖w‖ := by
    rw [hw, div_le_iff₀ hB]
    have h := mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm x) hs.le
    dsimp [B]
    calc
      s * momentumNorm x ≤ s * (Real.sqrt 2 * ‖x‖) := h
      _ = (s / (2 * Real.pi) * ‖x‖) * (2 * Real.pi * Real.sqrt 2) := by field_simp
  have hexp : Real.exp (-c * Real.sqrt ‖w‖) ≤
      Real.exp (-(c / Real.sqrt B) * Real.sqrt (s * momentumNorm x)) := by
    apply Real.exp_le_exp.mpr
    have hroot := Real.sqrt_le_sqrt harg
    rw [Real.sqrt_div (mul_nonneg hs.le (momentumNorm_nonneg x))] at hroot
    have h := mul_le_mul_of_nonneg_left hroot hc.le
    calc
      -c * Real.sqrt ‖w‖ ≤ -(c * (Real.sqrt (s * momentumNorm x) / Real.sqrt B)) := by
        nlinarith only [h]
      _ = _ := by ring
  rw [adaptedInfraredShellRemainderInterpolation_multiPartial_rescale,
    shellInverseFourierInterpolation_eq_scaledFourierIntegral,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
    norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  change s ^ (2 + (a + b)) * (N *
    ‖VectorFourier.fourierIntegral 𝐞 (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ))
      momentumPairingCLM.toLinearMap₁₂
      (fun q => infraredMomentumPower a b q *
        adaptedRescaledShellRemainderSymbol D j flavor q) w‖) ≤ _
  calc
    _ ≤ s ^ (2 + (a + b)) * (N * (C * Real.exp (-c * Real.sqrt ‖w‖))) := by
      gcongr
      exact hb j flavor w
    _ ≤ s ^ (2 + (a + b)) * (N *
        (C * Real.exp (-(c / Real.sqrt B) * Real.sqrt (s * momentumNorm x)))) := by
      gcongr
    _ = _ := by ring


end TiltedIsing.Impl.RG

end
