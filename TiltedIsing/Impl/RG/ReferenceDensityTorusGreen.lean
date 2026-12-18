-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityShells
public import TiltedIsing.Impl.RG.ReferenceDensityShellBubble
public import TiltedIsing.Impl.RG.ReferenceDensityBubble
public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolDecay
import TiltedIsing.Impl.RG.InfraredShellInstanceNonvacuity
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialScaling
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Finite torus Green kernel and cycle-integral framework

The finite Fourier kernel below is the cutoff object for the proof of Lemma 5.55 [`lem:reference-density-gaussian`]. The cutoff collision value is proved.
The pointwise limit, cycle integrability, and variable-source cancellation are not proved in this
module. In particular, no structure packages pointwise convergence as an assumed field.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open Filter
open scoped BigOperators
open scoped Topology
open scoped ContDiff
open scoped FourierTransform

/-- The forward finite difference of a function on the integer momentum lattice. -/
def referenceDensityForwardDifference (step : ℤ × ℤ) (f : ℤ × ℤ → ℂ) :
    ℤ × ℤ → ℂ := fun k => f (k + step) - f k

/-- The `m`-fold forward finite difference on the integer momentum lattice. -/
def referenceDensityIteratedForwardDifference (step : ℤ × ℤ) :
    ℕ → (ℤ × ℤ → ℂ) → (ℤ × ℤ → ℂ)
  | 0, f => f
  | m + 1, f => referenceDensityForwardDifference step
      (referenceDensityIteratedForwardDifference step m f)

/-- Shifting a summable lattice sum against a multiplicative character contributes the inverse
character factor. This is the reindexing step in discrete summation by parts. -/
theorem referenceDensityTsum_shift_character (step : ℤ × ℤ)
    (f χ : ℤ × ℤ → ℂ) (q : ℂ)
    (hshift : Summable (fun k => f (k + step) * χ k))
    (hbase : Summable (fun k => f k * χ k))
    (hcharacter : ∀ k, χ (k - step) = q⁻¹ * χ k) :
    (∑' k, f (k + step) * χ k) = q⁻¹ * ∑' k, f k * χ k := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.addRight step
  have hreindex : (∑' k, f (k + step) * χ k) =
      ∑' k, f k * χ (k - step) := by
    have he := e.tsum_eq (fun k => f k * χ (k - step))
    convert he using 1 <;> simp [e, sub_eq_add_neg, add_assoc]
  rw [hreindex]
  calc
    (∑' k, f k * χ (k - step)) =
        ∑' k, f k * (q⁻¹ * χ k) := by
          congr 1
          funext k
          rw [hcharacter]
    _ = q⁻¹ * ∑' k, f k * χ k := by
          calc
            (∑' k, f k * (q⁻¹ * χ k)) =
                ∑' k, q⁻¹ * (f k * χ k) := by
                  congr 1
                  funext k
                  ring
            _ = q⁻¹ * ∑' k, f k * χ k := by rw [tsum_mul_left]

/-- The `m`-fold difference identity for a lattice sum against a character. Each difference
multiplies the Fourier sum by `q⁻¹ - 1`; this is the finite-sum integration-by-parts identity
used for the antiperiodic torus shell. -/
theorem referenceDensityTsum_iteratedForwardDifference_character
    (step : ℤ × ℤ) (f χ : ℤ × ℤ → ℂ) (q : ℂ)
    (hcurrent : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f k * χ k))
    (hshift : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f (k + step) * χ k))
    (hcharacter : ∀ k, χ (k - step) = q⁻¹ * χ k) (m : ℕ) :
    (∑' k, referenceDensityIteratedForwardDifference step m f k * χ k) =
      (q⁻¹ - 1) ^ m * ∑' k, f k * χ k := by
  induction m with
  | zero => simp [referenceDensityIteratedForwardDifference]
  | succ m ih =>
      change (∑' k, (referenceDensityIteratedForwardDifference step m f (k + step) -
        referenceDensityIteratedForwardDifference step m f k) * χ k) = _
      have hdiff := referenceDensityTsum_shift_character step
        (referenceDensityIteratedForwardDifference step m f) χ q
        (hshift m) (hcurrent m) hcharacter
      have hsumdiff :
          (∑' k, (referenceDensityIteratedForwardDifference step m f (k + step) -
            referenceDensityIteratedForwardDifference step m f k) * χ k) =
          (∑' k, referenceDensityIteratedForwardDifference step m f (k + step) * χ k) -
            ∑' k, referenceDensityIteratedForwardDifference step m f k * χ k := by
        rw [show (fun k =>
          (referenceDensityIteratedForwardDifference step m f (k + step) -
            referenceDensityIteratedForwardDifference step m f k) * χ k) =
          fun k => referenceDensityIteratedForwardDifference step m f (k + step) * χ k -
            referenceDensityIteratedForwardDifference step m f k * χ k by
              funext k; ring]
        exact (hshift m).tsum_sub (hcurrent m)
      rw [hsumdiff, hdiff, ih]
      rw [pow_succ]
      ring

/-- A lower bound on the character increment converts the discrete summation-by-parts identity
into spatial moments of the original Fourier sum. The scale `s` is where the mesh-size factor
from the finite difference is canceled by the phase denominator. -/
theorem referenceDensityTsum_iteratedForwardDifference_norm_moment
    (step : ℤ × ℤ) (f χ : ℤ × ℤ → ℂ) (q : ℂ) (r s A B : ℝ)
    (hcurrent : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f k * χ k))
    (hshift : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f (k + step) * χ k))
    (hcharacter : ∀ k, χ (k - step) = q⁻¹ * χ k)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hphase : r ≤ s * ‖q⁻¹ - 1‖)
    (hA : 0 ≤ A) (hbound : ∀ m, ‖∑' k,
      referenceDensityIteratedForwardDifference step m f k * χ k‖ ≤
        A * B ^ m * (Nat.factorial m : ℝ) ^ 2) (m : ℕ) :
    r ^ m * ‖∑' k, f k * χ k‖ ≤
      s ^ m * (A * B ^ m * (Nat.factorial m : ℝ) ^ 2) := by
  have hsum := referenceDensityTsum_iteratedForwardDifference_character
    step f χ q hcurrent hshift hcharacter m
  have hnorm : ‖∑' k,
      referenceDensityIteratedForwardDifference step m f k * χ k‖ =
      ‖q⁻¹ - 1‖ ^ m * ‖∑' k, f k * χ k‖ := by
    rw [hsum, norm_mul, norm_pow]
  have hphasePow : r ^ m ≤ (s * ‖q⁻¹ - 1‖) ^ m :=
    pow_le_pow_left₀ (by positivity) hphase m
  calc
    r ^ m * ‖∑' k, f k * χ k‖ ≤
        (s * ‖q⁻¹ - 1‖) ^ m * ‖∑' k, f k * χ k‖ :=
          mul_le_mul_of_nonneg_right hphasePow (norm_nonneg _)
    _ = s ^ m * ‖∑' k,
        referenceDensityIteratedForwardDifference step m f k * χ k‖ := by
          rw [mul_pow, hnorm]
          ring
    _ ≤ s ^ m * (A * B ^ m * (Nat.factorial m : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (hbound m) (pow_nonneg hs m)

/-- Factorial-square bounds on the iterated finite differences give stretched-exponential decay
of the lattice Fourier sum. This applies the scalar Gevrey-two optimizer after
discrete summation by parts. -/
theorem referenceDensityTsum_iteratedForwardDifference_stretchedDecay
    (step : ℤ × ℤ) (f χ : ℤ × ℤ → ℂ) (q : ℂ) (r s A B : ℝ)
    (hcurrent : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f k * χ k))
    (hshift : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f (k + step) * χ k))
    (hcharacter : ∀ k, χ (k - step) = q⁻¹ * χ k)
    (hr : 0 ≤ r) (hs : 0 < s) (hphase : r ≤ s * ‖q⁻¹ - 1‖)
    (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ m, ‖∑' k,
      referenceDensityIteratedForwardDifference step m f k * χ k‖ ≤
        A * B ^ m * (Nat.factorial m : ℝ) ^ 2) :
    ‖∑' k, f k * χ k‖ ≤
      4 * A * Real.exp (-(Real.log 4 / 4) * Real.sqrt (r / (s * B))) := by
  have hmoment (m : ℕ) : r ^ m * ‖∑' k, f k * χ k‖ ≤
      A * (s * B) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    have h := referenceDensityTsum_iteratedForwardDifference_norm_moment
      step f χ q r s A B hcurrent hshift hcharacter hr hs.le hphase hA.le hbound m
    calc
      _ ≤ s ^ m * (A * B ^ m * (Nat.factorial m : ℝ) ^ 2) := h
      _ = A * (s * B) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
        rw [mul_pow]
        ring
  let scalar : ℝ → ℂ := fun t => if t = r then (∑' k, f k * χ k) else 0
  have hscalar : ∀ t m, |t| ^ m * ‖scalar t‖ ≤
      A * (s * B) ^ m * (Nat.factorial m : ℝ) ^ 2 := by
    intro t m
    by_cases ht : t = r
    · subst t
      simpa [scalar, abs_of_nonneg hr] using hmoment m
    · simp [scalar, ht]
      positivity
  have hdecay := gevreyTwo_moment_bound_decay scalar A (s * B) hA
    (mul_pos hs hB) hscalar r
  simpa [scalar, abs_of_nonneg hr] using hdecay

/-! ### Supporting statement — discrete summation by parts

```lean
theorem referenceDensityTsum_iteratedForwardDifference_character
    (step : ℤ × ℤ) (f χ : ℤ × ℤ → ℂ) (q : ℂ)
    (hcurrent : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f k * χ k))
    (hshift : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f (k + step) * χ k))
    (hcharacter : ∀ k, χ (k - step) = q⁻¹ * χ k) (m : ℕ) :
    (∑' k, referenceDensityIteratedForwardDifference step m f k * χ k) =
      (q⁻¹ - 1) ^ m * ∑' k, f k * χ k
```

- Lattice shift: `step` is one momentum-grid step in a coordinate direction.
- Coefficient and character: `f` is the compactly supported shell coefficient and `χ` is its
  Fourier character; the two summability fields express the finite support of each difference.
- Character law: `hcharacter` records the phase change under the opposite lattice shift.
- Difference order: `m` is the number of discrete integrations by parts.
- Conclusion: each difference multiplies the Fourier sum by the character factor `q⁻¹ - 1`.
  The lemma is a reindexing identity and uses no Poisson summation.
 -/

/-! ### Supporting statement — discrete Fourier moment bound

```lean
theorem referenceDensityTsum_iteratedForwardDifference_norm_moment
    (step : ℤ × ℤ) (f χ : ℤ × ℤ → ℂ) (q : ℂ) (r s A B : ℝ)
    (hcurrent : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f k * χ k))
    (hshift : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f (k + step) * χ k))
    (hcharacter : ∀ k, χ (k - step) = q⁻¹ * χ k)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hphase : r ≤ s * ‖q⁻¹ - 1‖)
    (hA : 0 ≤ A) (hbound : ∀ m, ‖∑' k,
      referenceDensityIteratedForwardDifference step m f k * χ k‖ ≤
        A * B ^ m * (Nat.factorial m : ℝ) ^ 2) (m : ℕ) :
    r ^ m * ‖∑' k, f k * χ k‖ ≤
      s ^ m * (A * B ^ m * (Nat.factorial m : ℝ) ^ 2)
```

- Inputs: the character relation supplies the phase increment; `hphase` bounds it below, while
  `hbound` bounds every differenced Fourier sum by a factorial-square moment.
- Conclusion: the undifferenced Fourier sum inherits the corresponding spatial moment, with the
  mesh compensation represented by `s`.
- This is the algebraic interface to `gevreyTwo_moment_bound_decay`; derivative estimates for the
  shell multiplier supply `hbound` in the torus application.
 -/

/-! ### Supporting statement — Gevrey decay from discrete moments

```lean
theorem referenceDensityTsum_iteratedForwardDifference_stretchedDecay
    (step : ℤ × ℤ) (f χ : ℤ × ℤ → ℂ) (q : ℂ) (r s A B : ℝ)
    (hcurrent : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f k * χ k))
    (hshift : ∀ m, Summable (fun k =>
      referenceDensityIteratedForwardDifference step m f (k + step) * χ k))
    (hcharacter : ∀ k, χ (k - step) = q⁻¹ * χ k)
    (hr : 0 ≤ r) (hs : 0 < s) (hphase : r ≤ s * ‖q⁻¹ - 1‖)
    (hA : 0 < A) (hB : 0 < B)
    (hbound : ∀ m, ‖∑' k,
      referenceDensityIteratedForwardDifference step m f k * χ k‖ ≤
        A * B ^ m * (Nat.factorial m : ℝ) ^ 2) :
    ‖∑' k, f k * χ k‖ ≤
      4 * A * Real.exp (-(Real.log 4 / 4) * Real.sqrt (r / (s * B)))
```

- Inputs: `hcharacter` and `hphase` express the phase gain under a lattice shift; `hbound` is
  the factorial-square estimate on the shifted finite differences.
- Conclusion: the undifferenced lattice Fourier sum has Gevrey-two stretched-exponential decay.
- The proof calls the existing `gevreyTwo_moment_bound_decay` optimizer.
 -/

/-- The continuum shell profile cutoff at unit scale is the difference of the cutoff at `q`
and at `2q`. -/
theorem referenceDensityShellProfileCutoff_zeroScale (q : ℝ × ℝ) :
    referenceDensityShellProfileCutoff 0 q =
      honeycombShellCutoff q - honeycombShellCutoff ((2 : ℝ) • q) := by
  simp [referenceDensityShellProfileCutoff, referenceDensityScaleCutoff]

/-- The unit shell cutoff vanishes below its inner annulus. -/
theorem referenceDensityShellProfileCutoff_zero_below (q : ℝ × ℝ)
    (hq : momentumNorm q ≤ 1 / 2) :
    referenceDensityShellProfileCutoff 0 q = 0 := by
  rw [referenceDensityShellProfileCutoff_zeroScale]
  have hq1 : momentumNorm q ≤ 1 := by linarith
  have h2q : momentumNorm ((2 : ℝ) • q) ≤ 1 := by
    change momentumNorm (2 * q.1, 2 * q.2) ≤ 1
    rw [momentumNorm_scale q 2 (by norm_num)]
    nlinarith [momentumNorm_nonneg q]
  rw [honeycombShellCutoff_one q hq1,
    honeycombShellCutoff_one ((2 : ℝ) • q) h2q]
  ring

/-- The unit shell cutoff vanishes beyond its outer annulus. -/
theorem referenceDensityShellProfileCutoff_zero_above (q : ℝ × ℝ)
    (hq : 2 ≤ momentumNorm q) :
    referenceDensityShellProfileCutoff 0 q = 0 := by
  rw [referenceDensityShellProfileCutoff_zeroScale]
  have h2q : 2 ≤ momentumNorm ((2 : ℝ) • q) := by
    change 2 ≤ momentumNorm (2 * q.1, 2 * q.2)
    rw [momentumNorm_scale q 2 (by norm_num)]
    nlinarith [momentumNorm_nonneg q]
  rw [honeycombShellCutoff_zero q hq,
    honeycombShellCutoff_zero ((2 : ℝ) • q) h2q]
  ring

/-- The unit shell cutoff has global Gevrey-two bounds. -/
theorem referenceDensityShellProfileCutoff_zero_gevreyTwo :
    IsGevreyTwo (referenceDensityShellProfileCutoff 0) := by
  have hχ₁ := isGevreyTwo_translate_scale honeycombShellCutoff
    honeycombShellCutoff_gevreyTwo (0, 0) 1 (by norm_num)
  have hχ₂ := isGevreyTwo_translate_scale honeycombShellCutoff
    honeycombShellCutoff_gevreyTwo (0, 0) 2 (by norm_num)
  have hsub := isGevreyTwo_sub hχ₁ hχ₂
  have hEq : (fun q => honeycombShellCutoff ((0, 0) + (1 : ℝ) • q) -
      honeycombShellCutoff ((0, 0) + (2 : ℝ) • q)) =
      referenceDensityShellProfileCutoff 0 := by
    funext q
    rw [referenceDensityShellProfileCutoff_zeroScale]
    have h₁ : ((0, 0) : ℝ × ℝ) + (1 : ℝ) • q = q := by ext <;> simp
    have h₂ : ((0, 0) : ℝ × ℝ) + (2 : ℝ) • q = (2 : ℝ) • q := by
      ext <;> simp
    rw [h₁, h₂]
  rw [← hEq]
  exact hsub

/-- The real-linear map underlying the adapted chiral shell dispersion. -/
noncomputable def referenceDensityShellDispersionLinearMap (chirality : Bool) :
    (ℝ × ℝ) →L[ℝ] ℂ :=
  ((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)).smulRight (-Complex.I)) +
    ((Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight
      (if chirality then (1 : ℂ) else -1))

/-- The chiral dispersion is exactly its defining real-linear map. -/
theorem referenceDensityShellDispersion_eq_linearMap (chirality : Bool) :
    referenceDensityShellDispersion chirality =
      referenceDensityShellDispersionLinearMap chirality := by
  funext q
  cases chirality <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
      referenceDensityShellDispersionLinearMap, Complex.ofRealCLM_apply] <;> ring

/-- The unit shell propagator is smooth through the origin and outside the cutoff annulus. -/
theorem referenceDensityShellProfilePropagator_zero_contDiff (chirality : Bool) :
    ContDiff ℝ ∞ (referenceDensityShellProfilePropagator 0 chirality) := by
  let D := referenceDensityShellDispersionLinearMap chirality
  let U : Set (ℝ × ℝ) := {q | 0 < momentumNorm q}
  let V : Set (ℝ × ℝ) := {q | momentumNorm q < 1 / 2} ∪
    {q | 2 < momentumNorm q}
  have hnorm : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hUopen : IsOpen U := by
    dsimp [U]
    exact isOpen_Ioi.preimage hnorm
  have hVopen : IsOpen V := by
    dsimp [V]
    exact (isOpen_Iio.preimage hnorm).union (isOpen_Ioi.preimage hnorm)
  have hcover : U ∪ V = Set.univ := by
    ext q
    constructor
    · intro _
      simp
    · intro _
      by_cases hq : 0 < momentumNorm q
      · exact Or.inl hq
      · right
        left
        have hz : momentumNorm q = 0 := by
          exact le_antisymm (le_of_not_gt hq) (momentumNorm_nonneg q)
        change momentumNorm q < 1 / 2
        rw [hz]
        norm_num
  have hDne : ∀ q ∈ U, D q ≠ 0 := by
    intro q hq
    change D q ≠ 0
    have hDnorm : ‖D q‖ = momentumNorm q := by
      change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
      rw [← referenceDensityShellDispersion_eq_linearMap chirality]
      exact referenceDensityShellDispersion_norm chirality q
    apply norm_ne_zero_iff.mp
    rw [hDnorm]
    exact ne_of_gt hq
  have hcutR : ContDiff ℝ ∞ (referenceDensityShellProfileCutoff 0) :=
    referenceDensityShellProfileCutoff_zero_gevreyTwo.1
  have hcut : ContDiff ℝ ∞
      (fun q => (referenceDensityShellProfileCutoff 0 q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hcutR
  have hD : ContDiff ℝ ∞ D := D.contDiff
  let quotient : ℝ × ℝ → ℂ := fun q =>
    (referenceDensityShellProfileCutoff 0 q : ℂ) * (D q)⁻¹
  have hquotient : ContDiffOn ℝ ∞ quotient U := by
    have hcutU : ContDiffOn ℝ ∞
        (fun q => (referenceDensityShellProfileCutoff 0 q : ℂ)) U :=
      hcut.contDiffOn.mono (Set.subset_univ U)
    have hDU : ContDiffOn ℝ ∞ D U := hD.contDiffOn.mono (Set.subset_univ U)
    exact hcutU.mul (hDU.inv (fun q hq => hDne q hq))
  have hOnU : ContDiffOn ℝ ∞
      (referenceDensityShellProfilePropagator 0 chirality) U := by
    apply hquotient.congr
    intro q hq
    rw [referenceDensityShellProfilePropagator, referenceDensityShellProfileCutoff,
      referenceDensityShellDispersion_eq_linearMap]
    exact div_eq_mul_inv _ _
  have hzeroOnV : ∀ q ∈ V,
      referenceDensityShellProfilePropagator 0 chirality q = 0 := by
    intro q hq
    rcases hq with hlow | hhigh
    · have hcut0 := referenceDensityShellProfileCutoff_zero_below q hlow.le
      simp [referenceDensityShellProfilePropagator, hcut0]
    · have hcut0 := referenceDensityShellProfileCutoff_zero_above q hhigh.le
      simp [referenceDensityShellProfilePropagator, hcut0]
  have hOnV : ContDiffOn ℝ ∞
      (referenceDensityShellProfilePropagator 0 chirality) V := by
    apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (0 : ℂ))).contDiffOn.congr
    intro q hq
    exact hzeroOnV q hq
  exact contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hUopen hVopen

/-- The unit shell profile has uniform coordinate Gevrey-two jets, including the zero region
around the singular point of the Dirac denominator. -/
theorem referenceDensityShellProfilePropagator_zero_coordinate_jets (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ q a b,
      ‖shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality) (a, b) q‖ ≤
        A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hcutjet⟩ :=
    (isGevreyTwo_ofReal referenceDensityShellProfileCutoff_zero_gevreyTwo).2
  let D := referenceDensityShellDispersionLinearMap chirality
  let U : Set (ℝ × ℝ) := {q | D q ≠ 0}
  have hnorm : Continuous momentumNorm := by
    unfold momentumNorm
    fun_prop
  have hUopen : IsOpen U :=
    isOpen_ne_fun D.continuous continuous_const
  have hD : ContDiff ℝ ∞ D := D.contDiff
  have hcut : ContDiff ℝ ∞
      (fun q => (referenceDensityShellProfileCutoff 0 q : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      referenceDensityShellProfileCutoff_zero_gevreyTwo.1
  let A₁ : ℝ := 2 * ‖D‖ + 1
  have hA₁ : 0 < A₁ := by dsimp [A₁]; positivity
  let R₁ : ℝ := 4 * (1 + 2 * A₁)
  have hR₁ : 0 < R₁ := by dsimp [R₁]; positivity
  let S : ℝ := max B₀ R₁
  have hS : 0 < S := lt_of_lt_of_le hB₀ (le_max_left _ _)
  refine ⟨A₀ * 2, 2 * S, mul_pos hA₀ (by norm_num), mul_pos (by norm_num) hS, ?_⟩
  intro q a b
  by_cases hann : 1 / 2 ≤ momentumNorm q ∧ momentumNorm q ≤ 2
  · have hqnorm : ‖q‖ ≤ 2 := (momentumProductNorm_le q).trans hann.2
    have hqU : q ∈ U := by
      change D q ≠ 0
      have hDnorm : ‖D q‖ = momentumNorm q := by
        change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
        rw [← referenceDensityShellDispersion_eq_linearMap chirality]
        exact referenceDensityShellDispersion_norm chirality q
      apply norm_ne_zero_iff.mp
      rw [hDnorm]
      exact ne_of_gt (by linarith [hann.1])
    have hcutJet : ∀ i j,
        ‖shellMultiPartial (fun y =>
          (referenceDensityShellProfileCutoff 0 y : ℂ)) (i, j) q‖ ≤
          A₀ * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have h := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        hcut.contDiffOn q (Set.mem_univ q) i j).trans (hcutjet (i + j) q)
      exact h.trans (by gcongr; exact le_max_left B₀ R₁)
    have hDjet : ∀ i j,
        ‖shellMultiPartial D (i, j) q‖ ≤
          A₁ * 1 ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      simpa [A₁] using infrared_linear_coordinate_jets D q hqnorm i j
    have hDlower : (1 / 2 : ℝ) ≤ ‖D q‖ := by
      have hDnorm : ‖D q‖ = momentumNorm q := by
        change ‖referenceDensityShellDispersionLinearMap chirality q‖ = _
        rw [← referenceDensityShellDispersion_eq_linearMap chirality]
        exact referenceDensityShellDispersion_norm chirality q
      rw [hDnorm]
      exact hann.1
    have hinv := shellMultiPartial_inverse_gevreyTwo hUopen D.contDiff.contDiffOn
      (fun x hx => hx) q hqU (1 / 2) A₁ 1 (by norm_num) hA₁ (by norm_num)
      hDlower hDjet
    have hinvJet : ∀ i j,
        ‖shellMultiPartial (fun y => (D y)⁻¹) (i, j) q‖ ≤
          2 * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
      intro i j
      have h := hinv i j
      have hR : R₁ = 4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁) := by
        norm_num [R₁, A₁]
      have hscale : 4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁) ≤ S := by
        rw [← hR]
        exact le_max_right B₀ R₁
      have hscale' : (1 / 2 : ℝ)⁻¹ ≤ 2 := by norm_num
      have hpow : (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) ≤
          S ^ (i + j) := pow_le_pow_left₀ (by positivity) hscale (i + j)
      have hinner : (1 / 2 : ℝ)⁻¹ *
          (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) ≤
          2 * S ^ (i + j) := by
        calc
          _ ≤ (1 / 2 : ℝ)⁻¹ * S ^ (i + j) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ 2 * S ^ (i + j) :=
            mul_le_mul_of_nonneg_right hscale' (pow_nonneg hS.le _)
      have h' : (1 / 2 : ℝ)⁻¹ *
          (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * A₁)) ^ (i + j) *
          (Nat.factorial (i + j) : ℝ) ^ 2 ≤
          2 * S ^ (i + j) * (Nat.factorial (i + j) : ℝ) ^ 2 := by
        exact mul_le_mul_of_nonneg_right hinner (by positivity)
      exact h.trans h'
    have hmul := shellMultiPartial_mul_gevreyTwo_bound hUopen
      (hcut.contDiffOn.mono (Set.subset_univ U))
      (D.contDiff.contDiffOn.inv (fun x hx => hx)) q hqU A₀ 2 S
      hA₀.le (by norm_num) hS.le hcutJet hinvJet a b
    have hEq : referenceDensityShellProfilePropagator 0 chirality =
        (fun y => (referenceDensityShellProfileCutoff 0 y : ℂ) * (D y)⁻¹) := by
      funext y
      change (referenceDensityShellProfileCutoff 0 y : ℂ) /
        referenceDensityShellDispersion chirality y =
          (referenceDensityShellProfileCutoff 0 y : ℂ) * (D y)⁻¹
      rw [referenceDensityShellDispersion_eq_linearMap chirality]
      rfl
    rw [hEq]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  · have houtside : momentumNorm q < 1 / 2 ∨ 2 < momentumNorm q := by
      rcases not_and_or.mp hann with h | h
      · exact Or.inl (lt_of_not_ge h)
      · exact Or.inr (lt_of_not_ge h)
    have hzero : referenceDensityShellProfilePropagator 0 chirality =ᶠ[𝓝 q]
        fun _ => (0 : ℂ) := by
      rcases houtside with hlow | hhigh
      · have hevent : {y : ℝ × ℝ | momentumNorm y < 1 / 2} ∈ 𝓝 q :=
          (isOpen_Iio.preimage hnorm).mem_nhds hlow
        filter_upwards [hevent] with y hy
        simp [referenceDensityShellProfilePropagator,
          referenceDensityShellProfileCutoff_zero_below y hy.le]
      · have hevent : {y : ℝ × ℝ | 2 < momentumNorm y} ∈ 𝓝 q :=
          (isOpen_Ioi.preimage hnorm).mem_nhds hhigh
        filter_upwards [hevent] with y hy
        simp [referenceDensityShellProfilePropagator,
          referenceDensityShellProfileCutoff_zero_above y hy.le]
    have hzeroJet :
        shellMultiPartial (referenceDensityShellProfilePropagator 0 chirality) (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hzero)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hzeroJet, norm_zero]
    positivity

/-- Fourier decay for one chiral unit shell profile, obtained from the compact-support Gevrey-two
Fourier estimate in `InfraredCovarianceFourier.lean`. -/
theorem referenceDensityShellProfilePropagator_zero_fourier_decay_chirality
    (chirality : Bool) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (referenceDensityShellProfilePropagator 0 chirality) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨A, B, hA, hB, hjet⟩ :=
    referenceDensityShellProfilePropagator_zero_coordinate_jets chirality
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _) A B hA hB
  refine ⟨C, c, hC, hc, ?_⟩
  intro w
  apply hdec _ (referenceDensityShellProfilePropagator_zero_contDiff chirality)
  · intro q hq
    by_contra hball
    have hrad : 2 < momentumNorm q := by
      have hnorm : 2 < ‖q‖ := lt_of_not_ge (by
        intro hnorm
        exact hball (by
          simpa [Metric.mem_closedBall, dist_zero_right] using hnorm))
      exact lt_of_lt_of_le hnorm (momentumProductNorm_le q)
    have hzero := referenceDensityShellProfileCutoff_zero_above q hrad.le
    apply hq
    simp [referenceDensityShellProfilePropagator, hzero]
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjet q n 0
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjet q 0 n

/-- Fourier transforms of both unit shell profiles have a common Gevrey-two stretched exponential
bound. This is the continuous estimate used before torus periodization. -/
theorem referenceDensityShellProfilePropagator_zero_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ chirality w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (referenceDensityShellProfilePropagator 0 chirality) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨Ctrue, ctrue, hCtrue, hctrue, hdecTrue⟩ :=
    referenceDensityShellProfilePropagator_zero_fourier_decay_chirality true
  obtain ⟨Cfalse, cfalse, hCfalse, hcfalse, hdecFalse⟩ :=
    referenceDensityShellProfilePropagator_zero_fourier_decay_chirality false
  refine ⟨max Ctrue Cfalse, min ctrue cfalse,
    lt_of_lt_of_le hCtrue (le_max_left _ _), lt_min hctrue hcfalse, ?_⟩
  intro chirality w
  cases chirality
  · have h := hdecFalse w
    have hc : min ctrue cfalse ≤ cfalse := min_le_right _ _
    have he : Real.exp (-cfalse * Real.sqrt ‖w‖) ≤
        Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg ‖w‖]
    calc
      _ ≤ Cfalse * Real.exp (-cfalse * Real.sqrt ‖w‖) := h
      _ ≤ max Ctrue Cfalse * Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
        exact mul_le_mul (le_max_right _ _) he (Real.exp_nonneg _) (by positivity)
  · have h := hdecTrue w
    have hc : min ctrue cfalse ≤ ctrue := min_le_left _ _
    have he : Real.exp (-ctrue * Real.sqrt ‖w‖) ≤
        Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.sqrt_nonneg ‖w‖]
    calc
      _ ≤ Ctrue * Real.exp (-ctrue * Real.sqrt ‖w‖) := h
      _ ≤ max Ctrue Cfalse * Real.exp (-(min ctrue cfalse) * Real.sqrt ‖w‖) := by
        exact mul_le_mul (le_max_left _ _) he (Real.exp_nonneg _) (by positivity)

/-- The inverse Fourier transform of a unit shell propagator has stretched-exponential decay.
This is the continuous kernel estimate preceding the torus image sum. -/
theorem referenceDensityShellProfilePropagator_zero_inverse_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ chirality x,
      ‖shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator 0 chirality) x‖ ≤
          C * Real.exp (-c * Real.sqrt (momentumNorm x)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ :=
    referenceDensityShellProfilePropagator_zero_fourier_decay
  let B : ℝ := 2 * Real.pi * Real.sqrt 2
  let C : ℝ := ((2 * Real.pi) ^ 2)⁻¹ * C₀
  let c : ℝ := c₀ / Real.sqrt B
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨C, c, hC, hc, ?_⟩
  intro chirality x
  have h := infrared_scaledInverse_bound hC₀ hc₀ (hdec chirality) 1
    (by norm_num) 0 x
  simpa [C, c, B] using h

/-- The continuum shell propagator has the exact degree-minus-one dyadic scaling used in the source. -/
theorem referenceDensityShellProfilePropagator_rescale (h : ℤ) (chirality : Bool)
    (q : ℝ × ℝ) :
    referenceDensityShellProfilePropagator h chirality q =
      ((2 : ℝ) ^ (-h) : ℂ) * referenceDensityShellProfilePropagator 0 chirality
        ((2 : ℝ) ^ (-h) • q) := by
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hprev : (2 : ℝ) ^ (-(h - 1)) = 2 * s := by
    dsimp [s]
    have he : -(h - 1) = -h + 1 := by omega
    rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hcut : referenceDensityShellProfileCutoff h q =
      referenceDensityShellProfileCutoff 0 (s • q) := by
    rw [referenceDensityShellProfileCutoff, referenceDensityShellProfileCutoff]
    congr 1
    · simp [s]
    · have hz : (2 : ℝ) ^ (-((0 : ℤ) - 1)) = 2 := by norm_num
      rw [hprev, hz, smul_smul]
  have hdisp : referenceDensityShellDispersion chirality (s • q) =
      (s : ℂ) * referenceDensityShellDispersion chirality q := by
    cases chirality <;>
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul] <;> ring
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  by_cases hq : referenceDensityShellDispersion chirality q = 0
  · have hnorm : momentumNorm q = 0 := by
      rw [← referenceDensityShellDispersion_norm chirality q, hq]
      simp
    have hq1 : q.1 = 0 := by
      have hsq := congrArg (fun x : ℝ => x ^ 2) hnorm
      simp [momentumNorm] at hsq
      have hrad := (Real.sqrt_eq_zero (by positivity)).mp hsq
      nlinarith [sq_nonneg q.2]
    have hq2 : q.2 = 0 := by
      have hsq := congrArg (fun x : ℝ => x ^ 2) hnorm
      simp [momentumNorm] at hsq
      have hrad := (Real.sqrt_eq_zero (by positivity)).mp hsq
      nlinarith [sq_nonneg q.1]
    have hcut0 : referenceDensityShellProfileCutoff h (0, 0) = 0 := by
      change honeycombShellCutoff ((2 : ℝ) ^ (-h) • (0, 0)) -
        honeycombShellCutoff ((2 : ℝ) ^ (-(h - 1)) • (0, 0)) = 0
      have hs₁ : (2 : ℝ) ^ (-h) • ((0, 0) : ℝ × ℝ) = (0, 0) := by
        ext <;> simp
      have hs₂ : (2 : ℝ) ^ (-(h - 1)) • ((0, 0) : ℝ × ℝ) = (0, 0) := by
        ext <;> simp
      have hχ : honeycombShellCutoff (0, 0) = 1 :=
        honeycombShellCutoff_one _ (by simp [momentumNorm])
      rw [hs₁, hs₂, hχ]
      norm_num
    have hqzero : q = (0, 0) := by ext <;> assumption
    subst q
    have hcutunit : referenceDensityShellProfileCutoff 0 (s • (0, 0)) = 0 := by
      rw [← hcut]
      exact hcut0
    have hcutunit' : referenceDensityShellProfileCutoff 0 (0, 0) = 0 := by
      simpa using hcutunit
    simp [referenceDensityShellProfilePropagator, hcut0, hcutunit']
  · have hq0 : referenceDensityShellDispersion chirality q ≠ 0 := hq
    rw [referenceDensityShellProfilePropagator, referenceDensityShellProfilePropagator,
      hcut, hdisp]
    field_simp [hsC, hq0]
    simp [s]
    ring_nf

/-- The planar source-scale shell kernel has the prefactor and stretched exponential specified by the source. -/
theorem referenceDensityShellProfilePropagator_inverse_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h chirality x,
      ‖shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h chirality) x‖ ≤
          C * (2 : ℝ) ^ h * Real.exp
            (-c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x)) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hdec⟩ :=
    referenceDensityShellProfilePropagator_zero_inverse_fourier_decay
  refine ⟨C₀, c₀, hC₀, hc₀, ?_⟩
  intro h chirality x
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := by dsimp [s]; positivity
  have hsinvpos : 0 < s⁻¹ := inv_pos.mpr hs
  have hres := shellInverseFourierInterpolation_rescale
    (referenceDensityShellProfilePropagator 0 chirality) s hs (s⁻¹ • x)
  have hsymbol : (fun q => (s : ℂ) *
      referenceDensityShellProfilePropagator 0 chirality (s • q)) =
      referenceDensityShellProfilePropagator h chirality := by
    funext q
    simpa [s] using
      (referenceDensityShellProfilePropagator_rescale h chirality q).symm
  have harg : s • (s⁻¹ • x) = x := by
    rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  rw [hsymbol, harg] at hres
  have hnorm : momentumNorm (s⁻¹ • x) = s⁻¹ * momentumNorm x := by
    change momentumNorm (s⁻¹ * x.1, s⁻¹ * x.2) = _
    exact momentumNorm_scale x s⁻¹ hsinvpos
  have hscale : s⁻¹ = (2 : ℝ) ^ h := by
    dsimp [s]
    rw [← zpow_neg]
    congr 1
    omega
  have hcomplexNorm : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have hnormEq : ‖shellInverseFourierInterpolation
      (referenceDensityShellProfilePropagator 0 chirality) (s⁻¹ • x)‖ =
      s * ‖shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h chirality) x‖ := by
    rw [hres, norm_mul, hcomplexNorm]
  have hbase := hdec chirality (s⁻¹ • x)
  rw [hnorm] at hbase
  rw [hnormEq] at hbase
  have hbound : ‖shellInverseFourierInterpolation
      (referenceDensityShellProfilePropagator h chirality) x‖ ≤
      C₀ * s⁻¹ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x)) := by
    have hdiv : ‖shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h chirality) x‖ ≤
        (C₀ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x))) / s :=
      (le_div_iff₀ hs).2 (by simpa [mul_comm] using hbase)
    calc
      _ ≤ _ := hdiv
      _ = C₀ * s⁻¹ * Real.exp (-c₀ * Real.sqrt (s⁻¹ * momentumNorm x)) := by ring
  simpa [hscale] using hbound

private theorem referenceDensitySqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hcross : 0 ≤ Real.sqrt a * Real.sqrt b :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (Real.sqrt a + Real.sqrt b), hcross]
    _ = Real.sqrt a + Real.sqrt b := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-- The antiperiodic image signs for the two torus directions. -/
noncomputable def referenceDensityTorusImageSign (n : ℤ × ℤ) : ℂ :=
  if Even (n.1 + n.2) then 1 else -1

/-- At every fixed source scale the stretched-exponential planar kernel has an absolutely
convergent antiperiodic image series on the square torus. This is the convergence input for
periodizing one shell. -/
theorem referenceDensityShellImageSeries_summable (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    Summable (fun n : ℤ × ℤ =>
      referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h chirality)
          (x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceDensityShellProfilePropagator_inverse_fourier_decay
  let s : ℝ := (2 : ℝ) ^ h
  let s' : ℝ := s * L / Real.sqrt 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : 0 < s' := by dsimp [s']; positivity
  let v (n : ℤ × ℤ) : ℝ × ℝ := (L * (n.1 : ℝ), L * (n.2 : ℝ))
  let nr (n : ℤ × ℤ) : ℝ × ℝ := ((n.1 : ℝ), (n.2 : ℝ))
  have hgeom (n : ℤ × ℤ) :
      (L / Real.sqrt 2) * momentumNorm (nr n) ≤
        momentumNorm (x + v n) + momentumNorm x := by
    have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hprod : momentumNorm (nr n) / Real.sqrt 2 ≤ ‖nr n‖ := by
      apply (div_le_iff₀ hroot).2
      nlinarith [momentumNorm_le_sqrt_two_mul_productNorm (nr n)]
    have hscale : ‖v n‖ = L * ‖nr n‖ := by
      rw [show v n = L • nr n by
        ext <;> simp [v, nr, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    have hvec : v n = (x + v n) - x := by ext <;> simp [v] <;> ring
    calc
      _ = L * (momentumNorm (nr n) / Real.sqrt 2) := by ring
      _ ≤ L * ‖nr n‖ := mul_le_mul_of_nonneg_left hprod hL.le
      _ = ‖v n‖ := hscale.symm
      _ = ‖(x + v n) - x‖ := congrArg norm hvec
      _ ≤ ‖x + v n‖ + ‖x‖ := norm_sub_le (x + v n) x
      _ ≤ momentumNorm (x + v n) + momentumNorm x :=
        add_le_add (momentumProductNorm_le _) (momentumProductNorm_le _)
  have harg (n : ℤ × ℤ) :
      s' * momentumNorm (nr n) ≤
        s * momentumNorm (x + v n) + s * momentumNorm x := by
    dsimp [s']
    calc
      _ = s * ((L / Real.sqrt 2) * momentumNorm (nr n)) := by ring
      _ ≤ s * (momentumNorm (x + v n) + momentumNorm x) :=
        mul_le_mul_of_nonneg_left (hgeom n) hs.le
      _ = _ := by ring
  have hsqrt (n : ℤ × ℤ) :
      Real.sqrt (s' * momentumNorm (nr n)) ≤
        Real.sqrt (s * momentumNorm (x + v n)) +
          Real.sqrt (s * momentumNorm x) := by
    calc
      _ ≤ Real.sqrt (s * momentumNorm (x + v n) + s * momentumNorm x) :=
        Real.sqrt_le_sqrt (harg n)
      _ ≤ _ := referenceDensitySqrt_add_le _ _
        (mul_nonneg hs.le (momentumNorm_nonneg _))
        (mul_nonneg hs.le (momentumNorm_nonneg _))
  let D : ℝ := C * s * Real.exp (c * Real.sqrt (s * momentumNorm x))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℤ × ℤ => D * Real.exp
      (-c * Real.sqrt (s' * momentumNorm (nr n)))) := by
    obtain ⟨K, hK, hsum⟩ := infrared_exp_sqrt_lattice_sum c s' hc hs'
    obtain ⟨hsum, _⟩ := hsum s' hs' le_rfl
    exact hsum.mul_left D
  have hdom (n : ℤ × ℤ) :
      ‖referenceDensityTorusImageSign n *
          shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator h chirality) (x + v n)‖ ≤
        D * Real.exp (-c * Real.sqrt (s' * momentumNorm (nr n))) := by
    have hsign : ‖referenceDensityTorusImageSign n‖ = 1 := by
      by_cases hn : Even (n.1 + n.2) <;>
        simp [referenceDensityTorusImageSign, hn]
    have hp := hdec h chirality (x + v n)
    have hexp : Real.exp (-c * Real.sqrt (s * momentumNorm (x + v n))) ≤
        Real.exp (c * Real.sqrt (s * momentumNorm x)) *
          Real.exp (-c * Real.sqrt (s' * momentumNorm (nr n))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hsqrt n]
    calc
      _ = ‖shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator h chirality) (x + v n)‖ := by
              rw [norm_mul, hsign, one_mul]
      _ ≤ C * s * Real.exp (-c * Real.sqrt (s * momentumNorm (x + v n))) := by
              simpa [s] using hp
      _ ≤ C * s * (Real.exp (c * Real.sqrt (s * momentumNorm x)) *
            Real.exp (-c * Real.sqrt (s' * momentumNorm (nr n)))) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by dsimp [D]; ring
  have hnormsum : Summable (fun n : ℤ × ℤ =>
      ‖referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h chirality) (x + v n)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  exact hnormsum.of_norm

/-! ### Supporting statement — reflected shell image summability

```lean
theorem referenceDensityShellImageSeries_reflected_summable (L : ℝ) (hL : 0 < L)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    Summable (fun n : ℤ × ℤ =>
      referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h chirality)
          (-x + (L * (n.1 : ℝ), L * (n.2 : ℝ))))
```

- Torus and shell: `L`, `hL`, and `h` specify the positive side length and source scale.
- Chirality and point: `chirality` and `x` select the planar shell and spatial lift.
- Conclusion: the reflected antiperiodic image terms are absolutely summable; the reflection
  aligns the positive-phase inverse interpolation with the finite kernel's negative phase.
 -/

/-- The absolutely convergent antiperiodic image periodization of one planar shell, with the
reflected argument matching the finite kernel's negative Fourier phase. The inverse interpolation
uses `exp(+i q·x)`, whereas the finite torus kernel uses `exp(-i k·x)`; Poisson summation therefore
periodizes the planar kernel at `-x + L n`. -/
noncomputable def referenceDensityTorusShellImageKernel (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ × ℤ,
    referenceDensityTorusImageSign n *
      shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h chirality)
        (-x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))

/-- The reflected antiperiodic image series is absolutely convergent at every spatial lift. -/
theorem referenceDensityShellImageSeries_reflected_summable (L : ℝ) (hL : 0 < L)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    Summable (fun n : ℤ × ℤ =>
      referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h chirality)
          (-x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))) := by
  simpa using referenceDensityShellImageSeries_summable L hL h chirality (-x)

/-- The shell multiplier is odd: the radial shell cutoff is even and the chiral Dirac
denominator is odd. At the origin both cumulative cutoffs agree, so the quotient's prescribed
zero value is odd there as well. -/
theorem referenceDensityShellProfilePropagator_odd (h : ℤ) (chirality : Bool)
    (q : ℝ × ℝ) :
    referenceDensityShellProfilePropagator h chirality (-q) =
      -referenceDensityShellProfilePropagator h chirality q := by
  have hcut (r : ℝ × ℝ) :
      referenceDensityShellProfileCutoff h (-r) =
        referenceDensityShellProfileCutoff h r := by
    unfold referenceDensityShellProfileCutoff
    rw [show (2 : ℝ) ^ (-h) • -r = -((2 : ℝ) ^ (-h) • r) by simp,
      show (2 : ℝ) ^ (-(h - 1)) • -r = -((2 : ℝ) ^ (-(h - 1)) • r) by simp,
      honeycombShellCutoff_even, honeycombShellCutoff_even]
  have hdisp (r : ℝ × ℝ) :
      referenceDensityShellDispersion chirality (-r) =
        -referenceDensityShellDispersion chirality r := by
    rw [referenceDensityShellDispersion_eq_linearMap chirality]
    simp
  by_cases hq : q = (0, 0)
  · subst q
    have hzero : referenceDensityShellProfileCutoff h (0, 0) = 0 := by
      unfold referenceDensityShellProfileCutoff
      have hone (a : ℝ) :
          honeycombShellCutoff (a • (0, 0)) = 1 := by
        have hnorm : momentumNorm (a • (0, 0)) ≤ 1 := by simp [momentumNorm]
        exact honeycombShellCutoff_one _ hnorm
      rw [hone, hone]
      ring
    simp [referenceDensityShellProfilePropagator, hzero]
  · have hden : referenceDensityShellDispersion chirality q ≠ 0 := by
      intro hd
      apply hq
      have hn : momentumNorm q = 0 := by
        rw [← referenceDensityShellDispersion_norm chirality q, hd, norm_zero]
      have hs := Real.sq_sqrt (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity)
      have hsum : q.1 ^ 2 + q.2 ^ 2 = 0 := by
        dsimp [momentumNorm] at hn
        nlinarith [hs]
      have h1 : q.1 = 0 := by nlinarith [sq_nonneg q.2]
      have h2 : q.2 = 0 := by nlinarith [sq_nonneg q.1]
      ext <;> assumption
    rw [referenceDensityShellProfilePropagator,
      referenceDensityShellProfilePropagator, hcut q, hdisp q]
    rw [div_neg]

/-! ### Oddness of the planar shell multiplier

```lean
theorem referenceDensityShellProfilePropagator_odd (h : ℤ) (chirality : Bool)
    (q : ℝ × ℝ) :
    referenceDensityShellProfilePropagator h chirality (-q) =
      -referenceDensityShellProfilePropagator h chirality q
```

- Scale and chirality: `h` and `chirality` select the source shell.
- Momentum: `q` ranges over the whole physical momentum plane.
- Conclusion: the shell multiplier is odd, including its zero value at the origin.
 -/

/-- The antiperiodic image sign is unchanged by reversing both lattice coordinates. -/
theorem referenceDensityTorusImageSign_neg (n : ℤ × ℤ) :
    referenceDensityTorusImageSign (-n) = referenceDensityTorusImageSign n := by
  simp [referenceDensityTorusImageSign, Prod.fst_neg, Prod.snd_neg, parity_simps]

/-- With the positive-phase inverse transform used in this file, reflecting the argument in the
image series is necessary: the unreflected series is its negative for this odd shell kernel. -/
theorem referenceDensityTorusShellImageKernel_eq_neg_unreflected (L : ℝ) (hL : 0 < L)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityTorusShellImageKernel L hL h chirality x =
      -∑' n : ℤ × ℤ,
        referenceDensityTorusImageSign n *
          shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator h chirality)
            (x + (L * (n.1 : ℝ), L * (n.2 : ℝ))) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  have hterm (n : ℤ × ℤ) :
      referenceDensityTorusImageSign n *
          shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator h chirality)
            (-x + (L * (n.1 : ℝ), L * (n.2 : ℝ))) =
        -(referenceDensityTorusImageSign (e n) *
          shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator h chirality)
            (x + (L * ((e n).1 : ℝ), L * ((e n).2 : ℝ)))) := by
    have he : e n = -n := by ext <;> simp [e]
    have harg : -x + (L * (n.1 : ℝ), L * (n.2 : ℝ)) =
        -(x + (L * (-(n.1 : ℤ) : ℝ), L * (-(n.2 : ℤ) : ℝ))) := by
      have hv : (L * (n.1 : ℝ), L * (n.2 : ℝ)) =
          -(L * (-(n.1 : ℤ) : ℝ), L * (-(n.2 : ℤ) : ℝ)) := by
        ext <;> simp
      rw [hv]
      ext <;> simp <;> ring
    rw [harg]
    rw [shellInverseFourierInterpolation_odd_of_odd _
      (referenceDensityShellProfilePropagator_odd h chirality)]
    have hs : referenceDensityTorusImageSign (e n) =
        referenceDensityTorusImageSign n := by rw [he, referenceDensityTorusImageSign_neg]
    have hx' : x + (L * ((e n).1 : ℝ), L * ((e n).2 : ℝ)) =
        x + (L * (-(n.1 : ℤ) : ℝ), L * (-(n.2 : ℤ) : ℝ)) := by
      rw [he]
      congr 1
      ext <;> simp
    rw [hs, hx']
    ring
  unfold referenceDensityTorusShellImageKernel
  rw [show (fun n : ℤ × ℤ => referenceDensityTorusImageSign n *
      shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h chirality)
        (-x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))) =
      fun n => -(referenceDensityTorusImageSign (e n) *
        shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h chirality)
          (x + (L * ((e n).1 : ℝ), L * ((e n).2 : ℝ)))) by
        funext n; exact hterm n]
  let f (n : ℤ × ℤ) : ℂ := referenceDensityTorusImageSign n *
    shellInverseFourierInterpolation
      (referenceDensityShellProfilePropagator h chirality)
      (x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))
  calc
    (∑' n : ℤ × ℤ, -(f (e n))) = -(∑' n : ℤ × ℤ, f (e n)) := by
      exact tsum_neg
    _ = -(∑' n : ℤ × ℤ, f n) := by
      rw [e.tsum_eq f]

/-! ### Reflected and unreflected image conventions

```lean
theorem referenceDensityTorusShellImageKernel_eq_neg_unreflected
    (L : ℝ) (hL : 0 < L) (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    referenceDensityTorusShellImageKernel L hL h chirality x =
      -∑' n : ℤ × ℤ,
        referenceDensityTorusImageSign n *
          shellInverseFourierInterpolation
            (referenceDensityShellProfilePropagator h chirality)
            (x + (L * (n.1 : ℝ), L * (n.2 : ℝ)))
```

- Torus size and scale: `L`, `hL`, and `h` select the positive torus and shell.
- Chirality and point: `chirality` and `x` select the spatial kernel value.
- Conclusion: because the multiplier is odd and the inverse transform has positive phase, the
  reflected antiperiodic image periodization is the negative of the unreflected one.
 -/

/-! ### Supporting statement — absolute convergence of one shell image periodization

```lean
theorem referenceDensityShellImageSeries_summable (L : ℝ) (hL : 0 < L) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    Summable (fun n : ℤ × ℤ =>
      referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation
          (referenceDensityShellProfilePropagator h chirality)
          (x + (L * (n.1 : ℝ), L * (n.2 : ℝ))))
```

- Torus and source scale: `L`, `hL`, and `h` specify the positive torus side and shell.
- Chirality and spatial lift: `chirality` and `x` select the kernel.
- Conclusion: the antiperiodically signed planar image terms are absolutely summable. This makes
  `referenceDensityTorusShellImageKernel` a genuine image-series definition at every `x`.
 -/

/-! ### Supporting statement — source-scale planar shell decay

```lean
theorem referenceDensityShellProfilePropagator_inverse_fourier_decay :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ h chirality x,
      ‖shellInverseFourierInterpolation
        (referenceDensityShellProfilePropagator h chirality) x‖ ≤
          C * (2 : ℝ) ^ h * Real.exp
            (-c * Real.sqrt ((2 : ℝ) ^ h * momentumNorm x))
```

- Scale, chirality, and point: `h`, `chirality`, and `x` are universally quantified.
- Uniform constants: the leading existential quantifiers provide positive `C` and `c`,
  independent of scale and chirality.
- Conclusion: the inverse Fourier shell kernel has the claimed source-scale prefactor and
  stretched-exponential envelope. The proof uses exact dyadic rescaling of the multiplier and
  the compact-support Gevrey-two Fourier estimate.
 -/

/-- The Fourier phase of an antiperiodic torus mode at a spatial lift. -/
noncomputable def referenceDensityTorusFourierPhase (L : ℝ) (hL : 0 < L) (N : ℕ)
    (k : ReferenceDensityRetainedMode L hL N) (x : ℝ × ℝ) : ℂ :=
  -Complex.I *
    (((referenceDensityShellMomentum L k.1).1 * x.1 +
      (referenceDensityShellMomentum L k.1).2 * x.2 : ℝ) : ℂ)

/-- The Fourier phase for an unrestricted antiperiodic lattice index. -/
noncomputable def referenceDensityTorusRawFourierPhase (L : ℝ) (k : ℤ × ℤ)
    (x : ℝ × ℝ) : ℂ :=
  -Complex.I * (((referenceDensityShellMomentum L k).1 * x.1 +
    (referenceDensityShellMomentum L k).2 * x.2 : ℝ) : ℂ)

/-- A single source-scale shell of the finite torus Green kernel. -/
noncomputable def referenceDensityFiniteTorusShellKernel (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ *
    ∑ k : ReferenceDensityRetainedMode L hL N,
      Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
        referenceDensityShellPropagator L h chirality k.1

/-- A shell Green kernel has the crude annular bound `O(2^h)`. Spatial decay requires the
Fourier cancellation developed after this counting estimate. -/
theorem referenceDensityFiniteTorusShellKernel_norm_le_crude
    (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
      ((L ^ 2)⁻¹) *
        (((referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(h - 1)) := by
  classical
  let active : Finset (ReferenceDensityRetainedMode L hLpos N) :=
    Finset.univ.filter (fun k => referenceDensityShellCutoff L h k.1 ≠ 0)
  have hsum :
      (∑ k : ReferenceDensityRetainedMode L hLpos N,
        Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
          referenceDensityShellPropagator L h chirality k.1) =
      ∑ k ∈ active,
        Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
          referenceDensityShellPropagator L h chirality k.1 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases hcut : referenceDensityShellCutoff L h k.1 ≠ 0
    · simp [active, hcut]
    · have hz : referenceDensityShellPropagator L h chirality k.1 = 0 := by
        simp [referenceDensityShellPropagator, not_ne_iff.mp hcut]
      simp [active, hcut, hz]
  have hfac : ‖((L : ℂ) ^ 2)⁻¹‖ = (L ^ 2)⁻¹ := by
    simp [norm_inv, norm_pow, Complex.norm_real, abs_of_pos (lt_of_lt_of_le zero_lt_one hL)]
  have hcard : active.card ≤
      (referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard := by
    have hzero (k : ℤ × ℤ) : k + (0, 0) = k := by ext <;> simp
    simpa [active, hzero] using
      referenceDensityShellActiveModes_card_le L hL hLpos N h (0, 0)
  unfold referenceDensityFiniteTorusShellKernel
  rw [hsum, norm_mul, hfac]
  calc
    (L ^ 2)⁻¹ *
        ‖∑ k ∈ active,
          Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
            referenceDensityShellPropagator L h chirality k.1‖ ≤
      (L ^ 2)⁻¹ * ((active.card : ℝ) * (2 : ℝ) ^ (-(h - 1))) := by
        gcongr
        calc
          _ ≤ ∑ k ∈ active,
              ‖Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x) *
                referenceDensityShellPropagator L h chirality k.1‖ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ active, (2 : ℝ) ^ (-(h - 1)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hphase : (referenceDensityTorusRawFourierPhase L k.1 x).re = 0 := by
              simp [referenceDensityTorusRawFourierPhase]
            rw [norm_mul, Complex.norm_exp, hphase, Real.exp_zero, one_mul]
            have hprop := referenceDensityShellPropagator_norm_le_of_cutoff
              L hLpos h chirality k.1
            have hactive : referenceDensityShellCutoff L h k.1 ≠ 0 :=
              (Finset.mem_filter.mp hk).2
            simpa [hactive] using hprop
          _ = _ := by simp
    _ ≤ (L ^ 2)⁻¹ *
        (((referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(h - 1)) := by
      have hcardReal : (active.card : ℝ) ≤
          ((referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard : ℝ) := by
        exact_mod_cast hcard
      have hscale : 0 ≤ (2 : ℝ) ^ (-(h - 1)) := zpow_nonneg (by norm_num) _
      have hvol : 0 ≤ (L ^ 2)⁻¹ := by positivity
      calc
        (L ^ 2)⁻¹ * ((active.card : ℝ) * (2 : ℝ) ^ (-(h - 1))) =
            ((L ^ 2)⁻¹ * (active.card : ℝ)) * (2 : ℝ) ^ (-(h - 1)) := by ring
        _ ≤ ((L ^ 2)⁻¹ *
            (((referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-(h - 1)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcardReal hvol) hscale
        _ = (L ^ 2)⁻¹ *
            (((referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard : ℕ) : ℝ) *
              (2 : ℝ) ^ (-(h - 1)) := by ring

/-! ### Supporting statement — finite shell kernel counting bound

```lean
theorem referenceDensityFiniteTorusShellKernel_norm_le_crude
    (L : ℝ) (hL : 1 ≤ L) (hLpos : 0 < L) (N : ℕ) (h : ℤ)
    (chirality : Bool) (x : ℝ × ℝ) :
    ‖referenceDensityFiniteTorusShellKernel L hLpos N h chirality x‖ ≤
      ((L ^ 2)⁻¹) *
        (((referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard : ℕ) : ℝ) *
          (2 : ℝ) ^ (-(h - 1))
```

- Torus size: `L` is at least one and positive.
- Cutoff and shell: `N` and `h` specify the retained finite carrier and the source-scale shell.
- Chirality and spatial lift: `chirality` and `x` select the shell kernel value.
- Conclusion: the absolute value is bounded by the shifted-lattice count in the shell's outer
  momentum ball, times the uniform per-mode annular propagator bound.
- This is the counting estimate; it does not give off-collision spatial
  decay or the pointwise cutoff limit.
 -/

/-- The finite-cutoff Green kernel as the Fourier sum of the retained antiperiodic modes. -/
noncomputable def referenceDensityFiniteTorusGreenKernel (L : ℝ) (hL : 0 < L) (N : ℕ)
    (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ *
    ∑ k : ReferenceDensityRetainedMode L hL N,
      Complex.exp (referenceDensityTorusFourierPhase L hL N k x) *
        referenceDensityPropagatorMultiplier L hL N chirality k

/-- The finite-cutoff Green kernel vanishes at the collision point by the antiperiodic
quarter-turn symmetry. This fixes the collision value along the full ultraviolet sequence. -/
theorem referenceDensityFiniteTorusGreenKernel_zero (L : ℝ) (hL : 0 < L) (N : ℕ)
    (chirality : Bool) :
    referenceDensityFiniteTorusGreenKernel L hL N chirality (0, 0) = 0 := by
  unfold referenceDensityFiniteTorusGreenKernel
  have hphase (k : ReferenceDensityRetainedMode L hL N) :
      referenceDensityTorusFourierPhase L hL N k (0, 0) = 0 := by
    simp [referenceDensityTorusFourierPhase]
  simp_rw [hphase, Complex.exp_zero, one_mul]
  let rot := referenceDensityRetainedQuarterTurn L hL N
  let factor : ℂ := -(if chirality then Complex.I else -Complex.I)
  have hprop (k : ReferenceDensityRetainedMode L hL N) :
      referenceDensityPropagatorMultiplier L hL N chirality (rot k) =
        factor * referenceDensityPropagatorMultiplier L hL N chirality k := by
    change referenceDensityRawPropagatorMultiplier L hL N chirality
        (referenceDensityQuarterTurn k.1) = _
    exact referenceDensityRawPropagatorMultiplier_quarterTurn L hL N chirality k.1
  have hrot :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityPropagatorMultiplier L hL N chirality k) =
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityPropagatorMultiplier L hL N chirality (rot k) := by
    exact (Equiv.sum_comp rot
      (fun k : ReferenceDensityRetainedMode L hL N =>
        referenceDensityPropagatorMultiplier L hL N chirality k)).symm
  have hsum :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityPropagatorMultiplier L hL N chirality k) =
      factor * ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityPropagatorMultiplier L hL N chirality k := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityPropagatorMultiplier L hL N chirality (rot k) := hrot
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          factor * referenceDensityPropagatorMultiplier L hL N chirality k := by
            apply Fintype.sum_congr
            intro k
            exact hprop k
      _ = _ := by rw [Finset.mul_sum]
  have hfactor : factor ≠ 1 := by
    cases chirality <;> intro h
    · have hr := congrArg Complex.re h
      norm_num [factor] at hr
    · have hr := congrArg Complex.re h
      norm_num [factor] at hr
  have hsumZero :
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityPropagatorMultiplier L hL N chirality k = 0 := by
    have hmul : (1 - factor) *
        ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityPropagatorMultiplier L hL N chirality k = 0 := by
      calc
        _ = (∑ k : ReferenceDensityRetainedMode L hL N,
              referenceDensityPropagatorMultiplier L hL N chirality k) -
            factor * ∑ k : ReferenceDensityRetainedMode L hL N,
              referenceDensityPropagatorMultiplier L hL N chirality k := by ring
        _ = 0 := by rw [← hsum]; ring
    rcases mul_eq_zero.mp hmul with h | h
    · exact (False.elim (hfactor ((sub_eq_zero.mp h).symm)))
    · exact h
  rw [hsumZero]
  simp

/-- The finite Fourier Green kernels converge at the collision point, where their symmetric
antiperiodic regularization fixes the value to zero. -/
theorem referenceDensityFiniteTorusGreenKernel_tendsto_collision
    (L : ℝ) (hL : 0 < L) (chirality : Bool) :
    Tendsto (fun N : ℕ => referenceDensityFiniteTorusGreenKernel L hL N chirality (0, 0))
      atTop (𝓝 (0 : ℂ)) := by
  have hseq :
      (fun N : ℕ =>
        referenceDensityFiniteTorusGreenKernel L hL N chirality (0, 0)) =
        fun _ => (0 : ℂ) := by
    funext N
    exact referenceDensityFiniteTorusGreenKernel_zero L hL N chirality
  rw [hseq]
  exact tendsto_const_nhds

/-! ### Pointwise collision limit

The Lean statement is

    theorem referenceDensityFiniteTorusGreenKernel_tendsto_collision
        (L : ℝ) (hL : 0 < L) (chirality : Bool) :
        Tendsto
          (fun N : ℕ =>
            referenceDensityFiniteTorusGreenKernel L hL N chirality (0, 0))
          atTop (𝓝 (0 : ℂ))

- Torus and chirality: L, hL, and chirality specify the finite Green kernel sequence.
- Spatial point: the collision point is (0,0).
- Conclusion: the finite cutoff sequence converges there to zero, by the quarter-turn
  antisymmetry already proved for each cutoff.
 -/

/-! ### Supporting statement — finite collision value

```lean
theorem referenceDensityFiniteTorusGreenKernel_zero (L : ℝ) (hL : 0 < L) (N : ℕ)
    (chirality : Bool) :
    referenceDensityFiniteTorusGreenKernel L hL N chirality (0, 0) = 0
```

- Torus and cutoff: `L`, `hL`, and `N` specify the finite antiperiodic Fourier sum.
- Chirality: `chirality` selects the propagator phase.
- Collision point: the spatial lift is the origin.
- Conclusion: every finite cutoff has zero kernel at the collision point by quarter-turn
  antisymmetry. It does not prove convergence at other spatial lifts.
 -/

/-- A fundamental square for the flat torus of side length `L`. -/
def referenceDensityTorusCell (L : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (0, 0) (L, L)

/-- Lebesgue measure restricted to the torus fundamental square. -/
noncomputable def referenceDensityTorusCellMeasure (L : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (referenceDensityTorusCell L)

/-- Cyclic successor of a vertex label, with the last label joined back to zero. -/
def referenceDensityTorusCycleNext {l : ℕ} (hl : 0 < l) (i : Fin l) : Fin l :=
  ⟨(i.val + 1) % l, Nat.mod_lt _ hl⟩

/-- The full torus cycle integrand for a source `A` and a kernel function. -/
noncomputable def referenceDensityTorusCycleIntegrand {l : ℕ}
    (hl : 0 < l) (g : ℝ × ℝ → ℂ)
    (A : ℝ × ℝ → ℂ) (x : Fin l → ℝ × ℝ) : ℂ :=
  ∏ i : Fin l, A (x i) * g (x i - x (referenceDensityTorusCycleNext hl i))

/-- The measure on `l` independent coordinates of the torus fundamental square. -/
noncomputable def referenceDensityTorusCellProductMeasure (L : ℝ) (l : ℕ) :
    Measure (Fin l → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin l => referenceDensityTorusCellMeasure L)

/- Integrability predicate for the full cycle product, including simultaneous and partial
collisions. It is a condition on a supplied kernel, not a proof that the limiting kernel exists. -/
def referenceDensityTorusCycleIntegrable {L : ℝ} {l : ℕ}
    (hl : 3 ≤ l) (g : ℝ × ℝ → ℂ)
    (A : ℝ × ℝ → ℂ) : Prop :=
  Integrable (referenceDensityTorusCycleIntegrand (Nat.zero_lt_of_lt hl) g A)
    (referenceDensityTorusCellProductMeasure L l)

/-- The collision-inclusive torus cycle integral for a supplied kernel. -/
noncomputable def referenceDensityTorusLoopTrace {L : ℝ} {l : ℕ} (hl : 3 ≤ l)
    (g : ℝ × ℝ → ℂ)
    (A : ℝ × ℝ → ℂ)
    (_hInt : referenceDensityTorusCycleIntegrable (L := L) hl g A) : ℂ :=
  ∫ x : Fin l → ℝ × ℝ,
    referenceDensityTorusCycleIntegrand (Nat.zero_lt_of_lt hl) g A x
      ∂referenceDensityTorusCellProductMeasure L l

/-- The cycle integral for the constant unit source and a supplied kernel. -/
noncomputable def referenceDensityTorusKernelCycleTrace {L : ℝ} {l : ℕ} (hl : 3 ≤ l)
    (g : ℝ × ℝ → ℂ)
    (hInt : referenceDensityTorusCycleIntegrable (L := L) hl g (fun _ => 1)) : ℂ :=
  referenceDensityTorusLoopTrace hl g (fun _ => 1) hInt

/-- The normalized torus mean of an integrable source on the fundamental square. -/
noncomputable def referenceDensityTorusMean (L : ℝ) (A : ℝ × ℝ → ℂ)
    (_hA : Integrable A (referenceDensityTorusCellMeasure L)) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ * ∫ x : ℝ × ℝ, A x ∂referenceDensityTorusCellMeasure L

/-- For a supplied integrable kernel, a constant source factors out of its cycle integral.
This is a generic algebraic helper; it does not construct the torus Green kernel. -/
theorem referenceDensityTorusLoopTrace_constantSource_of_integrableKernel
    {L : ℝ} {l : ℕ} (hl : 3 ≤ l) (g : ℝ × ℝ → ℂ) (a : ℂ)
    (hA : referenceDensityTorusCycleIntegrable (L := L) hl g (fun _ => a))
    (hOne : referenceDensityTorusCycleIntegrable (L := L) hl g (fun _ => 1)) :
    referenceDensityTorusLoopTrace hl g (fun _ => a) hA =
      a ^ l * referenceDensityTorusKernelCycleTrace hl g hOne := by
  unfold referenceDensityTorusLoopTrace referenceDensityTorusKernelCycleTrace
  have hpoint (x : Fin l → ℝ × ℝ) :
      referenceDensityTorusCycleIntegrand (Nat.zero_lt_of_lt hl) g (fun _ => a) x =
        a ^ l * referenceDensityTorusCycleIntegrand
          (Nat.zero_lt_of_lt hl) g (fun _ => 1) x := by
    simp only [referenceDensityTorusCycleIntegrand, Function.const_apply, one_mul]
    calc
      (∏ i : Fin l, a *
          g (x i - x (referenceDensityTorusCycleNext (Nat.zero_lt_of_lt hl) i))) =
        (∏ i : Fin l, a) *
          ∏ i : Fin l,
            g (x i - x (referenceDensityTorusCycleNext (Nat.zero_lt_of_lt hl) i)) := by
              rw [Finset.prod_mul_distrib]
      _ = a ^ l * ∏ i : Fin l,
          g (x i - x (referenceDensityTorusCycleNext (Nat.zero_lt_of_lt hl) i)) := by
            simp
  calc
    _ = ∫ x : Fin l → ℝ × ℝ,
        a ^ l * referenceDensityTorusCycleIntegrand
          (Nat.zero_lt_of_lt hl) g (fun _ => 1) x
          ∂referenceDensityTorusCellProductMeasure L l := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hpoint
    _ = a ^ l * ∫ x : Fin l → ℝ × ℝ,
        referenceDensityTorusCycleIntegrand
          (Nat.zero_lt_of_lt hl) g (fun _ => 1) x
          ∂referenceDensityTorusCellProductMeasure L l := by
            rw [integral_const_mul]
    _ = _ := rfl

/-! ### Supporting statement — constant-source cycle trace for an integrable kernel

```lean
theorem referenceDensityTorusLoopTrace_constantSource_of_integrableKernel
    {L : ℝ} {l : ℕ} (hl : 3 ≤ l) (g : ℝ × ℝ → ℂ) (a : ℂ)
    (hA : referenceDensityTorusCycleIntegrable (L := L) hl g (fun _ => a))
    (hOne : referenceDensityTorusCycleIntegrable (L := L) hl g (fun _ => 1)) :
    referenceDensityTorusLoopTrace hl g (fun _ => a) hA =
      a ^ l * referenceDensityTorusKernelCycleTrace hl g hOne
```

- Kernel and source order: `g` is supplied and `hl` states `l ≥ 3`.
- Constant source: `a` is inserted at every cycle vertex.
- Well-definedness: `hA` and `hOne` supply full-cell cycle integrability for the source and unit
  source.
- Conclusion: the constant source factors as `a^l` times the kernel cycle trace.
- This generic helper neither constructs the cutoff limit nor proves the variable-source
  loop cancellation through collisions.
 -/

end TiltedIsing.Impl.RG
