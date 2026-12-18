-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityShells
public import TiltedIsing.Impl.RG.ReferenceDensityBubble
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Single shell bubbles on the reference torus

This module records the finite shell-pair bubble and proves its zero-momentum cancellation by
the antiperiodic quarter-turn symmetry. It also proves the uniform per-shell estimate by shifted
lattice counting and the antiperiodic infrared gap. The three-case mixed lower-cutoff summation
remains an analytic estimate beyond these per-shell bounds.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- A quarter-turn of a physical momentum vector. -/
def referenceDensityTurnVector (q : ℝ × ℝ) : ℝ × ℝ := (-q.2, q.1)

/-- The physical torus momentum rotates with the shifted antiperiodic lattice index. -/
theorem referenceDensityShellMomentum_quarterTurn (L : ℝ) (k : ℤ × ℤ) :
    referenceDensityShellMomentum L (referenceDensityQuarterTurn k) =
      referenceDensityTurnVector (referenceDensityShellMomentum L k) := by
  change referenceDensityPhysicalModeMomentum L (referenceDensityQuarterTurn k) =
    (-(referenceDensityPhysicalModeMomentum L k).2,
      (referenceDensityPhysicalModeMomentum L k).1)
  exact referenceDensityPhysicalModeMomentum_quarterTurn L k

private theorem referenceDensityTurnVector_norm (q : ℝ × ℝ) :
    momentumNorm (referenceDensityTurnVector q) = momentumNorm q := by
  unfold referenceDensityTurnVector momentumNorm
  congr 1 <;> ring

private theorem referenceDensityProductNorm_le_momentumNorm (q : ℝ × ℝ) :
    ‖q‖ ≤ momentumNorm q := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2
      (by nlinarith [sq_abs q.1])
  · rw [Real.norm_eq_abs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2
      (by nlinarith [sq_abs q.2])

private theorem referenceDensityMomentumNorm_neg (q : ℝ × ℝ) :
    momentumNorm (-q) = momentumNorm q := by
  simp [momentumNorm]

private theorem referenceDensityShellDispersion_norm_aux (chirality : Bool) (q : ℝ × ℝ) :
    ‖referenceDensityShellDispersion chirality q‖ = momentumNorm q := by
  cases chirality <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
      momentumNorm, Complex.norm_def, Complex.normSq] <;> ring_nf

/-- The fixed smooth radial cutoff has a global Lipschitz constant.  Compact support controls its
derivative outside a bounded set, and continuity controls the derivative on that set.  This is
the quantitative input for the high-scale finite-difference estimate. -/
theorem honeycombShellCutoff_global_lipschitz :
    ∃ C : NNReal, ∀ q r : ℝ × ℝ,
      ‖honeycombShellCutoff q - honeycombShellCutoff r‖ ≤ C * ‖q - r‖ := by
  have hcompact : HasCompactSupport honeycombShellCutoff := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × ℝ) 2)
    apply Function.support_subset_iff'.mpr
    intro q hq
    have hqnorm : 2 < ‖q‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, sub_zero] using hq
    have hrad' : 2 < momentumNorm q :=
      lt_of_lt_of_le hqnorm (referenceDensityProductNorm_le_momentumNorm q)
    have hrad : 2 ≤ momentumNorm q := hrad'.le
    exact honeycombShellCutoff_zero q hrad
  obtain ⟨C, hLip⟩ := honeycombShellCutoff_contDiff.lipschitzWith_of_hasCompactSupport
    hcompact (by norm_num)
  refine ⟨C, ?_⟩
  intro q r
  have hdist := hLip.dist_le_mul q r
  simpa [dist_eq_norm, Real.dist_eq, sub_eq_add_neg] using hdist

/-- The continuum shell cutoff profile at dyadic scale `h`. -/
noncomputable def referenceDensityShellProfileCutoff (h : ℤ) (q : ℝ × ℝ) : ℝ :=
  honeycombShellCutoff ((2 : ℝ) ^ (-h) • q) -
    honeycombShellCutoff ((2 : ℝ) ^ (-(h - 1)) • q)

/-- The continuum shell propagator symbol, defined on all physical momenta. -/
noncomputable def referenceDensityShellProfilePropagator (h : ℤ) (chirality : Bool)
    (q : ℝ × ℝ) : ℂ :=
  (referenceDensityShellProfileCutoff h q : ℂ) /
    referenceDensityShellDispersion chirality q

/-- The scale-`h` shell cutoff has a finite difference bounded by its scaled gradient. -/
theorem referenceDensityShellProfileCutoff_finiteDifference (h : ℤ) (q r : ℝ × ℝ) :
    ∃ C : NNReal,
      |referenceDensityShellProfileCutoff h q - referenceDensityShellProfileCutoff h r| ≤
        3 * C * (2 : ℝ) ^ (-h) * momentumNorm (q - r) := by
  obtain ⟨C, hC⟩ := honeycombShellCutoff_global_lipschitz
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := zpow_pos (by norm_num) _
  have ht : (2 : ℝ) ^ (-(h - 1)) = 2 * s := by
    dsimp [s]
    have he : -(h - 1) = -h + 1 := by omega
    rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hscaled (t : ℝ) (ht0 : 0 ≤ t) :
      ‖t • q - t • r‖ ≤ t * momentumNorm (q - r) := by
    calc
      ‖t • q - t • r‖ = ‖t • (q - r)‖ := by rw [← smul_sub]
      _ = t * ‖q - r‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      _ ≤ t * momentumNorm (q - r) :=
        mul_le_mul_of_nonneg_left (referenceDensityProductNorm_le_momentumNorm _)
          ht0
  have hfirst :
      |honeycombShellCutoff (s • q) - honeycombShellCutoff (s • r)| ≤
        (C : ℝ) * s * momentumNorm (q - r) := by
    have h := hC (s • q) (s • r)
    have hd := hscaled s hs.le
    simpa [Real.norm_eq_abs, mul_assoc] using
      (le_trans h (mul_le_mul_of_nonneg_left hd C.2))
  have hsecond :
      |honeycombShellCutoff ((2 * s) • q) - honeycombShellCutoff ((2 * s) • r)| ≤
        (C : ℝ) * (2 * s) * momentumNorm (q - r) := by
    have h := hC ((2 * s) • q) ((2 * s) • r)
    have hd := hscaled (2 * s) (by positivity)
    simpa [Real.norm_eq_abs, mul_assoc] using
      (le_trans h (mul_le_mul_of_nonneg_left hd C.2))
  have hcut :
      |referenceDensityShellProfileCutoff h q - referenceDensityShellProfileCutoff h r| ≤
        3 * (C : ℝ) * s * momentumNorm (q - r) := by
    rw [referenceDensityShellProfileCutoff, referenceDensityShellProfileCutoff, ht]
    calc
      |(honeycombShellCutoff (s • q) - honeycombShellCutoff ((2 * s) • q)) -
          (honeycombShellCutoff (s • r) - honeycombShellCutoff ((2 * s) • r))| =
        |(honeycombShellCutoff (s • q) - honeycombShellCutoff (s • r)) -
          (honeycombShellCutoff ((2 * s) • q) - honeycombShellCutoff ((2 * s) • r))| := by
            congr 1 <;> ring
      _ ≤ |honeycombShellCutoff (s • q) - honeycombShellCutoff (s • r)| +
          |honeycombShellCutoff ((2 * s) • q) - honeycombShellCutoff ((2 * s) • r)| :=
            abs_sub _ _
      _ ≤ (C : ℝ) * s * momentumNorm (q - r) +
          (C : ℝ) * (2 * s) * momentumNorm (q - r) := add_le_add hfirst hsecond
      _ = 3 * (C : ℝ) * s * momentumNorm (q - r) := by ring
  exact ⟨C, by simpa [s, mul_assoc, mul_left_comm, mul_comm] using hcut⟩

/-- The shell cutoff is bounded by one in absolute value. -/
private theorem referenceDensityShellProfileCutoff_abs_le_one (h : ℤ) (q : ℝ × ℝ) :
    |referenceDensityShellProfileCutoff h q| ≤ 1 := by
  have h₁ := honeycombShellCutoff_mem_unitInterval ((2 : ℝ) ^ (-h) • q)
  have h₂ := honeycombShellCutoff_mem_unitInterval ((2 : ℝ) ^ (-(h - 1)) • q)
  rw [abs_le]
  constructor <;> dsimp [referenceDensityShellProfileCutoff] <;> linarith

/-- The chiral shell dispersion is linear in physical momentum. -/
private theorem referenceDensityShellDispersion_sub (chirality : Bool) (q r : ℝ × ℝ) :
    referenceDensityShellDispersion chirality q - referenceDensityShellDispersion chirality r =
      referenceDensityShellDispersion chirality (q - r) := by
  cases chirality <;>
    apply Complex.ext <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;> ring

/-- A high-scale finite difference of the shell propagator costs two inverse powers of its
dyadic scale. This is the ultraviolet gain used in the third case of the three-case shell-pair estimate. -/
theorem referenceDensityShellProfilePropagator_finiteDifference :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℤ) (chirality : Bool) (q r : ℝ × ℝ),
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm q →
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm r →
      ‖referenceDensityShellProfilePropagator h chirality q -
        referenceDensityShellProfilePropagator h chirality r‖ ≤
        C * (2 : ℝ) ^ (-2 * h) * momentumNorm (q - r) := by
  obtain ⟨K, hK⟩ := honeycombShellCutoff_global_lipschitz
  refine ⟨48 * (K : ℝ) + 256, by positivity, ?_⟩
  intro h chirality q r hq hr
  let s : ℝ := (2 : ℝ) ^ (-h)
  have hs : 0 < s := zpow_pos (by norm_num) _
  have ht : (2 : ℝ) ^ (-(h - 1)) = 2 * s := by
    dsimp [s]
    have he : -(h - 1) = -h + 1 := by omega
    rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  have hbase : (2 : ℝ) ^ (h - 4) = (16 * s)⁻¹ := by
    have hmul : (2 : ℝ) ^ (h - 4) * s = (1 / 16 : ℝ) := by
      dsimp [s]
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have he : h - 4 + -h = -4 := by omega
      rw [he]
      norm_num
    have hsne : s ≠ 0 := ne_of_gt hs
    field_simp
    nlinarith [hmul]
  have hscaled (t : ℝ) (ht0 : 0 ≤ t) :
      ‖t • q - t • r‖ ≤ t * momentumNorm (q - r) := by
    calc
      ‖t • q - t • r‖ = ‖t • (q - r)‖ := by rw [← smul_sub]
      _ = t * ‖q - r‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      _ ≤ t * momentumNorm (q - r) :=
        mul_le_mul_of_nonneg_left (referenceDensityProductNorm_le_momentumNorm _)
          ht0
  have hnumDiff :
      |referenceDensityShellProfileCutoff h q - referenceDensityShellProfileCutoff h r| ≤
        3 * (K : ℝ) * s * momentumNorm (q - r) := by
    have hfirst :
        |honeycombShellCutoff (s • q) - honeycombShellCutoff (s • r)| ≤
          (K : ℝ) * s * momentumNorm (q - r) := by
      have h := hK (s • q) (s • r)
      have hd := hscaled s hs.le
      simpa [Real.norm_eq_abs, mul_assoc] using
        (le_trans h (mul_le_mul_of_nonneg_left hd K.2))
    have hsecond :
        |honeycombShellCutoff ((2 * s) • q) - honeycombShellCutoff ((2 * s) • r)| ≤
          (K : ℝ) * (2 * s) * momentumNorm (q - r) := by
      have h := hK ((2 * s) • q) ((2 * s) • r)
      have hd := hscaled (2 * s) (by positivity)
      simpa [Real.norm_eq_abs, mul_assoc] using
        (le_trans h (mul_le_mul_of_nonneg_left hd K.2))
    rw [referenceDensityShellProfileCutoff, referenceDensityShellProfileCutoff, ht]
    calc
      |(honeycombShellCutoff (s • q) - honeycombShellCutoff ((2 * s) • q)) -
          (honeycombShellCutoff (s • r) - honeycombShellCutoff ((2 * s) • r))| =
        |(honeycombShellCutoff (s • q) - honeycombShellCutoff (s • r)) -
          (honeycombShellCutoff ((2 * s) • q) - honeycombShellCutoff ((2 * s) • r))| := by
            congr 1 <;> ring
      _ ≤ |honeycombShellCutoff (s • q) - honeycombShellCutoff (s • r)| +
          |honeycombShellCutoff ((2 * s) • q) - honeycombShellCutoff ((2 * s) • r)| :=
            abs_sub _ _
      _ ≤ (K : ℝ) * s * momentumNorm (q - r) +
          (K : ℝ) * (2 * s) * momentumNorm (q - r) := add_le_add hfirst hsecond
      _ = 3 * (K : ℝ) * s * momentumNorm (q - r) := by ring
  let x := referenceDensityShellDispersion chirality q
  let y := referenceDensityShellDispersion chirality r
  let a : ℂ := referenceDensityShellProfileCutoff h q
  let b : ℂ := referenceDensityShellProfileCutoff h r
  have hxnorm : 0 < ‖x‖ := by
    rw [show x = referenceDensityShellDispersion chirality q by rfl,
      referenceDensityShellDispersion_norm_aux]
    exact lt_of_lt_of_le (zpow_pos (by norm_num) _) hq
  have hynorm : 0 < ‖y‖ := by
    rw [show y = referenceDensityShellDispersion chirality r by rfl,
      referenceDensityShellDispersion_norm_aux]
    exact lt_of_lt_of_le (zpow_pos (by norm_num) _) hr
  have hx : x ≠ 0 := (norm_pos_iff).mp hxnorm
  have hy : y ≠ 0 := (norm_pos_iff).mp hynorm
  have hinvx : ‖x‖⁻¹ ≤ 16 * s := by
    apply (inv_le_comm₀ hxnorm (by positivity)).2
    have hq' : (16 * s)⁻¹ ≤ momentumNorm q := by rw [← hbase]; exact hq
    rw [show ‖x‖ = momentumNorm q by simp [x, referenceDensityShellDispersion_norm_aux]]
    exact hq'
  have hinvy : ‖y‖⁻¹ ≤ 16 * s := by
    apply (inv_le_comm₀ hynorm (by positivity)).2
    have hr' : (16 * s)⁻¹ ≤ momentumNorm r := by rw [← hbase]; exact hr
    rw [show ‖y‖ = momentumNorm r by simp [y, referenceDensityShellDispersion_norm_aux]]
    exact hr'
  have hnum : ‖a - b‖ ≤ 3 * (K : ℝ) * s * momentumNorm (q - r) := by
    calc
      ‖a - b‖ = |referenceDensityShellProfileCutoff h q -
          referenceDensityShellProfileCutoff h r| := by
            rw [show a - b =
              ((referenceDensityShellProfileCutoff h q -
                referenceDensityShellProfileCutoff h r : ℝ) : ℂ) by simp [a, b]]
            simpa [Real.norm_eq_abs] using
              (Complex.norm_real
                (referenceDensityShellProfileCutoff h q -
                  referenceDensityShellProfileCutoff h r))
      _ ≤ _ := hnumDiff
  have hb : ‖b‖ ≤ 1 := by
    simpa [b, Complex.norm_real, Real.norm_eq_abs] using
      referenceDensityShellProfileCutoff_abs_le_one h r
  have hdyx : ‖y - x‖ = momentumNorm (q - r) := by
    rw [show y - x = referenceDensityShellDispersion chirality r -
      referenceDensityShellDispersion chirality q by rfl,
      referenceDensityShellDispersion_sub chirality r q,
      referenceDensityShellDispersion_norm_aux]
    have hqr : r - q = -(q - r) := by ext <;> ring_nf
    rw [hqr, referenceDensityMomentumNorm_neg]
  have hid : a / x - b / y = (a - b) / x + b * (y - x) / (x * y) := by
    field_simp [hx, hy]
    ring
  have hnorm :
      ‖a / x - b / y‖ ≤ ‖a - b‖ / ‖x‖ + ‖b‖ * ‖y - x‖ / (‖x‖ * ‖y‖) := by
    rw [hid]
    calc
      ‖(a - b) / x + b * (y - x) / (x * y)‖ ≤
          ‖(a - b) / x‖ + ‖b * (y - x) / (x * y)‖ := norm_add_le _ _
      _ = _ := by simp [norm_div, norm_mul]
  have hrecip : (‖x‖ * ‖y‖)⁻¹ ≤ (16 * s) * (16 * s) := by
    rw [mul_inv]
    exact mul_le_mul hinvx hinvy (inv_nonneg.mpr (le_of_lt hynorm)) (by positivity)
  have hcoeff : 0 ≤ 3 * (K : ℝ) * s * momentumNorm (q - r) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) K.2) hs.le)
      (momentumNorm_nonneg _)
  have hterm1 : ‖a - b‖ / ‖x‖ ≤
      (3 * (K : ℝ) * s * momentumNorm (q - r)) * (16 * s) := by
    rw [div_eq_mul_inv]
    calc
      ‖a - b‖ * ‖x‖⁻¹ ≤
          (3 * (K : ℝ) * s * momentumNorm (q - r)) * ‖x‖⁻¹ :=
            mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (le_of_lt hxnorm))
      _ ≤ (3 * (K : ℝ) * s * momentumNorm (q - r)) * (16 * s) :=
            mul_le_mul_of_nonneg_left hinvx hcoeff
  have hterm2 : ‖b‖ * ‖y - x‖ / (‖x‖ * ‖y‖) ≤
      momentumNorm (q - r) * ((16 * s) * (16 * s)) := by
    rw [div_eq_mul_inv]
    calc
      ‖b‖ * ‖y - x‖ * (‖x‖ * ‖y‖)⁻¹ ≤
          momentumNorm (q - r) * (‖x‖ * ‖y‖)⁻¹ := by
            have hbdy : ‖b‖ * ‖y - x‖ ≤ momentumNorm (q - r) := by
              rw [hdyx]
              exact mul_le_of_le_one_left (momentumNorm_nonneg _) hb
            exact mul_le_mul_of_nonneg_right hbdy (inv_nonneg.mpr (by positivity))
      _ ≤ momentumNorm (q - r) * ((16 * s) * (16 * s)) := by
            exact mul_le_mul_of_nonneg_left hrecip (momentumNorm_nonneg _)
  have hscale : s ^ 2 = (2 : ℝ) ^ (-2 * h) := by
    dsimp [s]
    calc
      ((2 : ℝ) ^ (-h)) ^ 2 = (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h) := by rw [pow_two]
      _ = (2 : ℝ) ^ (-h + -h) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      _ = (2 : ℝ) ^ (-2 * h) := by congr 1 <;> omega
  have hfinal : ‖a / x - b / y‖ ≤
      (48 * (K : ℝ) + 256) * (2 : ℝ) ^ (-2 * h) * momentumNorm (q - r) := by
    calc
      ‖a / x - b / y‖ ≤ ‖a - b‖ / ‖x‖ + ‖b‖ * ‖y - x‖ / (‖x‖ * ‖y‖) := hnorm
      _ ≤ (3 * (K : ℝ) * s * momentumNorm (q - r)) * (16 * s) +
            momentumNorm (q - r) * ((16 * s) * (16 * s)) := add_le_add hterm1 hterm2
      _ = (48 * (K : ℝ) + 256) * (2 : ℝ) ^ (-2 * h) * momentumNorm (q - r) := by
            rw [← hscale]
            ring
  simpa [referenceDensityShellProfilePropagator, x, y, a, b] using hfinal

/-- Every cumulative smooth shell cutoff is invariant under the torus quarter-turn. -/
theorem referenceDensityScaleCutoff_quarterTurn (L : ℝ) (h : ℤ) (k : ℤ × ℤ) :
    referenceDensityScaleCutoff L h (referenceDensityQuarterTurn k) =
      referenceDensityScaleCutoff L h k := by
  unfold referenceDensityScaleCutoff
  rw [referenceDensityShellMomentum_quarterTurn]
  apply honeycombShellCutoff_radial
  have hsmul :
      (2 : ℝ) ^ (-h) • referenceDensityTurnVector (referenceDensityShellMomentum L k) =
        referenceDensityTurnVector
          ((2 : ℝ) ^ (-h) • referenceDensityShellMomentum L k) := by
    ext <;> simp [referenceDensityTurnVector, Prod.smul_mk] <;> ring
  rw [hsmul]
  exact referenceDensityTurnVector_norm ((2 : ℝ) ^ (-h) • referenceDensityShellMomentum L k)

/-- Each shell cutoff is invariant under the torus quarter-turn. -/
theorem referenceDensityShellCutoff_quarterTurn (L : ℝ) (h : ℤ) (k : ℤ × ℤ) :
    referenceDensityShellCutoff L h (referenceDensityQuarterTurn k) =
      referenceDensityShellCutoff L h k := by
  simp [referenceDensityShellCutoff, referenceDensityScaleCutoff_quarterTurn]

/-- Chiral dispersion rotation on a real momentum vector. -/
theorem referenceDensityShellDispersion_quarterTurn (chirality : Bool) (q : ℝ × ℝ) :
    referenceDensityShellDispersion chirality (referenceDensityTurnVector q) =
      (if chirality then Complex.I else -Complex.I) *
        referenceDensityShellDispersion chirality q := by
  cases chirality <;>
    apply Complex.ext <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
      referenceDensityTurnVector] <;> ring

/-- The propagator denominator at any antiperiodic torus momentum is nonzero. -/
theorem referenceDensityShellDispersion_ne_zero (L : ℝ) (hL : 0 < L)
    (chirality : Bool) (k : ℤ × ℤ) :
    referenceDensityShellDispersion chirality (referenceDensityShellMomentum L k) ≠ 0 := by
  have heq : referenceDensityShellDispersion chirality (referenceDensityShellMomentum L k) =
      referenceDensityDiracDispersion chirality (referenceDensityTorusMomentum L k) := by
    apply Complex.ext <;>
      simp [referenceDensityShellDispersion, referenceDensityShellMomentum,
        referenceDensityTorusMomentum, referenceDensityModeCoordinate,
        referenceDensityDiracDispersion] <;> ring
  rw [heq]
  exact referenceDensityDiracDispersion_ne_zero L hL chirality k

/-- The chiral denominator has Euclidean modulus equal to the physical momentum radius. -/
theorem referenceDensityShellDispersion_norm (chirality : Bool) (q : ℝ × ℝ) :
    ‖referenceDensityShellDispersion chirality q‖ = momentumNorm q := by
  cases chirality <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
      momentumNorm, Complex.norm_def, Complex.normSq] <;> ring_nf

/-- A nonzero shell propagator is bounded by the inverse radius of its annulus. -/
theorem referenceDensityShellPropagator_norm_le (L : ℝ) (h : ℤ) (chirality : Bool)
    (k : ℤ × ℤ) (hk : referenceDensityShellCutoff L h k ≠ 0) :
    ‖referenceDensityShellPropagator L h chirality k‖ ≤ (2 : ℝ) ^ (-(h - 1)) := by
  rw [referenceDensityShellPropagator, Complex.norm_div, Complex.norm_real,
    referenceDensityShellDispersion_norm]
  have hsupport := referenceDensityShellCutoff_ne_zero_support L h k hk
  have hden : (2 : ℝ) ^ (h - 1) ≤
      momentumNorm (referenceDensityShellMomentum L k) := hsupport.1.le
  have hdenpos : 0 < (2 : ℝ) ^ (h - 1) := zpow_pos (by norm_num) _
  have hcut : |referenceDensityShellCutoff L h k| ≤ 1 :=
    referenceDensityShellCutoff_abs_le_one L h k
  have hdiv : |referenceDensityShellCutoff L h k| /
      momentumNorm (referenceDensityShellMomentum L k) ≤ 1 / (2 : ℝ) ^ (h - 1) :=
    div_le_div₀ (by norm_num) hcut hdenpos hden
  simpa [← zpow_neg] using hdiv

/-- A shell propagator is zero off its shell support, and has the annular inverse-radius bound
on the support. -/
theorem referenceDensityShellPropagator_norm_le_of_cutoff (L : ℝ) (hL : 0 < L)
    (h : ℤ) (chirality : Bool) (k : ℤ × ℤ) :
    ‖referenceDensityShellPropagator L h chirality k‖ ≤
      if referenceDensityShellCutoff L h k ≠ 0 then (2 : ℝ) ^ (-(h - 1)) else 0 := by
  by_cases hk : referenceDensityShellCutoff L h k ≠ 0
  · simpa [hk, Int.neg_sub] using
      referenceDensityShellPropagator_norm_le L h chirality k hk
  · have hcut : referenceDensityShellCutoff L h k = 0 := not_ne_iff.mp hk
    simp only [hk, ↓reduceIte]
    rw [referenceDensityShellPropagator, hcut]
    simp

/-- The shifted antiperiodic lattice modes in a physical momentum ball. -/
def referenceDensityShiftedLatticeBall (L R : ℝ) : Set (ℤ × ℤ) :=
  {k | momentumNorm (referenceDensityShellMomentum L k) ≤ R}

/-- Elementary box counting for the shifted lattice `(2π/L)(ℤ²+(1/2,1/2))`.
The bound is uniform at small radii because of the additive constant. -/
theorem referenceDensityShiftedLatticeBall_ncard_le (L R : ℝ) (hL : 1 ≤ L)
    (hR : 0 ≤ R) :
    (referenceDensityShiftedLatticeBall L R).Finite ∧
      ((referenceDensityShiftedLatticeBall L R).ncard : ℝ) ≤
        100 * ((L * R) ^ 2 + 1) := by
  let radius : ℝ := (L / (2 * Real.pi)) * R + 1 / 2
  let B : ℤ := Int.ceil radius
  let box : Set (ℤ × ℤ) := Set.Icc (-B) B ×ˢ Set.Icc (-B) B
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hcoefpos : 0 < L / (2 * Real.pi) := div_pos hLpos (by positivity)
  have hradius : 0 ≤ radius := by dsimp [radius]; positivity
  have hBreal : radius ≤ (B : ℝ) := by
    dsimp [B]
    exact Int.le_ceil radius
  have hBnonnegR : 0 ≤ (B : ℝ) := hradius.trans hBreal
  have hBnonneg : 0 ≤ B := by exact_mod_cast hBnonnegR
  have hboxFinite : box.Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hsubset : referenceDensityShiftedLatticeBall L R ⊆ box := by
    intro k hk
    have hcoord := referenceDensityModeCoordinate_eq_of_physicalMomentum L
      (ne_of_gt hLpos) k
    have hcoordNorm : momentumNorm (referenceDensityModeCoordinate k) =
        (L / (2 * Real.pi)) *
          momentumNorm (referenceDensityShellMomentum L k) := by
      rw [hcoord, referenceDensityShellMomentum_eq_physicalModeMomentum]
      change momentumNorm
        ((L / (2 * Real.pi)) * (referenceDensityPhysicalModeMomentum L k).1,
          (L / (2 * Real.pi)) * (referenceDensityPhysicalModeMomentum L k).2) = _
      exact momentumNorm_scale _ _ hcoefpos
    have hq1 : |(referenceDensityModeCoordinate k).1| ≤
        (L / (2 * Real.pi)) * R := by
      have hcomp : |(referenceDensityModeCoordinate k).1| ≤
          momentumNorm (referenceDensityModeCoordinate k) := by
        unfold momentumNorm
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (referenceDensityModeCoordinate k).2]
      calc
        |(referenceDensityModeCoordinate k).1| ≤
            momentumNorm (referenceDensityModeCoordinate k) := hcomp
        _ = (L / (2 * Real.pi)) *
            momentumNorm (referenceDensityShellMomentum L k) := hcoordNorm
        _ ≤ (L / (2 * Real.pi)) * R :=
            mul_le_mul_of_nonneg_left hk (le_of_lt hcoefpos)
    have hq2 : |(referenceDensityModeCoordinate k).2| ≤
        (L / (2 * Real.pi)) * R := by
      have hcomp : |(referenceDensityModeCoordinate k).2| ≤
          momentumNorm (referenceDensityModeCoordinate k) := by
        unfold momentumNorm
        rw [← Real.sqrt_sq_eq_abs]
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg (referenceDensityModeCoordinate k).1]
      calc
        |(referenceDensityModeCoordinate k).2| ≤
            momentumNorm (referenceDensityModeCoordinate k) := hcomp
        _ = (L / (2 * Real.pi)) *
            momentumNorm (referenceDensityShellMomentum L k) := hcoordNorm
        _ ≤ (L / (2 * Real.pi)) * R :=
            mul_le_mul_of_nonneg_left hk (le_of_lt hcoefpos)
    have hk1coord : (k.1 : ℝ) = (referenceDensityModeCoordinate k).1 - 1 / 2 := by
      simp [referenceDensityModeCoordinate]
    have hk2coord : (k.2 : ℝ) = (referenceDensityModeCoordinate k).2 - 1 / 2 := by
      simp [referenceDensityModeCoordinate]
    have hk1abs : |(k.1 : ℝ)| ≤ (B : ℝ) := by
      rw [hk1coord]
      calc
        |(referenceDensityModeCoordinate k).1 - 1 / 2|
            ≤ |(referenceDensityModeCoordinate k).1| + 1 / 2 := by
              simpa using abs_sub (referenceDensityModeCoordinate k).1 (1 / 2 : ℝ)
        _ ≤ radius := by dsimp [radius]; linarith [hq1]
        _ ≤ (B : ℝ) := hBreal
    have hk2abs : |(k.2 : ℝ)| ≤ (B : ℝ) := by
      rw [hk2coord]
      calc
        |(referenceDensityModeCoordinate k).2 - 1 / 2|
            ≤ |(referenceDensityModeCoordinate k).2| + 1 / 2 := by
              simpa using abs_sub (referenceDensityModeCoordinate k).2 (1 / 2 : ℝ)
        _ ≤ radius := by dsimp [radius]; linarith [hq2]
        _ ≤ (B : ℝ) := hBreal
    have hk1lo : -B ≤ k.1 := by exact_mod_cast (abs_le.mp hk1abs).1
    have hk1hi : k.1 ≤ B := by exact_mod_cast (abs_le.mp hk1abs).2
    have hk2lo : -B ≤ k.2 := by exact_mod_cast (abs_le.mp hk2abs).1
    have hk2hi : k.2 ≤ B := by exact_mod_cast (abs_le.mp hk2abs).2
    exact Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨hk1lo, hk1hi⟩,
      Set.mem_Icc.mpr ⟨hk2lo, hk2hi⟩⟩
  have hcount := Set.ncard_le_ncard hsubset hboxFinite
  have hinterval : (Set.Icc (-B) B).ncard = (2 * B + 1).toNat := by
    rw [Set.ncard_Icc, Int.card_Icc]
    congr 1
    omega
  have hboxCard : (box.ncard : ℝ) = (2 * (B : ℝ) + 1) ^ 2 := by
    rw [Set.ncard_prod, hinterval]
    have htoNat : (((2 * B + 1).toNat : ℕ) : ℝ) = 2 * (B : ℝ) + 1 := by
      have hnonneg : 0 ≤ 2 * B + 1 := by omega
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    simp only [Nat.cast_mul, htoNat]
    ring
  have hwidth : 2 * (B : ℝ) + 1 ≤ L * R + 4 := by
    have hceil := (Int.ceil_lt_add_one radius).le
    have hden : 6 ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hfrac : L / (2 * Real.pi) ≤ L / 6 :=
      div_le_div_of_nonneg_left hLpos.le (by norm_num) hden
    have hcoef : 2 * (L / (2 * Real.pi)) ≤ L := by
      nlinarith [hLpos, hfrac]
    have hprod : 2 * ((L / (2 * Real.pi)) * R) ≤ L * R := by
      calc
        2 * ((L / (2 * Real.pi)) * R) = (2 * (L / (2 * Real.pi))) * R := by ring
        _ ≤ L * R := mul_le_mul_of_nonneg_right hcoef hR
    dsimp [radius] at hceil ⊢
    nlinarith [hprod]
  have hLR : 0 ≤ L * R := mul_nonneg hLpos.le hR
  have hcardBound : (2 * (B : ℝ) + 1) ^ 2 ≤ 100 * ((L * R) ^ 2 + 1) := by
    have hwidth0 : 0 ≤ 2 * (B : ℝ) + 1 := by positivity
    have hupper0 : 0 ≤ L * R + 4 := by positivity
    have hsq : (2 * (B : ℝ) + 1) ^ 2 ≤ (L * R + 4) ^ 2 :=
      (sq_le_sq₀ hwidth0 hupper0).2 hwidth
    nlinarith [sq_nonneg (9 * (L * R) - 1), hLR, hsq]
  have hcountReal : ((referenceDensityShiftedLatticeBall L R).ncard : ℝ) ≤
      (box.ncard : ℝ) := by exact_mod_cast hcount
  rw [hboxCard] at hcountReal
  exact ⟨hboxFinite.subset hsubset, hcountReal.trans hcardBound⟩

/-- The number of retained modes where a translated shell is active is bounded by the shifted
lattice count in the enclosing ball. Translation by an integer periodic momentum is injective. -/
theorem referenceDensityShellActiveModes_card_le (L : ℝ) (hL : 1 ≤ L)
    (hLpos : 0 < L) (N : ℕ) (h : ℤ) (shift : ℤ × ℤ) :
    (Finset.univ.filter (fun k : ReferenceDensityRetainedMode L hLpos N =>
      referenceDensityShellCutoff L h (k.1 + shift) ≠ 0)).card ≤
      (referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))).ncard := by
  classical
  let active : Finset (ReferenceDensityRetainedMode L hLpos N) :=
    Finset.univ.filter (fun k => referenceDensityShellCutoff L h (k.1 + shift) ≠ 0)
  let ball : Set (ℤ × ℤ) := referenceDensityShiftedLatticeBall L ((2 : ℝ) ^ (h + 1))
  have hballData := referenceDensityShiftedLatticeBall_ncard_le L ((2 : ℝ) ^ (h + 1))
    hL (by positivity)
  let shifted : Finset (ℤ × ℤ) := active.image (fun k => k.1 + shift)
  have hinj : Set.InjOn (fun k : ReferenceDensityRetainedMode L hLpos N => k.1 + shift)
      active := by
    intro a ha b hb hab
    change a.1 + shift = b.1 + shift at hab
    apply Subtype.ext
    exact add_right_cancel hab
  have hcard : shifted.card = active.card := Finset.card_image_iff.mpr hinj
  have hsubset : shifted ⊆ hballData.1.toFinset := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    have hactive := (Finset.mem_filter.mp hk).2
    have hsupport := referenceDensityShellCutoff_ne_zero_support L h (k.1 + shift) hactive
    apply hballData.1.mem_toFinset.mpr
    exact hsupport.2.le
  calc
    active.card = shifted.card := hcard.symm
    _ ≤ hballData.1.toFinset.card := Finset.card_le_card hsubset
    _ = ball.ncard := by
      rw [← Set.ncard_eq_toFinset_card ball hballData.1]

private theorem referenceDensityHalfShift_abs_ge_half (m : ℤ) :
    (1 / 2 : ℝ) ≤ |(m : ℝ) + 1 / 2| := by
  by_cases hm : m ≤ -1
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hm' : 0 ≤ m := by omega
    have hm'' : (0 : ℝ) ≤ m := by exact_mod_cast hm'
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- Every antiperiodic physical momentum stays at least one inverse torus length from zero. -/
theorem referenceDensityShellMomentum_norm_lower (L : ℝ) (hL : 0 < L) (k : ℤ × ℤ) :
    1 / L ≤ momentumNorm (referenceDensityShellMomentum L k) := by
  have hcoord : (1 / 2 : ℝ) ≤ |(referenceDensityModeCoordinate k).1| := by
    simpa [referenceDensityModeCoordinate] using referenceDensityHalfShift_abs_ge_half k.1
  have hscale : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
  have hcomponent : |(referenceDensityShellMomentum L k).1| ≤
      momentumNorm (referenceDensityShellMomentum L k) := by
    unfold momentumNorm
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (referenceDensityShellMomentum L k).2]
  have hphysical : |(referenceDensityShellMomentum L k).1| =
      (2 * Real.pi / L) * |(referenceDensityModeCoordinate k).1| := by
    rw [referenceDensityShellMomentum_eq_physicalModeMomentum]
    simp [referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate,
      Prod.smul_mk, abs_mul, abs_of_pos hscale]
  calc
    1 / L ≤ Real.pi / L := div_le_div_of_nonneg_right
      (by linarith [Real.pi_gt_three]) hL.le
    _ = (2 * Real.pi / L) * (1 / 2) := by ring
    _ ≤ (2 * Real.pi / L) * |(referenceDensityModeCoordinate k).1| :=
      mul_le_mul_of_nonneg_left hcoord hscale.le
    _ = |(referenceDensityShellMomentum L k).1| := hphysical.symm
    _ ≤ momentumNorm (referenceDensityShellMomentum L k) := hcomponent

/-- Any active shell scale lies above the antiperiodic infrared scale. -/
theorem referenceDensityShellCutoff_ne_zero_scale_lower (L : ℝ) (hL : 0 < L)
    (h : ℤ) (k : ℤ × ℤ) (hk : referenceDensityShellCutoff L h k ≠ 0) :
    (1 / 2 : ℝ) < L * (2 : ℝ) ^ h := by
  have hsupport := referenceDensityShellCutoff_ne_zero_support L h k hk
  have hmode := referenceDensityShellMomentum_norm_lower L hL k
  have hpow : (2 : ℝ) ^ (h + 1) = 2 * (2 : ℝ) ^ h := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp
    ring
  have hineq : 1 / L < (2 : ℝ) ^ (h + 1) := by linarith
  have hmul := (div_lt_iff₀ hL).mp hineq
  rw [hpow] at hmul
  nlinarith [hL]

/-- A shell propagator changes by its chiral quarter-turn phase. -/
theorem referenceDensityShellPropagator_quarterTurn (L : ℝ) (hL : 0 < L)
    (h : ℤ) (chirality : Bool) (k : ℤ × ℤ) :
    referenceDensityShellPropagator L h chirality (referenceDensityQuarterTurn k) =
      -(if chirality then Complex.I else -Complex.I) *
        referenceDensityShellPropagator L h chirality k := by
  rw [referenceDensityShellPropagator, referenceDensityShellPropagator,
    referenceDensityShellCutoff_quarterTurn, referenceDensityShellMomentum_quarterTurn,
    referenceDensityShellDispersion_quarterTurn]
  have hD := referenceDensityShellDispersion_ne_zero L hL chirality k
  let phase : ℂ := if chirality then Complex.I else -Complex.I
  have hphase : phase ^ 2 = -1 := by
    cases chirality <;> simp [phase, Complex.I_sq]
  have hphase0 : phase ≠ 0 := by
    cases chirality <;> simp [phase]
  change (referenceDensityShellCutoff L h k : ℂ) /
      (phase * referenceDensityShellDispersion chirality
        (referenceDensityShellMomentum L k)) =
    -phase * ((referenceDensityShellCutoff L h k : ℂ) /
      referenceDensityShellDispersion chirality (referenceDensityShellMomentum L k))
  field_simp [hD, hphase0]
  rw [hphase]
  ring

/-- A finite shell-pair bubble at periodic momentum `p`, summed over the retained torus modes.
The cutoff index `N` is a finite support carrier; the summand itself is the pair of source-scale
shell propagators. -/
noncomputable def referenceDensityFiniteShellPairBubble (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ) : ℂ :=
  ((L : ℂ) ^ 2)⁻¹ *
    ∑ k : ReferenceDensityRetainedMode L hL N,
      referenceDensityShellPropagator L h chirality (k.1 + p) *
        referenceDensityShellPropagator L h' chirality k.1

/-- Each single shell-pair bubble vanishes at zero momentum by quarter-turn antisymmetry. -/
theorem referenceDensityFiniteShellPairBubble_zero (L : ℝ) (hL : 0 < L)
    (N : ℕ) (h h' : ℤ) (chirality : Bool) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality (0, 0) = 0 := by
  unfold referenceDensityFiniteShellPairBubble
  have hrot := Equiv.sum_comp (referenceDensityRetainedQuarterTurn L hL N)
    (fun k : ReferenceDensityRetainedMode L hL N =>
      referenceDensityShellPropagator L h chirality k.1 *
        referenceDensityShellPropagator L h' chirality k.1)
  have hsumrot :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityShellPropagator L h chirality
            (referenceDensityQuarterTurn k.1) *
          referenceDensityShellPropagator L h' chirality
            (referenceDensityQuarterTurn k.1)) =
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityShellPropagator L h chirality k.1 *
          referenceDensityShellPropagator L h' chirality k.1 := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          (fun j : ReferenceDensityRetainedMode L hL N =>
            referenceDensityShellPropagator L h chirality j.1 *
              referenceDensityShellPropagator L h' chirality j.1)
            (referenceDensityRetainedQuarterTurn L hL N k) := by
              apply Fintype.sum_congr
              intro k
              rfl
      _ = _ := hrot
  have hnegative :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityShellPropagator L h chirality k.1 *
          referenceDensityShellPropagator L h' chirality k.1) =
      -(∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityShellPropagator L h chirality k.1 *
          referenceDensityShellPropagator L h' chirality k.1) := by
    calc
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityShellPropagator L h chirality
              (referenceDensityQuarterTurn k.1) *
            referenceDensityShellPropagator L h' chirality
              (referenceDensityQuarterTurn k.1) := hsumrot.symm
      _ = ∑ k : ReferenceDensityRetainedMode L hL N,
          -(referenceDensityShellPropagator L h chirality k.1 *
            referenceDensityShellPropagator L h' chirality k.1) := by
          apply Fintype.sum_congr
          intro k
          rw [referenceDensityShellPropagator_quarterTurn L hL h chirality,
            referenceDensityShellPropagator_quarterTurn L hL h' chirality]
          cases chirality with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, neg_neg]
              calc
                (Complex.I * referenceDensityShellPropagator L h false k.1) *
                    (Complex.I * referenceDensityShellPropagator L h' false k.1) =
                    Complex.I ^ 2 * (referenceDensityShellPropagator L h false k.1 *
                      referenceDensityShellPropagator L h' false k.1) := by ring
                _ = -(referenceDensityShellPropagator L h false k.1 *
                    referenceDensityShellPropagator L h' false k.1) := by
                      rw [Complex.I_sq]
                      ring
          | true =>
              simp only [↓reduceIte]
              calc
                (-Complex.I * referenceDensityShellPropagator L h true k.1) *
                    (-Complex.I * referenceDensityShellPropagator L h' true k.1) =
                    Complex.I ^ 2 * (referenceDensityShellPropagator L h true k.1 *
                      referenceDensityShellPropagator L h' true k.1) := by ring
                _ = -(referenceDensityShellPropagator L h true k.1 *
                    referenceDensityShellPropagator L h' true k.1) := by
                      rw [Complex.I_sq]
                      ring
      _ = _ := by rw [Finset.sum_neg_distrib]
  have hzero :
      (∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityShellPropagator L h chirality k.1 *
          referenceDensityShellPropagator L h' chirality k.1) = 0 := by
    have htwice := congrArg (fun z : ℂ => z +
      ∑ k : ReferenceDensityRetainedMode L hL N,
        referenceDensityShellPropagator L h chirality k.1 *
          referenceDensityShellPropagator L h' chirality k.1) hnegative
    have h2 : (2 : ℂ) *
        (∑ k : ReferenceDensityRetainedMode L hL N,
          referenceDensityShellPropagator L h chirality k.1 *
            referenceDensityShellPropagator L h' chirality k.1) = 0 := by
      linear_combination htwice
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hp : ∀ k : ReferenceDensityRetainedMode L hL N, k.1 + (0, 0) = k.1 := by
    intro k
    ext <;> simp
  simp_rw [hp]
  rw [hzero]
  simp

/-- Uniform shell-pair bound obtained by counting the modes in the smaller annulus. -/
theorem referenceDensityFiniteShellPairBubble_norm_le (L : ℝ) (hL : 1 ≤ L)
    (hLpos : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) :
    ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
      3200 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
  classical
  let active : Finset (ReferenceDensityRetainedMode L hLpos N) :=
    (Finset.univ.filter (fun k =>
      referenceDensityShellCutoff L h (k.1 + p) ≠ 0)) ∩
    (Finset.univ.filter (fun k => referenceDensityShellCutoff L h' k.1 ≠ 0))
  let scaleBound : ℝ := (2 : ℝ) ^ (-(h - 1)) * (2 : ℝ) ^ (-(h' - 1))
  have hscaleBound : 0 ≤ scaleBound := by
    dsimp [scaleBound]
    positivity
  have hsum :
      ‖∑ k : ReferenceDensityRetainedMode L hLpos N,
          referenceDensityShellPropagator L h chirality (k.1 + p) *
            referenceDensityShellPropagator L h' chirality k.1‖ ≤
        (active.card : ℝ) * scaleBound := by
    calc
      _ ≤ ∑ k : ReferenceDensityRetainedMode L hLpos N,
          ‖referenceDensityShellPropagator L h chirality (k.1 + p) *
            referenceDensityShellPropagator L h' chirality k.1‖ := norm_sum_le _ _
      _ ≤ ∑ k : ReferenceDensityRetainedMode L hLpos N,
          if k ∈ active then scaleBound else 0 := by
            apply Finset.sum_le_sum
            intro k hk
            by_cases ha : k ∈ active
            · have hactive := Finset.mem_inter.mp ha
              have hfirstActive := (Finset.mem_filter.mp hactive.1).2
              have hsecondActive := (Finset.mem_filter.mp hactive.2).2
              rw [if_pos ha]
              have hfirst := referenceDensityShellPropagator_norm_le
                L h chirality (k.1 + p) hfirstActive
              have hsecond := referenceDensityShellPropagator_norm_le
                L h' chirality k.1 hsecondActive
              rw [norm_mul]
              change ‖referenceDensityShellPropagator L h chirality (k.1 + p)‖ *
                ‖referenceDensityShellPropagator L h' chirality k.1‖ ≤ scaleBound
              dsimp [scaleBound]
              exact mul_le_mul hfirst hsecond (norm_nonneg _) (by positivity)
            · have hnot' : ¬ (referenceDensityShellCutoff L h (k.1 + p) ≠ 0 ∧
                  referenceDensityShellCutoff L h' k.1 ≠ 0) := by
                intro hhmem
                exact ha (Finset.mem_inter.mpr ⟨
                  Finset.mem_filter.mpr ⟨Finset.mem_univ k, hhmem.1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ k, hhmem.2⟩⟩)
              rw [if_neg ha]
              rcases not_and_or.mp hnot' with hfirst | hsecond
              · have hz : referenceDensityShellCutoff L h (k.1 + p) = 0 :=
                  not_ne_iff.mp hfirst
                have hzprop : referenceDensityShellPropagator L h chirality (k.1 + p) = 0 := by
                  simp [referenceDensityShellPropagator, hz]
                rw [hzprop]
                simp
              · have hz : referenceDensityShellCutoff L h' k.1 = 0 :=
                  not_ne_iff.mp hsecond
                have hzprop : referenceDensityShellPropagator L h' chirality k.1 = 0 := by
                  simp [referenceDensityShellPropagator, hz]
                rw [hzprop]
                simp
      _ = (active.card : ℝ) * scaleBound := by
            change (∑ k ∈ Finset.univ, if k ∈ active then scaleBound else 0) = _
            rw [← Finset.sum_filter]
            simp [scaleBound]
  have hactiveCount :
      (active.card : ℝ) ≤
        100 * ((L * (2 : ℝ) ^ (min h h' + 1)) ^ 2 + 1) := by
    have hcardNat : active.card ≤
        (referenceDensityShiftedLatticeBall L
          ((2 : ℝ) ^ (min h h' + 1))).ncard := by
      by_cases horder : h ≤ h'
      · have hsub : active ⊆ Finset.univ.filter (fun k :
            ReferenceDensityRetainedMode L hLpos N =>
              referenceDensityShellCutoff L h (k.1 + p) ≠ 0) := by
          intro k hk
          change k ∈ (Finset.univ.filter (fun k : ReferenceDensityRetainedMode L hLpos N =>
            referenceDensityShellCutoff L h (k.1 + p) ≠ 0)) ∩
            (Finset.univ.filter (fun k => referenceDensityShellCutoff L h' k.1 ≠ 0)) at hk
          exact (Finset.mem_inter.mp hk).1
        have hcount := referenceDensityShellActiveModes_card_le L hL hLpos N h p
        simpa [active, min_eq_left horder] using
          (Finset.card_le_card hsub).trans hcount
      · have horder' : h' ≤ h := le_of_not_ge horder
        have hsub : active ⊆ Finset.univ.filter (fun k :
            ReferenceDensityRetainedMode L hLpos N =>
              referenceDensityShellCutoff L h' k.1 ≠ 0) := by
          intro k hk
          change k ∈ (Finset.univ.filter (fun k : ReferenceDensityRetainedMode L hLpos N =>
            referenceDensityShellCutoff L h (k.1 + p) ≠ 0)) ∩
            (Finset.univ.filter (fun k => referenceDensityShellCutoff L h' k.1 ≠ 0)) at hk
          exact (Finset.mem_inter.mp hk).2
        have hcount := referenceDensityShellActiveModes_card_le
          L hL hLpos N h' (0, 0)
        have hcount' :
            (Finset.univ.filter (fun k : ReferenceDensityRetainedMode L hLpos N =>
              referenceDensityShellCutoff L h' k.1 ≠ 0)).card ≤
              (referenceDensityShiftedLatticeBall L
                ((2 : ℝ) ^ (h' + 1))).ncard := by
          have hp : ∀ k : ReferenceDensityRetainedMode L hLpos N,
              k.1 + (0, 0) = k.1 := by
            intro k
            ext <;> simp
          simp_rw [hp] at hcount
          exact hcount
        simpa [active, min_eq_right horder', Prod.mk.injEq] using
          (Finset.card_le_card hsub).trans hcount'
    have hball := referenceDensityShiftedLatticeBall_ncard_le L
      ((2 : ℝ) ^ (min h h' + 1)) hL (by positivity)
    have hcardReal : (active.card : ℝ) ≤
        ((referenceDensityShiftedLatticeBall L
          ((2 : ℝ) ^ (min h h' + 1))).ncard : ℝ) := by
      exact_mod_cast hcardNat
    exact hcardReal.trans hball.2
  have hfactor : ‖((L : ℂ) ^ 2)⁻¹‖ = L⁻¹ ^ 2 := by
    simp [norm_inv, norm_pow, Complex.norm_real, abs_of_pos hLpos]
  have hbound :
      ‖((L : ℂ) ^ 2)⁻¹‖ * ((active.card : ℝ) * scaleBound) ≤
        3200 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
    by_cases hempty : active = ∅
    · simp [hempty]
      positivity
    · have hne : active.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases hne with ⟨k, hk⟩
      have hscaleLower : (1 / 2 : ℝ) < L * (2 : ℝ) ^ min h h' := by
        change k ∈ (Finset.univ.filter (fun k : ReferenceDensityRetainedMode L hLpos N =>
          referenceDensityShellCutoff L h (k.1 + p) ≠ 0)) ∩
          (Finset.univ.filter (fun k => referenceDensityShellCutoff L h' k.1 ≠ 0)) at hk
        have hactive := Finset.mem_inter.mp hk
        by_cases horder : h ≤ h'
        · have hcut := (Finset.mem_filter.mp hactive.1).2
          simpa [min_eq_left horder] using
            referenceDensityShellCutoff_ne_zero_scale_lower L hLpos h (k.1 + p) hcut
        · have hcut := (Finset.mem_filter.mp hactive.2).2
          simpa [min_eq_right (le_of_not_ge horder)] using
            referenceDensityShellCutoff_ne_zero_scale_lower L hLpos h' k.1 hcut
      have hX : 0 < (2 : ℝ) ^ min h h' := zpow_pos (by norm_num) _
      have hY : 0 < L * (2 : ℝ) ^ min h h' := mul_pos hLpos hX
      have hYinv : (L * (2 : ℝ) ^ min h h')⁻¹ < 2 := by
        rw [inv_lt_iff_one_lt_mul₀ hY]
        nlinarith [hscaleLower]
      have hd : 0 < (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) :=
        zpow_pos (by norm_num) _
      have hdiffX :
          ((2 : ℝ) ^ min h h') ^ 2 * scaleBound =
            4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
        have hexp : 2 * min h h' - h - h' = -(Int.natAbs (h - h') : ℤ) := by
          by_cases horder : h ≤ h'
          · have hn : (Int.natAbs (h - h') : ℤ) = h' - h := by
              rw [Int.ofNat_natAbs_of_nonpos (by omega : h - h' ≤ 0)]
              omega
            rw [min_eq_left horder, hn]
            omega
          · have horder' : h' ≤ h := le_of_not_ge horder
            have hn : (Int.natAbs (h - h') : ℤ) = h - h' := by
              rw [Int.natAbs_of_nonneg (by omega : 0 ≤ h - h')]
            rw [min_eq_right horder', hn]
            omega
        have hprev (j : ℤ) :
            (2 : ℝ) ^ (-(j - 1)) = 2 * (2 : ℝ) ^ (-j) := by
          have he : -(j - 1) = -j + 1 := by omega
          rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          ring
        have hzpow (a b : ℤ) :
            (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
          (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) a b).symm
        calc
          ((2 : ℝ) ^ min h h') ^ 2 * scaleBound =
              4 * (2 : ℝ) ^ (2 * min h h' - h - h') := by
                dsimp [scaleBound]
                rw [hprev h, hprev h']
                calc
                  ((2 : ℝ) ^ min h h') ^ 2 *
                      (2 * (2 : ℝ) ^ (-h) * (2 * (2 : ℝ) ^ (-h'))) =
                      4 * ((2 : ℝ) ^ min h h') ^ 2 *
                        (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h') := by ring
                  _ = 4 * (2 : ℝ) ^ (2 * min h h' - h - h') := by
                    rw [pow_two]
                    calc
                      4 * ((2 : ℝ) ^ min h h' * (2 : ℝ) ^ min h h') *
                          (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h') =
                        4 * (((2 : ℝ) ^ min h h' * (2 : ℝ) ^ min h h') *
                          (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h')) := by ring
                      _ = 4 * ((2 : ℝ) ^ (min h h' + min h h') *
                          (2 : ℝ) ^ (-h) * (2 : ℝ) ^ (-h')) := by
                            rw [hzpow (min h h') (min h h')]
                      _ = 4 * ((2 : ℝ) ^ (min h h' + min h h' - h) *
                          (2 : ℝ) ^ (-h')) := by
                            rw [hzpow (min h h' + min h h') (-h)]
                            congr 2
                      _ = 4 * (2 : ℝ) ^ (2 * min h h' - h - h') := by
                            rw [hzpow (min h h' + min h h' - h) (-h')]
                            congr 2
                            omega
          _ = 4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by rw [hexp]
      have hminpow :
          (2 : ℝ) ^ (min h h' + 1) = 2 * (2 : ℝ) ^ min h h' := by
        rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        ring
      have hcount' : (active.card : ℝ) ≤
          100 * ((L * (2 * (2 : ℝ) ^ min h h')) ^ 2 + 1) := by
        simpa [hminpow] using hactiveCount
      rw [hfactor]
      have hLinv : L⁻¹ ^ 2 = (L ^ 2)⁻¹ := by ring
      rw [hLinv]
      have hcalc :
          (L ^ 2)⁻¹ * (100 * ((L * (2 * (2 : ℝ) ^ min h h')) ^ 2 + 1) * scaleBound) =
            1600 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) +
              100 * ((L * (2 : ℝ) ^ min h h')⁻¹) ^ 2 *
                (4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ))) := by
        field_simp [ne_of_gt hLpos]
        nlinarith [hdiffX]
      calc
        (L ^ 2)⁻¹ * ((active.card : ℝ) * scaleBound) ≤
            (L ^ 2)⁻¹ * (100 * ((L * (2 * (2 : ℝ) ^ min h h')) ^ 2 + 1) * scaleBound) := by
              have hnonneg : 0 ≤ (L ^ 2)⁻¹ * scaleBound := by positivity
              nlinarith [hcount']
        _ = 1600 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) +
              100 * ((L * (2 : ℝ) ^ min h h')⁻¹) ^ 2 *
                (4 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ))) := hcalc
        _ ≤ 3200 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ)) := by
              have hYinvSq : ((L * (2 : ℝ) ^ min h h')⁻¹) ^ 2 ≤ 4 := by
                have hInvPos : 0 < (L * (2 : ℝ) ^ min h h')⁻¹ := inv_pos.mpr hY
                nlinarith [sq_nonneg ((L * (2 : ℝ) ^ min h h')⁻¹)]
              have htail := mul_le_mul_of_nonneg_right hYinvSq
                (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd.le)
              nlinarith [htail]
  unfold referenceDensityFiniteShellPairBubble
  rw [norm_mul, hfactor]
  have hbound' := hbound
  rw [hfactor] at hbound'
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans hbound'

/-! ### Uniform per-shell bubble bound

```lean
theorem referenceDensityFiniteShellPairBubble_norm_le (L : ℝ) (hL : 1 ≤ L)
    (hLpos : 0 < L) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) :
    ‖referenceDensityFiniteShellPairBubble L hLpos N h h' chirality p‖ ≤
      3200 * (2 : ℝ) ^ (-(Int.natAbs (h - h') : ℤ))
```

- Torus size: `L ≥ 1` and `hLpos` makes the antiperiodic finite carrier well-formed.
- UV cutoff, shell scales, chirality, and external momentum: `N`, `h`, `h'`, `chirality`, and
  `p` are the arguments of the source-scale bubble.
- Conclusion: the shell-pair bubble is bounded by a universal constant times the dyadic decay
  in the shell separation. The proof counts the smaller annulus and uses the infrared gap for
  the additive term in the shifted-lattice count.
 -/

/-! ### High-scale shell finite difference

```lean
theorem referenceDensityShellProfilePropagator_finiteDifference :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℤ) (chirality : Bool) (q r : ℝ × ℝ),
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm q →
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm r →
      ‖referenceDensityShellProfilePropagator h chirality q -
        referenceDensityShellProfilePropagator h chirality r‖ ≤
        C * (2 : ℝ) ^ (-2 * h) * momentumNorm (q - r)
```

- Shell scale: `h` sets the annular radius `2^h` and the cutoff profile `u_h(q) = 2^-h u(2^-h q)`.
- Chirality: `chirality` selects the linear Dirac denominator.
- Momentum region: `q` and `r` lie outside the inner radius `2^(h-4)`; the estimate is
  used in the separated high-scale case where the external shift is smaller than that radius.
- Conclusion: the finite difference costs two inverse powers of the shell scale, uniformly in
  `h`, as required for the ultraviolet tail.
 -/

/-! ### Shell-pair zero-momentum cancellation

```lean
theorem referenceDensityFiniteShellPairBubble_zero (L : ℝ) (hL : 0 < L)
    (N : ℕ) (h h' : ℤ) (chirality : Bool) :
    referenceDensityFiniteShellPairBubble L hL N h h' chirality (0, 0) = 0
```

- Torus: `L > 0`, with finite retained antiperiodic modes at cutoff `N`.
- Shell scales: `h` and `h'` select the two factors of the shell-pair bubble.
- Chirality: `chirality` selects the chiral Dirac denominator.
- Momentum: the periodic external momentum is zero.
- Conclusion: the finite shell-pair bubble vanishes, by the quarter-turn which preserves both
  smooth radial shell cutoffs and reverses the product of the two propagators.
- This proves the zero-momentum cancellation. It is not the uniform
  per-shell bound or the mixed lower-cutoff estimate.
 -/

/-! ### Supporting statement — shifted lattice count

```lean
theorem referenceDensityShiftedLatticeBall_ncard_le (L R : ℝ) (hL : 1 ≤ L)
    (hR : 0 ≤ R) :
    (referenceDensityShiftedLatticeBall L R).Finite ∧
      ((referenceDensityShiftedLatticeBall L R).ncard : ℝ) ≤
        100 * ((L * R) ^ 2 + 1)
```

- Carrier: the counted set is the physical shifted lattice `(2π/L)(ℤ²+(1/2,1/2))`.
- Radius: `R` is any nonnegative physical radius.
- Torus size: `hL` is the source range `L ≥ 1`.
- Conclusion: a coordinate box proves finiteness and the elementary quadratic count, including
  an additive constant when the ball is smaller than the lattice spacing.
 -/

end TiltedIsing.Impl.RG
