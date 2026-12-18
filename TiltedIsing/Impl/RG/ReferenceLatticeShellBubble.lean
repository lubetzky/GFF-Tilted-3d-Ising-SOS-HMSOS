-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTorusGreen
public import TiltedIsing.Impl.RG.ReferenceLatticeBubble
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- Each admissible smooth cutoff has a global Lipschitz constant. -/
theorem referenceLatticeProfile_global_lipschitz (χ : ReferenceLatticeProfile) :
    ∃ C : NNReal, ∀ q r : ℝ × ℝ,
      ‖χ.chi q - χ.chi r‖ ≤ C * ‖q - r‖ := by
  have hcompact : HasCompactSupport χ.chi := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 2)
    apply Function.support_subset_iff'.mpr
    intro q hq
    have hdist : 2 < dist q (0 : ℝ × ℝ) := by
      exact lt_of_not_ge (by simpa only [Metric.mem_closedBall] using hq)
    have hnorm : 2 < ‖q‖ := by simpa only [dist_zero_right] using hdist
    exact χ.chi_zero q (lt_of_lt_of_le hnorm (momentumProductNorm_le q)).le
  obtain ⟨C, hLip⟩ := χ.chi_contDiff.lipschitzWith_of_hasCompactSupport hcompact (by norm_num)
  refine ⟨C, ?_⟩
  intro q r
  simpa [dist_eq_norm, Real.dist_eq, sub_eq_add_neg] using hLip.dist_le_mul q r

/-- The scale-`h` shell cutoff has a finite difference bounded by its scaled gradient. -/
theorem referenceLatticeShellProfileCutoff_finiteDifference (χ : ReferenceLatticeProfile) (h : ℤ) (q r : ℝ × ℝ) :
    ∃ C : NNReal,
      |referenceLatticeShellProfileCutoff χ h q - referenceLatticeShellProfileCutoff χ h r| ≤
        3 * C * (2 : ℝ) ^ (-h) * momentumNorm (q - r) := by
  obtain ⟨C, hC⟩ := referenceLatticeProfile_global_lipschitz χ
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
        mul_le_mul_of_nonneg_left (momentumProductNorm_le _)
          ht0
  have hfirst :
      |χ.chi (s • q) - χ.chi (s • r)| ≤
        (C : ℝ) * s * momentumNorm (q - r) := by
    have h := hC (s • q) (s • r)
    have hd := hscaled s hs.le
    simpa [Real.norm_eq_abs, mul_assoc] using
      (le_trans h (mul_le_mul_of_nonneg_left hd C.2))
  have hsecond :
      |χ.chi ((2 * s) • q) - χ.chi ((2 * s) • r)| ≤
        (C : ℝ) * (2 * s) * momentumNorm (q - r) := by
    have h := hC ((2 * s) • q) ((2 * s) • r)
    have hd := hscaled (2 * s) (by positivity)
    simpa [Real.norm_eq_abs, mul_assoc] using
      (le_trans h (mul_le_mul_of_nonneg_left hd C.2))
  have hcut :
      |referenceLatticeShellProfileCutoff χ h q - referenceLatticeShellProfileCutoff χ h r| ≤
        3 * (C : ℝ) * s * momentumNorm (q - r) := by
    rw [referenceLatticeShellProfileCutoff, referenceLatticeShellProfileCutoff, ht]
    calc
      |(χ.chi (s • q) - χ.chi ((2 * s) • q)) -
          (χ.chi (s • r) - χ.chi ((2 * s) • r))| =
        |(χ.chi (s • q) - χ.chi (s • r)) -
          (χ.chi ((2 * s) • q) - χ.chi ((2 * s) • r))| := by
            congr 1 <;> ring
      _ ≤ |χ.chi (s • q) - χ.chi (s • r)| +
          |χ.chi ((2 * s) • q) - χ.chi ((2 * s) • r)| :=
            abs_sub _ _
      _ ≤ (C : ℝ) * s * momentumNorm (q - r) +
          (C : ℝ) * (2 * s) * momentumNorm (q - r) := add_le_add hfirst hsecond
      _ = 3 * (C : ℝ) * s * momentumNorm (q - r) := by ring
  exact ⟨C, by simpa [s, mul_assoc, mul_left_comm, mul_comm] using hcut⟩

private theorem referenceDensityMomentumNorm_neg (q : ℝ × ℝ) :
    momentumNorm (-q) = momentumNorm q := by
  simp [momentumNorm]

/-- The shell cutoff is bounded by one in absolute value. -/
private theorem referenceLatticeShellProfileCutoff_abs_le_one (χ : ReferenceLatticeProfile) (h : ℤ) (q : ℝ × ℝ) :
    |referenceLatticeShellProfileCutoff χ h q| ≤ 1 := by
  have h₁ := χ.chi_mem_unitInterval ((2 : ℝ) ^ (-h) • q)
  have h₂ := χ.chi_mem_unitInterval ((2 : ℝ) ^ (-(h - 1)) • q)
  rw [abs_le]
  constructor <;> dsimp [referenceLatticeShellProfileCutoff] <;> linarith

/-- The chiral shell dispersion is linear in physical momentum. -/
private theorem referenceDensityShellDispersion_sub (chirality : Bool) (q r : ℝ × ℝ) :
    referenceDensityShellDispersion chirality q - referenceDensityShellDispersion chirality r =
      referenceDensityShellDispersion chirality (q - r) := by
  cases chirality <;>
    apply Complex.ext <;>
    simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;> ring

/-- A high-scale finite difference of the shell propagator costs two inverse powers of its
dyadic scale. This is the ultraviolet gain used in the third case of the three-case shell-pair estimate. -/
theorem referenceLatticeShellProfilePropagator_finiteDifference (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℤ) (chirality : Bool) (q r : ℝ × ℝ),
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm q →
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm r →
      ‖referenceLatticeShellProfilePropagator χ h chirality q -
        referenceLatticeShellProfilePropagator χ h chirality r‖ ≤
        C * (2 : ℝ) ^ (-2 * h) * momentumNorm (q - r) := by
  obtain ⟨K, hK⟩ := referenceLatticeProfile_global_lipschitz χ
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
        mul_le_mul_of_nonneg_left (momentumProductNorm_le _)
          ht0
  have hnumDiff :
      |referenceLatticeShellProfileCutoff χ h q - referenceLatticeShellProfileCutoff χ h r| ≤
        3 * (K : ℝ) * s * momentumNorm (q - r) := by
    have hfirst :
        |χ.chi (s • q) - χ.chi (s • r)| ≤
          (K : ℝ) * s * momentumNorm (q - r) := by
      have h := hK (s • q) (s • r)
      have hd := hscaled s hs.le
      simpa [Real.norm_eq_abs, mul_assoc] using
        (le_trans h (mul_le_mul_of_nonneg_left hd K.2))
    have hsecond :
        |χ.chi ((2 * s) • q) - χ.chi ((2 * s) • r)| ≤
          (K : ℝ) * (2 * s) * momentumNorm (q - r) := by
      have h := hK ((2 * s) • q) ((2 * s) • r)
      have hd := hscaled (2 * s) (by positivity)
      simpa [Real.norm_eq_abs, mul_assoc] using
        (le_trans h (mul_le_mul_of_nonneg_left hd K.2))
    rw [referenceLatticeShellProfileCutoff, referenceLatticeShellProfileCutoff, ht]
    calc
      |(χ.chi (s • q) - χ.chi ((2 * s) • q)) -
          (χ.chi (s • r) - χ.chi ((2 * s) • r))| =
        |(χ.chi (s • q) - χ.chi (s • r)) -
          (χ.chi ((2 * s) • q) - χ.chi ((2 * s) • r))| := by
            congr 1 <;> ring
      _ ≤ |χ.chi (s • q) - χ.chi (s • r)| +
          |χ.chi ((2 * s) • q) - χ.chi ((2 * s) • r)| :=
            abs_sub _ _
      _ ≤ (K : ℝ) * s * momentumNorm (q - r) +
          (K : ℝ) * (2 * s) * momentumNorm (q - r) := add_le_add hfirst hsecond
      _ = 3 * (K : ℝ) * s * momentumNorm (q - r) := by ring
  let x := referenceDensityShellDispersion chirality q
  let y := referenceDensityShellDispersion chirality r
  let a : ℂ := referenceLatticeShellProfileCutoff χ h q
  let b : ℂ := referenceLatticeShellProfileCutoff χ h r
  have hxnorm : 0 < ‖x‖ := by
    rw [show x = referenceDensityShellDispersion chirality q by rfl,
      referenceDensityShellDispersion_norm]
    exact lt_of_lt_of_le (zpow_pos (by norm_num) _) hq
  have hynorm : 0 < ‖y‖ := by
    rw [show y = referenceDensityShellDispersion chirality r by rfl,
      referenceDensityShellDispersion_norm]
    exact lt_of_lt_of_le (zpow_pos (by norm_num) _) hr
  have hx : x ≠ 0 := (norm_pos_iff).mp hxnorm
  have hy : y ≠ 0 := (norm_pos_iff).mp hynorm
  have hinvx : ‖x‖⁻¹ ≤ 16 * s := by
    apply (inv_le_comm₀ hxnorm (by positivity)).2
    have hq' : (16 * s)⁻¹ ≤ momentumNorm q := by rw [← hbase]; exact hq
    rw [show ‖x‖ = momentumNorm q by simp [x, referenceDensityShellDispersion_norm]]
    exact hq'
  have hinvy : ‖y‖⁻¹ ≤ 16 * s := by
    apply (inv_le_comm₀ hynorm (by positivity)).2
    have hr' : (16 * s)⁻¹ ≤ momentumNorm r := by rw [← hbase]; exact hr
    rw [show ‖y‖ = momentumNorm r by simp [y, referenceDensityShellDispersion_norm]]
    exact hr'
  have hnum : ‖a - b‖ ≤ 3 * (K : ℝ) * s * momentumNorm (q - r) := by
    calc
      ‖a - b‖ = |referenceLatticeShellProfileCutoff χ h q -
          referenceLatticeShellProfileCutoff χ h r| := by
            rw [show a - b =
              ((referenceLatticeShellProfileCutoff χ h q -
                referenceLatticeShellProfileCutoff χ h r : ℝ) : ℂ) by simp [a, b]]
            simpa [Real.norm_eq_abs] using
              (Complex.norm_real
                (referenceLatticeShellProfileCutoff χ h q -
                  referenceLatticeShellProfileCutoff χ h r))
      _ ≤ _ := hnumDiff
  have hb : ‖b‖ ≤ 1 := by
    simpa [b, Complex.norm_real, Real.norm_eq_abs] using
      referenceLatticeShellProfileCutoff_abs_le_one χ h r
  have hdyx : ‖y - x‖ = momentumNorm (q - r) := by
    rw [show y - x = referenceDensityShellDispersion chirality r -
      referenceDensityShellDispersion chirality q by rfl,
      referenceDensityShellDispersion_sub chirality r q,
      referenceDensityShellDispersion_norm]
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
  simpa [referenceLatticeShellProfilePropagator, x, y, a, b] using hfinal

/-! ### Supporting statement — high-scale shell finite difference

```lean
theorem referenceLatticeShellProfilePropagator_finiteDifference
    (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℤ) (chirality : Bool) (q r : ℝ × ℝ),
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm q →
      (2 : ℝ) ^ (h - 4) ≤ momentumNorm r →
      ‖referenceLatticeShellProfilePropagator χ h chirality q -
        referenceLatticeShellProfilePropagator χ h chirality r‖ ≤
        C * (2 : ℝ) ^ (-2 * h) * momentumNorm (q - r)
```

* `χ` is the fixed admissible radial profile; `C` may depend on it.
* `h`, `chirality`, `q`, and `r` are arbitrary, with both momenta outside the stated inner radius.
* The finite difference has the two inverse powers of shell scale needed in the high-scale case.
-/

/-- A shell propagator is bounded by the inverse inner radius of its annulus. -/
theorem referenceLatticeShellPropagator_norm_le (χ : ReferenceLatticeProfile)
    (q : ℤ × ℤ → ℝ × ℝ) (h : ℤ) (chirality : Bool) (k : ℤ × ℤ) :
    ‖referenceLatticeShellPropagator χ q h chirality k‖ ≤ (2 : ℝ) ^ (-(h - 1)) := by
  by_cases hk : referenceLatticeShellCutoff χ q h k = 0
  · simp [referenceLatticeShellPropagator, hk, le_of_lt (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
  · rw [referenceLatticeShellPropagator, Complex.norm_div, Complex.norm_real,
      referenceDensityShellDispersion_norm]
    have hs := referenceLatticeShellCutoff_ne_zero_support χ q h k hk
    have hd : (2 : ℝ) ^ (h - 1) ≤ momentumNorm (q k) := hs.1.le
    have hp : 0 < (2 : ℝ) ^ (h - 1) := zpow_pos (by norm_num) _
    have hc := referenceLatticeShellCutoff_abs_le_one χ q h k
    have hb : |referenceLatticeShellCutoff χ q h k| / momentumNorm (q k) ≤
        1 / (2 : ℝ) ^ (h - 1) := div_le_div₀ (by norm_num) hc hp hd
    simpa [← zpow_neg] using hb

/-- A finite shell-pair bubble on the general period lattice, normalized by its area. -/
noncomputable def referenceLatticeFiniteShellPairBubble (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ) : ℂ :=
  (referenceLatticeVolume B : ℂ)⁻¹ *
    ∑ k : ReferenceLatticeRetainedMode χ B hB N,
      referenceLatticeTorusShellPropagator χ B h chirality (k.1 + p) *
        referenceLatticeTorusShellPropagator χ B h' chirality k.1

private theorem referenceLatticeMomentumNorm_sub_le (q r : ℝ × ℝ) :
    momentumNorm (q - r) ≤ momentumNorm q + momentumNorm r := by
  have hd : referenceDensityShellDispersion false (q - r) =
      referenceDensityShellDispersion false q - referenceDensityShellDispersion false r := by
    apply Complex.ext <;>
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion] <;> ring
  calc
    momentumNorm (q - r) = ‖referenceDensityShellDispersion false (q - r)‖ :=
      (referenceDensityShellDispersion_norm false _).symm
    _ = ‖referenceDensityShellDispersion false q - referenceDensityShellDispersion false r‖ := by rw [hd]
    _ ≤ ‖referenceDensityShellDispersion false q‖ + ‖referenceDensityShellDispersion false r‖ := norm_sub_le _ _
    _ = momentumNorm q + momentumNorm r := by simp [referenceDensityShellDispersion_norm]

/-- Two active translated shells force the transfer inside the sum of their outer radii. -/
theorem referenceLatticeShellPair_active_externalMomentum_le
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceLatticeTorusShellCutoff χ B h (k + p) ≠ 0)
    (hh' : referenceLatticeTorusShellCutoff χ B h' k ≠ 0) :
    momentumNorm (referenceLatticePeriodicMomentum B p) <
      (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) := by
  have hshift : referenceLatticeModeMomentum B (k + p) -
      referenceLatticeModeMomentum B k = referenceLatticePeriodicMomentum B p := by
    ext <;> simp [referenceLatticeModeMomentum, referenceLatticePeriodicMomentum,
      referenceLatticeMatrixApply, referenceDensityModeCoordinate] <;> ring
  have ha := referenceLatticeShellCutoff_ne_zero_support χ (referenceLatticeModeMomentum B) h (k + p) hh
  have hb := referenceLatticeShellCutoff_ne_zero_support χ (referenceLatticeModeMomentum B) h' k hh'
  calc
    momentumNorm (referenceLatticePeriodicMomentum B p) =
        momentumNorm (referenceLatticeModeMomentum B (k + p) - referenceLatticeModeMomentum B k) := by rw [hshift]
    _ ≤ momentumNorm (referenceLatticeModeMomentum B (k + p)) +
        momentumNorm (referenceLatticeModeMomentum B k) := referenceLatticeMomentumNorm_sub_le _ _
    _ < _ := add_lt_add ha.2 hb.2

/-- Shell-pair contributions vanish when the transfer exceeds both outer radii combined. -/
theorem referenceLatticeFiniteShellPairBubble_zero_of_largeMomentum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h h' : ℤ) (chirality : Bool) (p : ℤ × ℤ)
    (hp : (2 : ℝ) ^ (h + 1) + (2 : ℝ) ^ (h' + 1) ≤
      momentumNorm (referenceLatticePeriodicMomentum B p)) :
    referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p = 0 := by
  classical
  unfold referenceLatticeFiniteShellPairBubble
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro k hk
  by_cases ha : referenceLatticeTorusShellCutoff χ B h (k.1 + p) = 0
  · simp [referenceLatticeShellPropagator, ha]
  · by_cases hb : referenceLatticeTorusShellCutoff χ B h' k.1 = 0
    · simp [referenceLatticeShellPropagator, hb]
    · exact False.elim (not_lt_of_ge hp
        (referenceLatticeShellPair_active_externalMomentum_le χ B h h' k.1 p ha hb))

private theorem referenceLatticeMomentumNorm_add_le (q r : ℝ × ℝ) :
    momentumNorm (q + r) ≤ momentumNorm q + momentumNorm r := by
  have h := referenceLatticeMomentumNorm_sub_le q (-r)
  simpa [referenceDensityMomentumNorm_neg] using h

private theorem referenceLatticeShellMomentum_add_periodic
    (B : Matrix (Fin 2) (Fin 2) ℝ) (k p : ℤ × ℤ) :
    referenceLatticeModeMomentum B (k + p) =
      referenceLatticeModeMomentum B k + referenceLatticePeriodicMomentum B p := by
  ext <;> simp [referenceLatticeModeMomentum, referenceLatticePeriodicMomentum,
    referenceLatticeMatrixApply, referenceDensityModeCoordinate] <;> ring

/-- If two active shells differ by at least three scales, their external momentum is bounded
below by the larger shell scale. Thus separated shell pairs are not identically zero for an
arbitrary external momentum; they can contribute only in a bounded dyadic window around that
momentum. -/
theorem referenceLatticeShellPair_active_externalMomentum_ge_of_gap
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceLatticeTorusShellCutoff χ B h (k + p) ≠ 0)
    (hh' : referenceLatticeTorusShellCutoff χ B h' k ≠ 0)
    (hgap : h' + 3 ≤ h) :
    (2 : ℝ) ^ (h - 2) <
      momentumNorm (referenceLatticePeriodicMomentum B p) := by
  have hsupport := referenceLatticeShellCutoff_ne_zero_support χ (referenceLatticeModeMomentum B) h (k + p) hh
  have hsupport' := referenceLatticeShellCutoff_ne_zero_support χ (referenceLatticeModeMomentum B) h' k hh'
  have hscale : (2 : ℝ) ^ (h' + 1) ≤ (2 : ℝ) ^ (h - 2) := by
    exact zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hpow : (2 : ℝ) ^ (h - 1) = 2 * (2 : ℝ) ^ (h - 2) := by
    rw [show h - 1 = (h - 2) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hshift : referenceLatticeModeMomentum B (k + p) =
      referenceLatticeModeMomentum B k + referenceLatticePeriodicMomentum B p :=
    referenceLatticeShellMomentum_add_periodic B k p
  have htriangle := referenceLatticeMomentumNorm_add_le
    (referenceLatticeModeMomentum B k) (referenceLatticePeriodicMomentum B p)
  rw [← hshift] at htriangle
  have hsum :
      (2 : ℝ) ^ (h - 1) < momentumNorm (referenceLatticeModeMomentum B k) +
          momentumNorm (referenceLatticePeriodicMomentum B p) :=
    lt_of_lt_of_le hsupport.1 htriangle
  rw [hpow] at hsum
  linarith [hsupport'.2, hscale]

/-- If the unshifted shell is at least three scales above the translated shell, active supports
force the external momentum into the same dyadic window around the larger scale. -/
theorem referenceLatticeShellPair_active_externalMomentum_ge_of_reverseGap
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (h h' : ℤ) (k p : ℤ × ℤ)
    (hh : referenceLatticeTorusShellCutoff χ B h (k + p) ≠ 0)
    (hh' : referenceLatticeTorusShellCutoff χ B h' k ≠ 0)
    (hgap : h + 3 ≤ h') :
    (2 : ℝ) ^ (h' - 2) <
      momentumNorm (referenceLatticePeriodicMomentum B p) := by
  have hsupport := referenceLatticeShellCutoff_ne_zero_support χ (referenceLatticeModeMomentum B) h (k + p) hh
  have hsupport' := referenceLatticeShellCutoff_ne_zero_support χ (referenceLatticeModeMomentum B) h' k hh'
  have hscale : (2 : ℝ) ^ (h + 1) ≤ (2 : ℝ) ^ (h' - 2) := by
    exact zpow_le_zpow_right₀ (le_of_lt (by norm_num : (1 : ℝ) < 2)) (by omega)
  have hpow : (2 : ℝ) ^ (h' - 1) = 2 * (2 : ℝ) ^ (h' - 2) := by
    rw [show h' - 1 = (h' - 2) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  have hshift : referenceLatticeModeMomentum B (k + p) =
      referenceLatticeModeMomentum B k + referenceLatticePeriodicMomentum B p :=
    referenceLatticeShellMomentum_add_periodic B k p
  have htriangle := referenceLatticeMomentumNorm_sub_le
    (referenceLatticeModeMomentum B (k + p))
    (referenceLatticePeriodicMomentum B p)
  have hhigh : referenceLatticeModeMomentum B k =
      referenceLatticeModeMomentum B (k + p) -
        referenceLatticePeriodicMomentum B p := by
    rw [hshift]
    ext <;> simp
  rw [← hhigh] at htriangle
  have hsum : (2 : ℝ) ^ (h' - 1) <
      momentumNorm (referenceLatticeModeMomentum B (k + p)) +
        momentumNorm (referenceLatticePeriodicMomentum B p) :=
    lt_of_lt_of_le hsupport'.1 htriangle
  rw [hpow] at hsum
  linarith [hsupport.2, hscale]

/-- A shell pair separated by at least three scales has disjoint supports when the external
momentum lies below the larger shell's inner scale. This is the zero-support part of the
separated-shell case; at larger external momentum the pair is instead localized near that
momentum's dyadic scale. -/
theorem referenceLatticeFiniteShellPairBubble_zero_of_gap_smallMomentum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hgap : h' + 3 ≤ h)
    (hp : momentumNorm (referenceLatticePeriodicMomentum B p) ≤ (2 : ℝ) ^ (h - 2)) :
    referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p = 0 := by
  classical
  unfold referenceLatticeFiniteShellPairBubble
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hfirst : referenceLatticeTorusShellCutoff χ B h (k.1 + p) = 0
  · simp [referenceLatticeShellPropagator, hfirst]
  · by_cases hsecond : referenceLatticeTorusShellCutoff χ B h' k.1 = 0
    · simp [referenceLatticeShellPropagator, hsecond]
    · have hlarge := referenceLatticeShellPair_active_externalMomentum_ge_of_gap
        χ B h h' k.1 p hfirst hsecond hgap
      exact False.elim (not_lt_of_ge hp hlarge)

/-- Reverse ordering version of the separated-shell support exclusion. -/
theorem referenceLatticeFiniteShellPairBubble_zero_of_reverseGap_smallMomentum
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (h h' : ℤ) (chirality : Bool)
    (p : ℤ × ℤ) (hgap : h + 3 ≤ h')
    (hp : momentumNorm (referenceLatticePeriodicMomentum B p) ≤ (2 : ℝ) ^ (h' - 2)) :
    referenceLatticeFiniteShellPairBubble χ B hB N h h' chirality p = 0 := by
  classical
  unfold referenceLatticeFiniteShellPairBubble
  apply mul_eq_zero.mpr
  right
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hfirst : referenceLatticeTorusShellCutoff χ B h (k.1 + p) = 0
  · simp [referenceLatticeShellPropagator, hfirst]
  · by_cases hsecond : referenceLatticeTorusShellCutoff χ B h' k.1 = 0
    · simp [referenceLatticeShellPropagator, hsecond]
    · have hlarge := referenceLatticeShellPair_active_externalMomentum_ge_of_reverseGap
        χ B h h' k.1 p hfirst hsecond hgap
      exact False.elim (not_lt_of_ge hp hlarge)

/-! ### Supporting statements — general-lattice shell support

`referenceLatticeShellPair_active_externalMomentum_le` states that simultaneous activity
of shells `h` and `h'` at `k + p` and `k` forces the physical transfer radius below
`2^(h+1) + 2^(h'+1)`. The corresponding finite bubble therefore vanishes under the
opposite weak inequality, as stated by `referenceLatticeFiniteShellPairBubble_zero_of_largeMomentum`.

`referenceLatticeShellPair_active_externalMomentum_ge_of_gap` and its reverse-gap variant
state that if the shell indices differ by at least three, simultaneous activity forces the
transfer radius above `2^(max(h,h')-2)`. The two finite-bubble zero theorems apply these
support facts when the transfer lies at or below that radius. The shape matrix and profile
are arbitrary; no cancellation at zero transfer is asserted for overlapping shells.
-/

end TiltedIsing.Impl.RG
