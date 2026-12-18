-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCutoff
public import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarShell
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # Uniform planar decay at the transported Appendix C.3 upper shell -/

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private noncomputable def topProfile (t : NativeUVC3TopDilation) (q : ℝ × ℝ) : ℂ :=
  (GMT17Native.chartProfile ((t : ℝ) * momentumNorm q) -
    GMT17Native.chartProfile (momentumNorm q) : ℝ)

private theorem topProfile_zero_below (t : NativeUVC3TopDilation) (q : ℝ × ℝ)
    (hq : momentumNorm q ≤ 1) : topProfile t q = 0 := by
  have h := (mul_le_of_le_one_left (momentumNorm_nonneg q) t.property.2).trans hq
  simp [topProfile, GMT17Native.chartProfile.eq_one _ h, GMT17Native.chartProfile.eq_one _ hq]

private theorem topProfile_zero_above (t : NativeUVC3TopDilation) (q : ℝ × ℝ)
    (hq : 4 ≤ momentumNorm q) : topProfile t q = 0 := by
  have ht : (1 / 2 : ℝ) ≤ t := t.property.1
  have htq : 2 ≤ (t : ℝ) * momentumNorm q := by
    calc
      2 = (1 / 2 : ℝ) * 4 := by norm_num
      _ ≤ _ := mul_le_mul ht hq (by norm_num) (by linarith)
  simp [topProfile, GMT17Native.chartProfile.eq_zero _ htq,
    GMT17Native.chartProfile.eq_zero _ (by linarith : 2 ≤ momentumNorm q)]

private theorem topUnit_eq (t : NativeUVC3TopDilation) (chirality : Bool) (q : ℝ × ℝ) :
    nativeUVC3TopShellPropagator t 0 chirality q = topProfile t q / referenceDensityShellDispersion chirality q := by
  simp [nativeUVC3TopShellPropagator, topProfile]

private theorem topProfile_eq_cutoff_sub (t : NativeUVC3TopDilation) :
    topProfile t = fun q => (GMT17NativeShell.unitProfile ((t : ℝ) • q) : ℂ) -
      (GMT17NativeShell.unitProfile q : ℂ) := by
  funext q
  have ht : 0 < (t : ℝ) := (by norm_num : (0 : ℝ) < 1 / 2).trans_le t.property.1
  rw [topProfile, Complex.ofReal_sub, ← momentumNorm_scale q _ ht,
    GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg _),
    GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg q)]
  rfl

private theorem topProfile_gevrey_uniform :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : NativeUVC3TopDilation,
      ContDiff ℝ ∞ (topProfile t) ∧ ∀ n q, ‖iteratedFDeriv ℝ n (topProfile t) q‖ ≤
        A * B ^ n * (Nat.factorial n : ℝ)^2 := by
  let F : ℝ × ℝ → ℂ := fun q => (GMT17NativeShell.unitProfile q : ℂ)
  obtain ⟨hF, C, R, hC, hR, hj⟩ : IsGevreyTwo F :=
    isGevreyTwo_ofReal GMT17Native.unitProfile_gevrey
  refine ⟨2*C, R, by positivity, hR, fun t => ?_⟩
  let T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (t : ℝ) • ContinuousLinearMap.id ℝ _
  have hT₀ : 0 ≤ (t : ℝ) := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans t.property.1
  have hT : ‖T‖ ≤ 1 := by
    simp [T, norm_smul, Real.norm_of_nonneg hT₀, t.property.2]
  have heq : topProfile t = F ∘ T - F := by
    rw [topProfile_eq_cutoff_sub]
    rfl
  rw [heq]
  have hFT : ContDiff ℝ ∞ (F ∘ T) := hF.comp T.contDiff
  refine ⟨hFT.sub hF, fun n q => ?_⟩
  have hs := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ n F (T q)) (fun _ : Fin n => T)
  have hb : ‖iteratedFDeriv ℝ n (F ∘ T) q‖ ≤ C * R ^ n * (Nat.factorial n : ℝ)^2 := by
    rw [T.iteratedFDeriv_comp_right hF q (by simp)]
    refine hs.trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hT)).trans (hj n _)
  rw [iteratedFDeriv_sub (hFT.of_le (by simp)) (hF.of_le (by simp))]
  exact (norm_sub_le _ _).trans (by linarith only [hb, hj n q])

/-- The partial upper shell is smooth through its zero neighborhood
of the singular momentum. -/
theorem nativeUVC3TopUnit_contDiff (t : NativeUVC3TopDilation) (chirality : Bool) :
    ContDiff ℝ ∞ (nativeUVC3TopShellPropagator t 0 chirality) := by
  obtain ⟨_, _, _, _, H⟩ := topProfile_gevrey_uniform
  let W : ℝ × ℝ → ℂ := nativeUVC3ShellPropagator 0 chirality +
    nativeUVC3ShellPropagator 1 chirality + nativeUVC3ShellPropagator 2 chirality
  have hW (j : ℤ) : ContDiff ℝ ∞ (nativeUVC3ShellPropagator j chirality) := by
    have hfun : nativeUVC3ShellPropagator j chirality = _ :=
      funext (nativeUVC3ShellPropagator_rescale j chirality)
    rw [hfun]
    exact contDiff_const.mul ((nativeUVC3ShellPropagator_zero_contDiff chirality).comp
      (contDiff_id.const_smul _))
  have heq : nativeUVC3TopShellPropagator t 0 chirality = topProfile t * W := by
    funext q
    rw [topUnit_eq]
    change topProfile t q / _ = topProfile t q *
      (nativeUVC3ShellPropagator 0 chirality q + nativeUVC3ShellPropagator 1 chirality q +
        nativeUVC3ShellPropagator 2 chirality q)
    by_cases hlow : momentumNorm q ≤ 1
    · rw [topProfile_zero_below t q hlow, zero_div, zero_mul]
    by_cases hhigh : 4 ≤ momentumNorm q
    · rw [topProfile_zero_above t q hhigh, zero_div, zero_mul]
    have h₁ : (2 : ℝ) ≤ 2 * momentumNorm q := by linarith
    have h₂ : (1 / 4 : ℝ) * momentumNorm q ≤ 1 := by linarith
    have hw : nativeUVC3ShellPropagator 0 chirality q + nativeUVC3ShellPropagator 1 chirality q +
        nativeUVC3ShellPropagator 2 chirality q = 1 / referenceDensityShellDispersion chirality q := by
      unfold nativeUVC3ShellPropagator
      rw [← add_div, ← add_div]
      norm_num [zpow_neg, GMT17Native.chartProfile.eq_one _ h₂,
        GMT17Native.chartProfile.eq_zero _ h₁]
    rw [hw, mul_one_div]
  rw [heq]
  exact (H t).1.mul (((hW 0).add (hW 1)).add (hW 2))

private theorem topUnit_coordinate_jets (chirality : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : NativeUVC3TopDilation, ∀ q a b,
      ‖shellMultiPartial (nativeUVC3TopShellPropagator t 0 chirality) (a,b) q‖ ≤
        A * B ^ (a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨A, B, hA, hB, hprofile⟩ := topProfile_gevrey_uniform
  let D := referenceDensityShellDispersionLinearMap chirality
  let U : Set (ℝ × ℝ) := {q | D q ≠ 0}
  let C := 4 * ‖D‖ + 1
  let R := max B (4 * (1 + C))
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : 0 < R := hB.trans_le (le_max_left _ _)
  have hU : IsOpen U := isOpen_ne_fun D.continuous continuous_const
  have hnorm : Continuous momentumNorm := by unfold momentumNorm; fun_prop
  have hD (q : ℝ × ℝ) : ‖D q‖ = momentumNorm q := by
    rw [← referenceDensityShellDispersion_eq_linearMap, referenceDensityShellDispersion_norm]
  refine ⟨A, 2*R, hA, by positivity, fun t q a b => ?_⟩
  by_cases hq : 1 ≤ momentumNorm q ∧ momentumNorm q ≤ 4
  · have hqU : q ∈ U := by
      change D q ≠ 0
      exact norm_ne_zero_iff.mp (by rw [hD]; linarith only [hq.1])
    have hc (i j : ℕ) : ‖shellMultiPartial (topProfile t) (i,j) q‖ ≤
        A * R ^ (i+j) * (Nat.factorial (i+j) : ℝ)^2 := by
      refine (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
        (hprofile t).1.contDiffOn q (mem_univ q) i j).trans ((hprofile t).2 _ _ |>.trans ?_)
      gcongr
      exact le_max_left _ _
    have hDj (i j : ℕ) : ‖shellMultiPartial D (i,j) q‖ ≤
        C * 1 ^ (i+j) * (Nat.factorial (i+j) : ℝ)^2 := by
      apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ D.contDiff.contDiffOn
        q (mem_univ q) i j).trans
      generalize i + j = n
      rcases n with _ | n
      · simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, one_pow, mul_one]
        exact (D.le_opNorm q).trans (by
          dsimp [C]
          nlinarith only [(momentumProductNorm_le q).trans hq.2, norm_nonneg D])
      rcases n with _ | n
      · rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one, D.fderiv]
        norm_num only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
        dsimp [C]
        linarith [norm_nonneg D]
      · rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
        rw [show fderiv ℝ (⇑D) = (fun _ => D) by funext y; exact D.fderiv]
        simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        positivity
    have hlower : 1 ≤ ‖D q‖ := by rw [hD]; exact hq.1
    have hinv := shellMultiPartial_inverse_gevreyTwo hU D.contDiff.contDiffOn
      (fun _ hx => hx) q hqU 1 C 1 zero_lt_one hC zero_lt_one hlower hDj
    have hj (i j : ℕ) : ‖shellMultiPartial (fun x => (D x)⁻¹) (i,j) q‖ ≤
        1 * R ^ (i+j) * (Nat.factorial (i+j) : ℝ)^2 := by
      refine (hinv i j).trans ?_
      simp only [inv_one, one_mul, mul_one]
      gcongr
      exact le_max_right _ _
    have hprod := shellMultiPartial_mul_gevreyTwo_bound (g := fun x => (D x)⁻¹) hU
      (hprofile t).1.contDiffOn (D.contDiff.contDiffOn.inv (fun _ hx => hx))
      q hqU A 1 R hA.le zero_le_one hR.le hc hj a b
    have heq : nativeUVC3TopShellPropagator t 0 chirality = fun x => topProfile t x * (D x)⁻¹ := by
      funext x
      rw [topUnit_eq, referenceDensityShellDispersion_eq_linearMap, div_eq_mul_inv]
    rw [heq]
    simpa only [mul_one] using hprod
  · have hzero : nativeUVC3TopShellPropagator t 0 chirality =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
      rcases not_and_or.mp hq with h | h
      · filter_upwards [(isOpen_Iio.preimage hnorm).mem_nhds (lt_of_not_ge h)] with x hx
        rw [topUnit_eq, topProfile_zero_below t x (mem_Iio.mp hx).le, zero_div]
      · filter_upwards [(isOpen_Ioi.preimage hnorm).mem_nhds (lt_of_not_ge h)] with x hx
        rw [topUnit_eq, topProfile_zero_above t x (mem_Ioi.mp hx).le, zero_div]
    have hz : shellMultiPartial (nativeUVC3TopShellPropagator t 0 chirality) (a,b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1,0) a
        (infraredDirectionalJet_congr (0,1) b hzero)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hz, norm_zero]
    positivity

/-- The planar inverse Fourier transform of the unit partial shell has
stretched-exponential decay, with a common bound over the transported
upper transitions. -/
theorem nativeUVC3TopUnit_inverse_fourier_decay (chirality : Bool) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : NativeUVC3TopDilation, ∀ x,
      ‖shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t 0 chirality) x‖ ≤
        C * Real.exp (-c * Real.sqrt (momentumNorm x)) := by
  obtain ⟨A, B, hA, hB, hj⟩ := topUnit_coordinate_jets chirality
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 4) (isCompact_closedBall _ _) A B hA hB
  refine ⟨((2 * Real.pi)^2)⁻¹ * C, c / Real.sqrt (2 * Real.pi * Real.sqrt 2),
    by positivity, by positivity, fun t x => ?_⟩
  have hb := hdec (nativeUVC3TopShellPropagator t 0 chirality) (nativeUVC3TopUnit_contDiff t chirality)
    (by
      intro q hq
      by_contra! hn
      have hn' : 4 ≤ momentumNorm q :=
        (lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hn)).le.trans
          (momentumProductNorm_le q)
      exact hq (by rw [topUnit_eq, topProfile_zero_above t q hn', zero_div]))
    (fun n q => by
      simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
        shellPartialYIterate, Nat.add_zero] using hj t q n 0)
    (fun n q => by
      simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
        shellPartialXIterate, Nat.zero_add] using hj t q 0 n)
  simpa using infrared_scaledInverse_bound hC hc hb 1 (by norm_num) 0 x

/-- Exact scale covariance of the partial top-shell chiral symbol. -/
theorem nativeUVC3TopShellPropagator_rescale (t : NativeUVC3TopDilation) (M : ℕ)
    (chirality : Bool) (q : ℝ × ℝ) :
    let s := ((2 : ℝ)^M)⁻¹
    nativeUVC3TopShellPropagator t M chirality q =
      (s : ℂ) * nativeUVC3TopShellPropagator t 0 chirality (s • q) := by
  intro s
  have hs : 0 < s := by dsimp [s]; positivity
  have hD : referenceDensityShellDispersion chirality (s • q) =
      (s : ℂ) * referenceDensityShellDispersion chirality q := by
    rw [referenceDensityShellDispersion_eq_linearMap, map_smul, Complex.real_smul]
  have hnorm : momentumNorm (s • q) = s * momentumNorm q := momentumNorm_scale q s hs
  rw [topUnit_eq, topProfile, hnorm, hD,
    ← mul_div_assoc, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs.ne')]
  simp only [nativeUVC3TopShellPropagator, zpow_neg, zpow_natCast, mul_assoc, s]

/-- The rescaled upper partial shell is smooth at every UV index. -/
theorem nativeUVC3TopShellPropagator_contDiff (t : NativeUVC3TopDilation) (M : ℕ)
    (chirality : Bool) : ContDiff ℝ ∞ (nativeUVC3TopShellPropagator t M chirality) := by
  have he : nativeUVC3TopShellPropagator t M chirality = _ :=
    funext (nativeUVC3TopShellPropagator_rescale t M chirality)
  rw [he]
  exact contDiff_const.mul ((nativeUVC3TopUnit_contDiff t chirality).comp
    (contDiff_id.const_smul _))

/-- Every rescaled partial shell is supported within the disk of the
common carrier for the next integer scale. -/
theorem nativeUVC3TopShellPropagator_zero_above (t : NativeUVC3TopDilation) (M : ℕ)
    (chirality : Bool) (q : ℝ × ℝ) (hq : 4 * (2 : ℝ)^M ≤ momentumNorm q) :
    nativeUVC3TopShellPropagator t M chirality q = 0 := by
  let s : ℝ := (2 : ℝ)^M
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 4 ≤ momentumNorm (s⁻¹ • q) := by
    have hnorm : momentumNorm (s⁻¹ • q) = s⁻¹ * momentumNorm q :=
      momentumNorm_scale q s⁻¹ (inv_pos.mpr hs)
    rw [hnorm, le_inv_mul_iff₀ hs, mul_comm]
    exact hq
  rw [nativeUVC3TopShellPropagator_rescale, topUnit_eq, topProfile_zero_above _ _ hr,
    zero_div, mul_zero]

/-- Physical planar decay of the partial upper shell, with constants
independent of its UV index and transported dilation. -/
theorem nativeUVC3TopShellPropagator_inverse_fourier_decay (chirality : Bool) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (t : NativeUVC3TopDilation) (M : ℕ) (x : ℝ × ℝ),
      ‖shellInverseFourierInterpolation (nativeUVC3TopShellPropagator t M chirality) x‖ ≤
        C * (2 : ℝ)^M * Real.exp (-c * Real.sqrt ((2 : ℝ)^M * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, H⟩ := nativeUVC3TopUnit_inverse_fourier_decay chirality
  refine ⟨C, c, hC, hc, fun t M x => ?_⟩
  let s : ℝ := (2 : ℝ)^M
  have hs : 0 < s := by dsimp [s]; positivity
  have h := shellInverseFourierInterpolation_rescale
    (nativeUVC3TopShellPropagator t 0 chirality) s⁻¹ (inv_pos.mpr hs) (s • x)
  have hsym : (fun q => ((s⁻¹ : ℝ) : ℂ) * nativeUVC3TopShellPropagator t 0 chirality (s⁻¹ • q)) =
      nativeUVC3TopShellPropagator t M chirality := by
    funext q
    exact (nativeUVC3TopShellPropagator_rescale t M chirality q).symm
  have harg : s⁻¹ • s • x = x := by rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  rw [hsym, harg] at h
  have hb := H t (s • x)
  have hnorm : momentumNorm (s • x) = s * momentumNorm x := momentumNorm_scale x s hs
  rw [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    hnorm] at hb
  calc
    _ ≤ s * (C * Real.exp (-c * Real.sqrt (s * momentumNorm x))) := (inv_mul_le_iff₀ hs).mp hb
    _ = _ := by dsimp [s]; ring

end TiltedIsing.Impl.Reference
