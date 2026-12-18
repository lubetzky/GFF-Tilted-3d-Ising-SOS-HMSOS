-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarShell
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # The dressed Appendix C.3 shell in unit coordinates -/

@[expose] public section

open scoped ContDiff FourierTransform

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The normalized C.3 shell with the complex kinetic ratio of the
absorbed recursion. Its momentum coordinate has the first cutoff at one. -/
noncomputable def packet7C3DressedUnitMultiplier (z : ℂ) (w : Bool) (q : ℝ × ℝ) : ℂ :=
  (1 + z) * (nativeUVC3ShellPropagator 0 w q *
    (1 + z * (GMT17Native.chartProfile (momentumNorm q) : ℂ))⁻¹)

/-- The unit annulus divided by the kinetic multiplier at a supplied
cutoff dilation. The vacuum covariance uses dilation two. -/
noncomputable def packet7C3UnitShellMultiplier (d : ℝ) (z : ℂ) (w : Bool)
    (q : ℝ × ℝ) : ℂ :=
  nativeUVC3ShellPropagator 0 w q *
    (1 + z * (GMT17Native.chartProfile (momentumNorm (d • q)) : ℂ))⁻¹

private theorem wardUnitProfile_gevrey :
    IsGevreyTwo (fun q : ℝ × ℝ => GMT17Native.chartProfile (momentumNorm q)) := by
  convert GMT17Native.unitProfile_gevrey using 1
  funext q
  rw [GMT17Native.chartProfile_eq_theta (momentumNorm_nonneg q)]
  rfl

private theorem wardDressedInverse_jets (d : ℝ) (hd : 0 < d) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      let R := fun q : ℝ × ℝ => (1 + z * (GMT17Native.chartProfile (momentumNorm (d • q)) : ℂ))⁻¹
      ContDiff ℝ ∞ R ∧ ∀ q a b,
        ‖shellMultiPartial R (a,b) q‖ ≤ A * B^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  let χ := fun q : ℝ × ℝ => (GMT17Native.chartProfile (momentumNorm (d • q)) : ℂ)
  have hg : IsGevreyTwo χ := by
    simpa only [zero_add] using isGevreyTwo_translate_scale _
      (isGevreyTwo_ofReal wardUnitProfile_gevrey) (0 : ℝ × ℝ) d hd
  obtain ⟨C, B, hC, hB, hχ⟩ := hg.2
  have hs : ContDiff ℝ ∞ χ := hg.1
  let K := 1 + C
  refine ⟨2, 4*B*(1+2*K), by norm_num, by positivity, ?_⟩
  intro z hz R
  let D := fun q => (1 : ℂ) + z * χ q
  have hD : ContDiff ℝ ∞ D := contDiff_const.add (contDiff_const.mul hs)
  have hlow (q : ℝ × ℝ) : 1/2 ≤ ‖D q‖ := by
    have hc : ‖χ q‖ ≤ 1 := by
      simpa only [χ, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (GMT17Native.chartProfile.nonneg _)] using
        GMT17Native.chartProfile.le_one (momentumNorm (d • q))
    have hm : ‖z * χ q‖ ≤ 1/2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans (by simpa using hz)
    have h := norm_sub_norm_le (1 : ℂ) (-(z * χ q))
    rw [sub_neg_eq_add, norm_one, norm_neg] at h
    change 1/2 ≤ ‖1 + z * χ q‖
    linarith
  have hne (q : ℝ × ℝ) : D q ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le (hlow q))
  have hj (q : ℝ × ℝ) (a b : ℕ) :
      ‖shellMultiPartial D (a,b) q‖ ≤ K * B^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
    have hjet := (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hs.contDiffOn q
      (Set.mem_univ q) a b).trans (hχ (a+b) q)
    have hm : ‖z * shellMultiPartial χ (a,b) q‖ ≤
        C * B^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hz.trans (by norm_num))).trans hjet
    rw [show D = fun q => (1 : ℂ) + z * χ q from rfl,
      shellMultiPartial_add_const_mul contDiff_const hs]
    by_cases h : a + b = 0
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      simpa [shellMultiPartial, shellPartialXIterate, shellPartialYIterate, K] using
        (norm_add_le (1 : ℂ) (z * χ q)).trans
          (add_le_add (norm_one.le) (by simpa [shellMultiPartial, shellPartialXIterate,
            shellPartialYIterate] using hm))
    · rw [congrFun (shellMultiPartial_const a b 1 (by omega)) q, zero_add]
      exact hm.trans (by dsimp [K]; gcongr; linarith)
  refine ⟨hD.inv hne, fun q a b => ?_⟩
  simpa only [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] using
    shellMultiPartial_inverse_gevreyTwo isOpen_univ hD.contDiffOn (fun q _ => hne q)
      q (Set.mem_univ q) (1/2) K B (by norm_num) (by dsimp [K]; positivity) hB
      (hlow q) (hj q) a b

/-- The unit annulus vanishes beyond the outer cutoff. -/
theorem packet7C3UnitShellMultiplier_zero_of_two_le
    (d : ℝ) (z : ℂ) (w : Bool) (q : ℝ × ℝ)
    (hq : 2 ≤ momentumNorm q) : packet7C3UnitShellMultiplier d z w q = 0 := by
  have hs : nativeUVC3ProfileCutoff 0 q = 0 := by
    norm_num [nativeUVC3ProfileCutoff, GMT17Native.chartProfile.eq_zero _ hq,
      GMT17Native.chartProfile.eq_zero _ (show 2 ≤ 2 * momentumNorm q by linarith)]
  simp [packet7C3UnitShellMultiplier, nativeUVC3ShellPropagator_eq_quotient, hs]

private theorem wardDressedUnit_zero_above (z : ℂ) (w : Bool) (q : ℝ × ℝ)
    (hq : 2 ≤ momentumNorm q) : packet7C3DressedUnitMultiplier z w q = 0 := by
  have h := packet7C3UnitShellMultiplier_zero_of_two_le 1 z w q hq
  simp only [packet7C3UnitShellMultiplier, one_smul] at h
  simp only [packet7C3DressedUnitMultiplier, h, mul_zero]

/-- Coordinate Gevrey bounds uniform in the complex kinetic ratio. -/
theorem packet7C3UnitShellMultiplier_jets (d : ℝ) (hd : 0 < d) (w : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      ContDiff ℝ ∞ (packet7C3UnitShellMultiplier d z w) ∧ ∀ q a b,
        ‖shellMultiPartial (packet7C3UnitShellMultiplier d z w) (a,b) q‖ ≤
          A * B^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨A,B,hA,hB,hbare⟩ := nativeUVC3ShellPropagator_zero_coordinate_jets w
  obtain ⟨C,D,hC,hD,hrecip⟩ := wardDressedInverse_jets d hd
  let E := max B D
  have hE : 0 < E := hB.trans_le (le_max_left _ _)
  refine ⟨A*C,2*E,by positivity,by positivity,fun z hz => ?_⟩
  obtain ⟨hs,hj⟩ := hrecip z hz
  let F := nativeUVC3ShellPropagator 0 w
  let R := fun q : ℝ × ℝ => (1 + z * (GMT17Native.chartProfile (momentumNorm (d • q)) : ℂ))⁻¹
  have hf : ContDiff ℝ ∞ F := nativeUVC3ShellPropagator_zero_contDiff w
  change ContDiff ℝ ∞ (fun q => F q * R q) ∧ _
  exact ⟨hf.mul hs, fun q a b => shellMultiPartial_mul_gevreyTwo_bound
    isOpen_univ hf.contDiffOn hs.contDiffOn q (Set.mem_univ q) A C E hA.le hC.le hE.le
    (fun a b => (hbare q a b).trans (by gcongr; exact le_max_left _ _))
    (fun a b => (hj q a b).trans (by gcongr; exact le_max_right _ _)) a b⟩

private theorem wardDressedUnit_jets (w : Bool) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, ‖z‖ ≤ 1/2 →
      ContDiff ℝ ∞ (packet7C3DressedUnitMultiplier z w) ∧ ∀ q a b,
        ‖shellMultiPartial (packet7C3DressedUnitMultiplier z w) (a,b) q‖ ≤
          A * B^(a+b) * (Nat.factorial (a+b) : ℝ)^2 := by
  obtain ⟨A,B,hA,hB,H⟩ := packet7C3UnitShellMultiplier_jets 1 one_pos w
  refine ⟨(3/2)*A,B,by positivity,hB,fun z hz => ?_⟩
  obtain ⟨hs,hj⟩ := H z hz
  have he : packet7C3DressedUnitMultiplier z w =
      fun q => (1+z) * packet7C3UnitShellMultiplier 1 z w q := by
    funext q
    simp only [packet7C3DressedUnitMultiplier, packet7C3UnitShellMultiplier, one_smul]
  rw [he]
  refine ⟨contDiff_const.mul hs, fun q a b => ?_⟩
  rw [shellMultiPartial_const_mul hs, norm_mul]
  have hnum : ‖1+z‖ ≤ (3/2 : ℝ) :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  exact (mul_le_mul hnum (hj q a b) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

private theorem wardUnitShell_decay_chirality (d : ℝ) (hd : 0 < d) (w : Bool) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ x,
      ‖shellInverseFourierInterpolation (packet7C3UnitShellMultiplier d z w) x‖ ≤
        C * Real.exp (-a * Real.sqrt (momentumNorm x)) := by
  obtain ⟨A,B,hA,hB,H⟩ := packet7C3UnitShellMultiplier_jets d hd w
  obtain ⟨C,a,hC,ha,Hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _) A B hA hB
  let S := 2 * Real.pi * Real.sqrt 2
  refine ⟨((2 * Real.pi)^2)⁻¹ * C, a / Real.sqrt S, by positivity, by positivity, ?_⟩
  intro z hz x
  obtain ⟨hs,hj⟩ := H z hz
  have hFourier := Hdec (packet7C3UnitShellMultiplier d z w) hs (fun q hq => by
    by_contra hball
    have hrad : 2 ≤ momentumNorm q := by
      have hn : 2 < ‖q‖ := by simpa only [Metric.mem_closedBall, dist_zero_right,
        not_le] using hball
      exact hn.le.trans (momentumProductNorm_le q)
    exact hq (packet7C3UnitShellMultiplier_zero_of_two_le d z w q hrad))
    (fun n q => by simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hj q n 0)
    (fun n q => by simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hj q 0 n)
  simpa [S] using infrared_scaledInverse_bound hC ha hFourier 1 (by norm_num) 0 x

/-- Both chiral kernels for a supplied cutoff dilation have a common
stretched-exponential envelope on the complex kinetic-ratio ball. -/
theorem packet7C3UnitShellMultiplier_inverse_fourier_decay (d : ℝ) (hd : 0 < d) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ w x,
      ‖shellInverseFourierInterpolation (packet7C3UnitShellMultiplier d z w) x‖ ≤
        C * Real.exp (-a * Real.sqrt (momentumNorm x)) := by
  obtain ⟨C₀,a₀,hC₀,ha₀,H₀⟩ := wardUnitShell_decay_chirality d hd false
  obtain ⟨C₁,a₁,hC₁,ha₁,H₁⟩ := wardUnitShell_decay_chirality d hd true
  refine ⟨max C₀ C₁,min a₀ a₁,hC₀.trans_le (le_max_left _ _),lt_min ha₀ ha₁,?_⟩
  intro z hz w x
  have bound {C a : ℝ} (hC : C ≤ max C₀ C₁) (ha : min a₀ a₁ ≤ a)
      (H : ‖shellInverseFourierInterpolation (packet7C3UnitShellMultiplier d z w) x‖ ≤
        C * Real.exp (-a * Real.sqrt (momentumNorm x))) :
      ‖shellInverseFourierInterpolation (packet7C3UnitShellMultiplier d z w) x‖ ≤
        max C₀ C₁ * Real.exp (-(min a₀ a₁) * Real.sqrt (momentumNorm x)) := by
    refine H.trans (mul_le_mul hC (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by positivity))
    exact mul_le_mul_of_nonneg_right (neg_le_neg ha) (Real.sqrt_nonneg _)
  cases w
  · exact bound (le_max_left _ _) (min_le_left _ _) (H₀ z hz x)
  · exact bound (le_max_right _ _) (min_le_right _ _) (H₁ z hz x)

/-- Both dressed chiral kernels have a common stretched-exponential
envelope on the complex kinetic-ratio ball. -/
theorem packet7C3DressedUnitMultiplier_inverse_fourier_decay :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (z : ℂ), ‖z‖ ≤ 1/2 → ∀ w x,
      ‖shellInverseFourierInterpolation (packet7C3DressedUnitMultiplier z w) x‖ ≤
        C * Real.exp (-a * Real.sqrt (momentumNorm x)) := by
  obtain ⟨C,a,hC,ha,H⟩ := packet7C3UnitShellMultiplier_inverse_fourier_decay 1 one_pos
  refine ⟨(3/2)*C,a,by positivity,ha,fun z hz w x => ?_⟩
  have he : packet7C3DressedUnitMultiplier z w =
      fun q => (1+z) * packet7C3UnitShellMultiplier 1 z w q := by
    funext q
    simp only [packet7C3DressedUnitMultiplier, packet7C3UnitShellMultiplier, one_smul]
  rw [he, shellInverseFourierInterpolation_const_mul, norm_mul]
  have hnum : ‖1+z‖ ≤ (3/2 : ℝ) :=
    (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  exact (mul_le_mul hnum (H z hz w x) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

end TiltedIsing.Impl.Reference
