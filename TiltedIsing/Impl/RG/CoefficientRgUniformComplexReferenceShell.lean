-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceShell
public import TiltedIsing.Impl.RG.CoefficientRgSmallOuterComplexShellJets
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import Mathlib.Tactic

/-! # Uniform reference shell control on the fixed complex scalar disc -/

public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

/-- Uniform Gevrey estimates for the absorbed linear reference shell.
Only the adapted cutoff enters the additional reciprocal factor.
The bounds are independent of the cumulative normalization and the
integration index (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgComplexReferenceShell_jets_of_chart
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    (M I : ℝ) (hM : 0 < M) (hI : 0 < I)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ i j w (z : ℂ), ‖z‖ ≤ 1 / 96 →
      let G := criticalComplexShells (D i) (fun _ => z) true j w
      ContDiff ℝ ∞ G ∧ ShellRescaledGevreyJets G (infraredScale (D i).shell j) A B := by
  obtain ⟨A, B, hA, hB, hbare⟩ :=
    coefficientRgReferenceBareShell_jets_of_chart D χ hχ hprofile M I hM hI hmap hinv
  obtain ⟨C, R, hC, hR, hcutSmooth, hcutJets⟩ :=
    uniformGevreyTwo_comp_linearMap (fun q => (χ q : ℂ)) (isGevreyTwo_ofReal hχ)
      (fun i => (D i).A.toContinuousLinearMap) M hM.le hmap
  let K := 1 + C
  let Q := 4 * R * (1 + (1 / 2 : ℝ)⁻¹ * K)
  let P := max B Q
  have hK : 0 < K := by dsimp [K]; positivity
  have hP : 0 < P := hB.trans_le (le_max_left _ _)
  refine ⟨(3 / 2) * (A * (1 / 2)⁻¹), 2 * P, by positivity, by positivity, ?_⟩
  intro i j w z hz G
  let E := D i
  let s := infraredScale E.shell j
  let F := shellRescaledMultiplier (jetWickAdaptedRunningMultiplier E j w (fun _ => 1) 1 1 true) s
  let cut : (ℝ × ℝ) → ℂ := fun q => (χ (E.A q) : ℂ)
  let a : (ℝ × ℝ) → ℂ := fun q => 1 + z * cut q
  have hcut : ContDiff ℝ ∞ cut := hcutSmooth i
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hcut)
  have hlow (q : ℝ × ℝ) : 1 / 2 ≤ ‖a q‖ := by
    have hc' := infraredCutoff_value_bounds E.shell (E.A q)
    have hc : ‖cut q‖ ≤ 1 := by
      change ‖((χ (E.A q) : ℝ) : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, ← hprofile i]
      exact (abs_of_nonneg hc'.1).trans_le hc'.2
    have hm : ‖z * cut q‖ ≤ 1 / 96 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hc).trans hz
    have hh := norm_one_add_ge (x := z * cut q)
    change 1 / 2 ≤ ‖1 + z * cut q‖
    linarith
  have hne (q : ℝ × ℝ) : a q ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hlow q))
  have hjet (q : ℝ × ℝ) (u v : ℕ) :
      ‖shellMultiPartial a (u, v) q‖ ≤ K * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    have hc : ‖shellMultiPartial cut (u, v) q‖ ≤
        C * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
      (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hcut.contDiffOn q
        (Set.mem_univ q) u v).trans (hcutJets i (u + v) q)
    have hm : ‖z * shellMultiPartial cut (u, v) q‖ ≤
        C * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hz.trans (by norm_num : (1 / 96 : ℝ) ≤ 1))
        (norm_nonneg _)).trans ((one_mul _).trans_le hc)
    rw [show a = fun q => (1 : ℂ) + z * cut q from rfl,
      shellMultiPartial_add_const_mul contDiff_const hcut]
    by_cases huv : u + v = 0
    · have hu : u = 0 := by omega
      have hv : v = 0 := by omega
      subst u
      subst v
      have h0 : shellMultiPartial (fun _ => (1 : ℂ)) (0, 0) q = 1 := by
        simp [shellMultiPartial, shellPartialXIterate, shellPartialYIterate]
      rw [h0]
      exact (norm_add_le _ _).trans (by simpa [K] using add_le_add_left hm 1)
    · rw [congrFun (shellMultiPartial_const u v 1 (by omega)) q, zero_add]
      exact hm.trans (by dsimp [K]; gcongr; linarith)
  have hinvJets (q : ℝ × ℝ) (u v : ℕ) :
      ‖shellMultiPartial (fun q => (a q)⁻¹) (u, v) q‖ ≤
        (1 / 2)⁻¹ * P ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    have hh := shellMultiPartial_inverse_gevreyTwo isOpen_univ ha.contDiffOn
      (fun x _ => hne x) q (Set.mem_univ q) (1 / 2) K R (by norm_num) hK hR
      (hlow q) (hjet q) u v
    exact hh.trans (by gcongr; exact le_max_right _ _)
  have hF : ContDiff ℝ ∞ F := shellRescaledMultiplier_contDiff (hbare i j w).1 s
  have hFjets : ∀ q u v, ‖shellMultiPartial F (u, v) q‖ ≤
        A * P ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    intro q u v
    exact ((hbare i j w).2 q u v).trans (by gcongr; exact le_max_left _ _)
  have hai : ContDiff ℝ ∞ (fun q => (a q)⁻¹) := ha.inv hne
  let G₁ := fun q => F q * (a q)⁻¹
  have hG₁ : ContDiff ℝ ∞ G₁ := hF.mul hai
  have hfactor : shellRescaledMultiplier G s = fun q => (1 + z) * G₁ q := by
    change shellRescaledMultiplier (criticalComplexShells E (fun _ => z) true j w) s = _
    rw [coefficientRgComplexShells_rescaled]
    funext q
    have hbare' := jetWickAdaptedRunningMultiplier_rescaled E j w 0 1 true q
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero,
      criticalRunningShellParameter, ite_true, criticalRescaledRunningShell,
      criticalRescaledRunningDenominator, one_mul] at hbare'
    change _ = (1 + z) * (F q * (a q)⁻¹)
    rw [show F q = _ from hbare']
    simp only [ite_true, coefficientRgComplexRescaledRunningShell, zero_mul, add_zero,
      a, cut, ← hprofile i, E, div_eq_mul_inv, mul_inv_rev]
    ring
  have hmul : ‖(1 + z)‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hs : 0 < s := div_pos E.shell.dStar.property (by positivity)
  refine ⟨?_, ?_⟩
  · have hG : G = fun q => (s : ℂ)⁻¹ * ((1 + z) * G₁ (s⁻¹ • q)) := by
      funext q
      have hh := congrFun hfactor (s⁻¹ • q)
      simp only [shellRescaledMultiplier, smul_smul, mul_inv_cancel₀ hs.ne', one_smul] at hh
      rw [← hh, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
    rw [hG]
    exact contDiff_const.mul ((contDiff_const.mul hG₁).comp (contDiff_id.const_smul _))
  · intro q u v
    rw [hfactor, shellMultiPartial_const_mul hG₁, norm_mul]
    have hh := shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hF.contDiffOn hai.contDiffOn
      q (Set.mem_univ q) A ((1 / 2 : ℝ)⁻¹) P hA.le (by norm_num) hP.le
      (hFjets q) (hinvJets q) u v
    exact (mul_le_mul hmul hh (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Common tree controls on the full prescribed complex scalar disc used for
the reference marks. The cutoff range gives a uniform lower bound on the
denominator independently of its Gevrey constants. -/
theorem coefficientRgComplexReferencePairing_uniform_of_chart
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    (M I S : ℝ) (hM : 0 < M) (hI : 0 < I) (hS : 0 < S)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (D i).shell.dStar.val ≤ S) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ i (z : ℂ), ‖z‖ ≤ 1 / 96 → ∀ j,
        Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing (D i) (criticalComplexShells (D i) (fun _ => z) true j))
          κ (infraredScale (D i).shell j) c₁ cΓ) := by
  obtain ⟨A, B, hA, hB, hjet⟩ :=
    coefficientRgComplexReferenceShell_jets_of_chart D χ hχ hprofile M I hM hI hmap hinv
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, htree⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I S A B hI hS hA hB
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, fun i z hz j => ?_⟩
  exact htree (D i) j _ (hinv i) ((infraredScale_le_dStar _ _).trans (hscale i))
    (fun w => (hjet i j w z hz).1)
    (fun w => jetWickAdaptedRunningMultiplier_support (D i) j w _ _ _ true)
    (fun w => (hjet i j w z hz).2)

end TiltedIsing.Impl.RG
