-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceShell
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import Mathlib.Tactic

/-! # Uniform reference shell estimates after scalar absorption -/

public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

/-- The rescaled reference shell is the bare shell multiplied by the
scalar correction `(1 + z) / (1 + z χ(A q))` (§5.4.2 [`sec:critical-flow`], before Lemma 5.20 [`lem:running-curvature`];
the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). This identity also holds at the zeros of the bare symbol. -/
theorem coefficientRgReferenceShell_rescaled_factor
    (D : AdaptedInfraredCutoffData) (j : ℕ) (w : Fin 2) (z Z : ℝ) :
    shellRescaledMultiplier
      (jetWickAdaptedRunningMultiplier D j w
        (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff D j q : ℂ)) Z (1 + (z : ℂ)) true)
      (infraredScale D.shell j) =
    fun q => (1 + (z : ℂ)) *
      (shellRescaledMultiplier (jetWickAdaptedRunningMultiplier D j w (fun _ => 1) 1 1 true)
        (infraredScale D.shell j) q *
        (1 + (z : ℂ) * (D.shell.chi (D.A q) : ℂ))⁻¹) := by
  funext q
  have hbare := jetWickAdaptedRunningMultiplier_rescaled D j w 0 1 true q
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero] at hbare
  rw [jetWickAdaptedRunningMultiplier_rescaled, hbare]
  simp only [criticalRunningShellParameter, if_true, criticalRescaledRunningShell,
    criticalRescaledRunningDenominator, Complex.ofReal_zero, zero_mul, add_zero, one_mul,
    mul_inv_rev, mul_assoc]

/-- Uniform Gevrey estimates for the absorbed linear reference shell.
Only the adapted cutoff enters the additional reciprocal factor.
The bounds are independent of the cumulative normalization and the
integration index (§5.4.1 [`sec:infrared-scales`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgReferenceAbsorbedShell_jets_of_chart
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    (M I : ℝ) (hM : 0 < M) (hI : 0 < I)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I) :
    ∃ δ A B : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < A ∧ 0 < B ∧
      ∀ i j w (z Z : ℝ), |z| ≤ δ →
      let G := jetWickAdaptedRunningMultiplier (D i) j w
        (fun q => 1 + (z : ℂ) * (adaptedInfraredCutoff (D i) j q : ℂ)) Z (1 + (z : ℂ)) true
      ContDiff ℝ ∞ G ∧ ShellRescaledGevreyJets G (infraredScale (D i).shell j) A B := by
  obtain ⟨A, B, hA, hB, hbare⟩ :=
    coefficientRgReferenceBareShell_jets_of_chart D χ hχ hprofile M I hM hI hmap hinv
  obtain ⟨C, R, hC, hR, hcutSmooth, hcutJets⟩ :=
    uniformGevreyTwo_comp_linearMap (fun q => (χ q : ℂ)) (isGevreyTwo_ofReal hχ)
      (fun i => (D i).A.toContinuousLinearMap) M hM.le hmap
  let δ : ℝ := min (1 / 4) (1 / (2 * C))
  let K := 1 + C
  let Q := 4 * R * (1 + (1 / 2 : ℝ)⁻¹ * K)
  let P := max B Q
  have hK : 0 < K := by dsimp [K]; positivity
  have hP : 0 < P := hB.trans_le (le_max_left _ _)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδq : δ ≤ 1 / 4 := min_le_left _ _
  refine ⟨δ, (3 / 2) * (A * (1 / 2)⁻¹), 2 * P, hδ, hδq, by positivity, by positivity, ?_⟩
  intro i j w z Z hz G
  let E := D i
  let s := infraredScale E.shell j
  let F := shellRescaledMultiplier (jetWickAdaptedRunningMultiplier E j w (fun _ => 1) 1 1 true) s
  let cut : (ℝ × ℝ) → ℂ := fun q => (χ (E.A q) : ℂ)
  let a : (ℝ × ℝ) → ℂ := fun q => 1 + (z : ℂ) * cut q
  have hcut : ContDiff ℝ ∞ cut := hcutSmooth i
  have ha : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_const.mul hcut)
  have hε : ‖(z : ℂ)‖ ≤ δ := by simpa [Real.norm_eq_abs] using hz
  have hδC : δ * C ≤ 1 / 2 := by
    have hle : δ ≤ 1 / (2 * C) := min_le_right _ _
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hle
    linarith
  have hlow (q : ℝ × ℝ) : 1 / 2 ≤ ‖a q‖ := by
    have hc : ‖cut q‖ ≤ C := by
      simpa [cut, E] using hcutJets i 0 q
    have hm : ‖(z : ℂ) * cut q‖ ≤ 1 / 2 := by
      rw [norm_mul]
      exact (mul_le_mul hε hc (norm_nonneg _) hδ.le).trans hδC
    have hh := norm_one_add_ge (x := (z : ℂ) * cut q)
    change 1 / 2 ≤ ‖1 + (z : ℂ) * cut q‖
    linarith
  have hne (q : ℝ × ℝ) : a q ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hlow q))
  have hjet (q : ℝ × ℝ) (u v : ℕ) :
      ‖shellMultiPartial a (u, v) q‖ ≤ K * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    have hc : ‖shellMultiPartial cut (u, v) q‖ ≤
        C * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 :=
      (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hcut.contDiffOn q
        (Set.mem_univ q) u v).trans (hcutJets i (u + v) q)
    have hm : ‖(z : ℂ) * shellMultiPartial cut (u, v) q‖ ≤
        C * R ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hε.trans (hδq.trans (by norm_num : (1 / 4 : ℝ) ≤ 1)))
        (norm_nonneg _)).trans ((one_mul _).trans_le hc)
    rw [show a = fun q => (1 : ℂ) + (z : ℂ) * cut q from rfl,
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
  have hfactor : shellRescaledMultiplier G s = fun q => (1 + (z : ℂ)) * G₁ q := by
    simp only [G, E, s, G₁, F, a, cut, coefficientRgReferenceShell_rescaled_factor, hprofile i]
  have hmul : ‖(1 + (z : ℂ))‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hs : 0 < s := div_pos E.shell.dStar.property (by positivity)
  refine ⟨?_, ?_⟩
  · have hG : G = fun q => (s : ℂ)⁻¹ * ((1 + (z : ℂ)) * G₁ (s⁻¹ • q)) := by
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

/-- One shell constant triple controls every actual sampled reference
pairing with causal scalar jets in the fixed small interval. The same
triple works at the matching shell and at all subsequent shells. -/
theorem coefficientRgCanonicalReferencePairing_uniform_of_chart
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    (M I S : ℝ) (hM : 0 < M) (hI : 0 < I) (hS : 0 < S)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (D i).shell.dStar.val ≤ S) :
    ∃ δ κ c₁ cΓ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ i (z : ℕ → ℝ) j, z 0 = 0 → |z j| ≤ δ →
      Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing (D i) z j) κ
        (infraredScale (D i).shell j) c₁ cΓ) := by
  obtain ⟨δ, A, B, hδ, hδq, hA, hB, hjet⟩ :=
    coefficientRgReferenceAbsorbedShell_jets_of_chart D χ hχ hprofile M I hM hI hmap hinv
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, htree⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I S A B hI hS hA hB
  refine ⟨δ, κ, c₁, cΓ, hδ, hδq, hκ, hc₁, hcΓ, fun i z j hzero hz => ?_⟩
  let E := D i
  let Z := criticalCumulativeNormalization z (j - 1)
  let G := fun w => jetWickAdaptedRunningMultiplier E j w
    (fun q => 1 + (z j : ℂ) * (adaptedInfraredCutoff E j q : ℂ)) Z (1 + (z j : ℂ)) true
  have heq : criticalCanonicalReferencePairing E z j = sourceRGShellPairing E G := by
    change sourceRGShellPairing E
      (criticalCausalShells (criticalHalfCutoff E)
        (criticalMatchingShell (criticalHalfCutoff E) (adaptedInfraredCutoff E 0) true)
        z (criticalCumulativeNormalization z) true j) = sourceRGShellPairing E G
    rw [criticalCausalShells_eq_outer E z (criticalCumulativeNormalization z) hzero rfl true j]
  rw [show criticalCanonicalReferencePairing (D i) z j = _ from heq]
  exact htree E j G (hinv i) ((infraredScale_le_dStar E.shell j).trans (hscale i))
    (fun w => (hjet i j w (z j) Z hz).1)
    (fun w => jetWickAdaptedRunningMultiplier_support E j w _ _ _ true)
    (fun w => (hjet i j w (z j) Z hz).2)

end TiltedIsing.Impl.RG
