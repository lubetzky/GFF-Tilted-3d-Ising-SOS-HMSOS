-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformCausalShellControl
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Tactic

/-! # The first linear reference shell on a moving chart -/

public section

open scoped ContDiff Topology

namespace TiltedIsing.Impl.RG

/-- The linear reference multiplier has uniform rescaled jets on a family
with a common profile and bounded adaptation maps. The two flavor
denominators have norm `|Aq|` on the reference annulus (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgReferenceBareShell_jets_of_chart
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    (M I : ℝ) (hM : 0 < M) (hI : 0 < I)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ i j w,
      let G := jetWickAdaptedRunningMultiplier (D i) j w (fun _ => 1) 1 1 true
      ContDiff ℝ ∞ G ∧ ShellRescaledGevreyJets G (infraredScale (D i).shell j) A B := by
  let χdiff : ℝ × ℝ → ℂ := fun q => (χ q : ℂ) - (χ ((2 : ℝ) • q) : ℂ)
  have hχC : IsGevreyTwo (fun q => (χ q : ℂ)) := isGevreyTwo_ofReal hχ
  have hχdiff : IsGevreyTwo χdiff := by
    change IsGevreyTwo ((fun q => (χ q : ℂ)) - (fun q => (χ ((2 : ℝ) • q) : ℂ)))
    exact isGevreyTwo_sub hχC
      (isGevreyTwo_comp_linearMap _ hχC ((2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)))
  obtain ⟨C, B, hC, hB, hcutSmooth, hcutJets⟩ :=
    uniformGevreyTwo_comp_linearMap χdiff hχdiff
      (fun i => (D i).A.toContinuousLinearMap) M hM.le hmap
  let R := 2 * max I 1
  have hR : 0 < R := by dsimp [R]; positivity
  let K := (R + 1) * (2 * M) + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let B' := max B (4 * 1 * (1 + (1 / 2 : ℝ)⁻¹ * K))
  have hB' : 0 < B' := hB.trans_le (le_max_left _ _)
  refine ⟨C * (1 / 2 : ℝ)⁻¹, 2 * B', by positivity, by positivity, ?_⟩
  intro i j w G
  let E := D i
  let H : (ℝ × ℝ) → ℂ := fun q => (adaptedRescaledShellCutoff E j q : ℂ)
  let L := E.shell.differential w
  let f := fun q => H q * (L q)⁻¹
  have heqH : H = fun q => χdiff (E.A q) := by
    funext q
    simp [H, E, χdiff, adaptedRescaledShellCutoff, hprofile i]
  have hH : ContDiff ℝ ∞ H := heqH.symm ▸ hcutSmooth i
  have hLNorm : ‖L‖ ≤ 2 * M := by
    apply L.opNorm_le_bound (by positivity)
    intro q
    change ‖linearDispersion E.shell w q‖ ≤ _
    rw [adaptedLinearDispersion_norm]
    calc
      _ ≤ Real.sqrt 2 * ‖E.A q‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ 2 * (M * ‖q‖) := by
        apply mul_le_mul (Real.sqrt_le_left (by norm_num) |>.mpr (by norm_num))
          ((E.A.toContinuousLinearMap.le_opNorm q).trans
            (mul_le_mul_of_nonneg_right (hmap i) (norm_nonneg _))) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  let U : Set (ℝ × ℝ) := {q | L q ≠ 0}
  let V := (criticalRescaledAnnulus E)ᶜ
  have hU : IsOpen U := isOpen_ne_fun L.continuous continuous_const
  have hV : IsOpen V := (criticalRescaledAnnulus_isClosed E).isOpen_compl
  have hlow (q : ℝ × ℝ) (hq : q ∈ criticalRescaledAnnulus E) : 1 / 2 ≤ ‖L q‖ := by
    change 1 / 2 ≤ ‖linearDispersion E.shell w q‖
    rw [adaptedLinearDispersion_norm]
    exact hq.1
  have hmem (q : ℝ × ℝ) (hq : q ∈ criticalRescaledAnnulus E) : q ∈ U :=
    norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hlow q hq))
  have hzero (q : ℝ × ℝ) (hq : q ∈ V) : f q = 0 := by
    have h : adaptedRescaledShellCutoff E j q = 0 := by
      by_contra hn
      exact hq (adaptedRescaledShellCutoff_window E j q hn)
    simp [f, H, h]
  have hOnU : ContDiffOn ℝ ∞ f U := hH.contDiffOn.mul
    (L.contDiff.contDiffOn.inv (fun _ hx => hx))
  have hOnV : ContDiffOn ℝ ∞ f V :=
    contDiff_const.contDiffOn.congr hzero
  have hcover : U ∪ V = Set.univ := by
    ext q
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hq : q ∈ criticalRescaledAnnulus E
    · exact Or.inl (hmem q hq)
    · exact Or.inr hq
  have hf := contDiff_of_contDiffOn_union_of_isOpen hOnU hOnV hcover hU hV
  have hrunning : criticalRescaledRunningShell E j w 0 0 = f := by
    funext q
    simp [criticalRescaledRunningShell, criticalRescaledRunningDenominator, f, H, L,
      linearDispersion]
  have hG₁ : G = fun q => (infraredScale E.shell j : ℂ)⁻¹ *
      f ((infraredScale E.shell j)⁻¹ • q) := by
    simpa only [G, E, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero,
      criticalRunningShellParameter, ite_true, hrunning] using
      jetWickAdaptedRunningMultiplier_eq_dilation E j w 0 1 true
  have hG₂ : shellRescaledMultiplier G (infraredScale E.shell j) = f := by
    funext q
    simpa only [G, E, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, add_zero,
      criticalRunningShellParameter, ite_true, hrunning] using
      jetWickAdaptedRunningMultiplier_rescaled E j w 0 1 true q
  refine ⟨hG₁ ▸ contDiff_const.mul (hf.comp (contDiff_id.const_smul _)), ?_⟩
  intro q a b
  rw [hG₂]
  by_cases hq : q ∈ criticalRescaledAnnulus E
  · have hqR : ‖q‖ ≤ R := (criticalRescaledAnnulus_norm_le E hq).trans
      (mul_le_mul_of_nonneg_left (max_le_max (hinv i) le_rfl) (by norm_num))
    have hLjets := adaptedLinearCoordinate_ballJets L hR.le
    have hinvJets := shellMultiPartial_inverse_gevreyTwo hU L.contDiff.contDiffOn
      (fun _ hx => hx) q (hmem q hq) (1 / 2) K 1 (by norm_num) hK zero_lt_one
      (hlow q hq) (fun u v => (hLjets q hqR u v).trans (by
        dsimp [K]
        gcongr))
    apply shellMultiPartial_mul_gevreyTwo_bound hU hH.contDiffOn
      (L.contDiff.contDiffOn.inv (fun _ hx => hx)) q (hmem q hq)
      C (1 / 2)⁻¹ B' hC.le (by norm_num) hB'.le
    · intro u v
      calc
        _ ≤ ‖iteratedFDeriv ℝ (u + v) H q‖ :=
          shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hH.contDiffOn q (Set.mem_univ q) u v
        _ ≤ C * B ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
          rw [heqH]
          exact hcutJets i (u + v) q
        _ ≤ _ := by
          have hp : B ^ (u + v) ≤ B' ^ (u + v) :=
            pow_le_pow_left₀ hB.le (le_max_left _ _) _
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) (sq_nonneg _)
    · intro u v
      exact (hinvJets u v).trans (by gcongr; exact le_max_right _ _)
  · have hnear : f =ᶠ[𝓝 q] (fun _ : ℝ × ℝ => (0 : ℂ)) := by
      filter_upwards [hV.mem_nhds hq] with z hz using hzero z hz
    have hz : shellMultiPartial f (a, b) q = 0 := by
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) a
        (infraredDirectionalJet_congr (0, 1) b hnear)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
    rw [hz, norm_zero]
    positivity

/-- One Gram and line triple applies to the actual first reference
pairing for every point of the moving chart. The scalar history is
irrelevant at this step, before the first absorption (§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgReferenceFirstPairing_uniform_of_chart
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    (M I S : ℝ) (hM : 0 < M) (hI : 0 < I) (hS : 0 < S)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (D i).shell.dStar.val ≤ S) :
    ∃ κ c₁ cΓ : ℝ, 0 < κ ∧ 0 < c₁ ∧ 0 < cΓ ∧ ∀ i z,
      Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing (D i) z 0) κ
        (infraredScale (D i).shell 0) c₁ cΓ) := by
  obtain ⟨A, B, hA, hB, hjet⟩ :=
    coefficientRgReferenceBareShell_jets_of_chart D χ hχ hprofile M I hM hI hmap hinv
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, htree⟩ :=
    coefficientRgShellPairing_uniform_of_rescaledJets I S A B hI hS hA hB
  refine ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, fun i z => ?_⟩
  let E := D i
  let G := fun w => jetWickAdaptedRunningMultiplier E 0 w (fun _ => 1) 1 1 true
  have heq : criticalCanonicalReferencePairing E z 0 = sourceRGShellPairing E G := by
    unfold criticalCanonicalReferencePairing
    apply congrArg (sourceRGShellPairing E)
    funext w q
    change criticalMatchingShell (criticalHalfCutoff E) (adaptedInfraredCutoff E 0) true w q = G w q
    simp [G, criticalMatchingShell_halfCutoff, jetWickAdaptedRunningMultiplier]
  rw [show criticalCanonicalReferencePairing (D i) z 0 = _ from heq]
  exact htree E 0 G (hinv i) ((infraredScale_le_dStar E.shell 0).trans (hscale i))
    (fun w => (hjet i 0 w).1) (fun w => jetWickAdaptedRunningMultiplier_support E 0 w _ _ _ true)
    (fun w => (hjet i 0 w).2)

end TiltedIsing.Impl.RG
