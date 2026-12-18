-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalChecks
import TiltedIsing.Impl.Reference.GMT17NativeHorizontalTrajectory
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopWindowRegression
import TiltedIsing.Impl.Reference.GMT17PrintedTopAllDegrees
import TiltedIsing.Impl.Reference.GMT17PrintedTopGermReadouts
import Mathlib.Tactic

/-! # Real jets of the initial printed successor -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Filter GMT17Native MeasureTheory
open scoped Topology

/-- The first plane readouts inherit the horizontal conjugate reflection
from the finite-volume first step via the signed top-window limit. -/
private theorem printedTop_readouts_real :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| < r →
      let K := planeFastContribution 0 (planeBare a)
      (planeEll K).im = 0 ∧ (planeRatio K).im = 0 := by
  obtain ⟨r, hr, H⟩ := topPair_tendsto_plane
  refine ⟨r, hr, ?_⟩
  intro a ha K
  have ha' : plaquetteParameter (bareCoordinate a) = a := by
    unfold plaquetteParameter bareCoordinate
    rw [show 1 - -32 * (Real.exp a - 1) / 32 = Real.exp a by ring, Real.log_exp]
  have hlim := H (bareCoordinate a) ha
  rw [ha'] at hlim
  have hEll : Tendsto (fun n => ell n (finitePotential n (bareCoordinate a) 1)) atTop
      (𝓝 ((bareCoordinate a : ℂ) + planeEll K)) :=
    (continuous_fst.tendsto _).comp hlim
  have hZ : Tendsto (fun n => ratio n (finitePotential n (bareCoordinate a) 1)) atTop
      (𝓝 (planeRatio K)) :=
    (continuous_snd.tendsto _).comp hlim
  have hsEll := tendsto_nhds_unique
    (continuous_star.tendsto _ |>.comp hEll)
    (hEll.congr fun n => (finitePotential_readouts_real n 1 (bareCoordinate a)).1.symm)
  have hsZ := tendsto_nhds_unique
    (continuous_star.tendsto _ |>.comp hZ)
    (hZ.congr fun n => (finitePotential_readouts_real n 1 (bareCoordinate a)).2.symm)
  constructor
  · have h := Complex.conj_eq_iff_im.mp hsEll
    simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using h
  · exact Complex.conj_eq_iff_im.mp hsZ

private theorem printedTop_germ_neg {j n : ℕ} {q : Probe j (n + 1) → ℂ}
    {c : Fin (n + 1) → Fin 4} {F : FreeMomenta n → ℂ}
    (h : HasConservingGerm q c F) :
    HasConservingGerm (fun p => -q p) c (fun p => -F p) := by
  obtain ⟨r, hr, hF, hq⟩ := h
  refine ⟨r, hr, hF.neg, fun p hp hsupport => ?_⟩
  change -q p = _
  rw [hq p hp hsupport]
  simp only [conservingPairing, neg_mul, integral_neg, mul_neg]

/-- The top successor exists in all degrees and has both real printed
jets on one common small interval. Its kinetic input is zero. -/
theorem printedTopStep_exists_with_realJets :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      ∃ (U : Action 1) (ell z : ℝ),
        Functional.Step a 0 (fun _ => (bareCoordinate a, 0)) U ∧ Jets 1 U ell z := by
  obtain ⟨r₀, hr₀, H₀⟩ := GMT17Printed.topStep_exists
  obtain ⟨r₁, hr₁, H₁⟩ := printed_top_conserving_germs
  obtain ⟨r₂, hr₂, H₂⟩ := planeFastContribution_top_readoutsSummable
  obtain ⟨r₃, hr₃, H₃⟩ := printedTop_readouts_real
  refine ⟨min r₀ (min r₁ (min r₂ (r₃ / 2))),
    lt_min hr₀ (lt_min hr₁ (lt_min hr₂ (half_pos hr₃))), ?_⟩
  intro a ha
  obtain ⟨U, hU⟩ := H₀ a (ha.trans (min_le_left _ _))
  have ha' := ha.trans (min_le_right _ _)
  have ha'' := ha'.trans (min_le_right _ _)
  obtain ⟨hF, hG⟩ := H₁ a (ha'.trans (min_le_left _ _)) hU
  have hMass := H₂ a (ha''.trans (min_le_left _ _))
  obtain ⟨hRealF, hRealG⟩ := H₃ a
    ((ha''.trans (min_le_right _ _)).trans_lt (half_lt_self hr₃))
  let K := planeFastContribution 0 (planeBare a)
  obtain ⟨F₀, G₀, hF₀, hG₀, hF₀0, hG₀'⟩ := bareCarry_jets a 1
  have hF' := hF.sub (printedTop_germ_neg hF₀)
  have hG' := hG.sub (printedTop_germ_neg hG₀)
  simp only [sub_neg_eq_add, sub_add_cancel] at hF' hG'
  refine ⟨U, (planeEll K).re + bareCoordinate a, (planeRatio K).re,
    (Functional.step_iff_relational (fun _ => by norm_num)).mpr hU,
    _, _, hF', hG', ?_, ?_⟩
  · rw [latticeOrderedQuartic_zero K, hF₀0, Complex.ofReal_add]
    congr 1
    apply Complex.ext <;> simp [hRealF, K]
  · have hRatio : Complex.I * (planeRatio K) = planeKineticA K 0 := by
      rw [planeRatio, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hfast := planeHorizontalDiagonalSymbol_hasDerivAt_of_summable K 0 hMass
    have hfast' : HasDerivAt (fun x => (2 : ℂ)⁻¹ * latticeOrderedDiagonal K (horizontal x))
        (Complex.I * ((planeRatio K).re : ℂ)) 0 := by
      have hEq : ((planeRatio K).re : ℂ) = planeRatio K := by
        apply Complex.ext <;> simp [hRealG, K]
      simpa only [latticeOrderedDiagonal_half_horizontal, hEq, hRatio] using hfast
    have hf :
        ((fun x => (2 : ℂ)⁻¹ * latticeOrderedDiagonal K (horizontal x)) +
          (fun x => (2 : ℂ)⁻¹ * G₀ (horizontal x))) =
          fun x => (2 : ℂ)⁻¹ * (latticeOrderedDiagonal K (horizontal x) + G₀ (horizontal x)) := by
      funext x
      exact (mul_add _ _ _).symm
    have h := hfast'.add hG₀'
    rw [hf] at h
    simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h

end TiltedIsing.Impl.Reference.GMT17Printed
