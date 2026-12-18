-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorEraseTop
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorResizeBudget
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTopRevised
import all TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingPretrim
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingSlope
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import TiltedIsing.Impl.RG.CoefficientRgReferenceHistorySupport
import TiltedIsing.Impl.RG.JetKernelOneStepWickRunningIntegration
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import Mathlib.Tactic

/-! # Dirac slope of the physical zero-seed reference schedule -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51 Filter
open scoped Topology ENNReal

private theorem referenceShellBounds_of_control (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ)
    (j : ℕ) {κ c₁ cΓ : ℝ} (hz : ‖z j‖ ≤ 1 / 96)
    (h : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true j)) κ
      (infraredScale D.shell j) c₁ cΓ)) :
    SourceRGShellBounds D j κ c₁ cΓ (criticalComplexShells D z true j) := by
  let M := 1 + ‖D.A.toContinuousLinearMap‖
  let I := 1 + ‖D.A.symm.toContinuousLinearMap‖
  obtain ⟨_, _, _, _, H⟩ := coefficientRgComplexReferenceShell_jets_of_chart
    (fun _ : Unit => D) D.shell.chi D.shell.chi_gevreyTwo (fun _ => rfl)
    M I (by dsimp [M]; positivity) (by dsimp [I]; positivity)
    (fun _ => by dsimp [M]; linarith) (fun _ => by dsimp [I]; linarith)
  refine ⟨⟨fun w => jetWickAdaptedRunningMultiplier_support D j w _ _ _ true, h⟩, ?_⟩
  intro w n
  have he : criticalComplexShells D z true j = criticalComplexShells D (fun _ => z j) true j := by
    funext w q
    simp [criticalComplexShells, jetWickAdaptedRunningMultiplier]
  rw [he]
  exact (H () j w (z j) hz).1.of_le (by simp)

/-- With a common bound on the actual shell pairings, the physical
reference has zero quadratic mass and a complex Dirac derivative at
every depth of a small prescribed history. The radius uses only the
shell constants and is independent of the history and chart. -/
theorem printedFixedRatioTaylor_dirac_of_shellControlV2
    {κ₀ c₁ cΓ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ),
      z 0 = 0 → (∀ k, |l k| ≤ r) → (∀ k, |z k| ≤ 1 / 96) →
      (∀ k, Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (fun k => (z k : ℂ)) true k)) κ₀
        (infraredScale D.shell k) c₁ cΓ)) →
      ∀ j : ℕ,
        let K := criticalCanonicalReferenceUnrescaled D l z j
        K.symbol 1 (jetQuadraticLabels 0) 0 = 0 ∧
          ∃ c : ℂ, HasFDerivAt (fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
            (c • D.shell.differential 0) 0 := by
  obtain ⟨κ, b, r₀, B, hκ, hκle, hb, hr₀, hB, hreserve, HB⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hcΓ
  obtain ⟨r₁, hr₁, HS⟩ :=
    coefficientRgComplexReferenceMomentumSupport_uniform_of_shellBounds hκ₀ hc₁ hcΓ
  let r := min r₀ (min r₁ (cΓ / (c₁ * B)))
  have hr : 0 < r := lt_min hr₀ (lt_min hr₁ (div_pos hcΓ (mul_pos hc₁ hB)))
  refine ⟨r, hr, ?_⟩
  intro D l z hz hl hsmallZ hShell j K
  let zc (k : ℕ) := (z k : ℂ)
  let g := criticalComplexShells D zc true
  let V (k : ℕ) := x110CanonicalInput D l z k
  have hlC (k : ℕ) : ‖(l k : ℂ)‖ ≤ r := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hl k
  have hzC (k : ℕ) : ‖zc k‖ ≤ 1 / 96 := by
    simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hsmallZ k
  have hS (k : ℕ) : SourceRGShellBounds D k κ₀ c₁ cΓ (g k) :=
    referenceShellBounds_of_control D zc k (hzC k) (hShell k)
  have hNorm (k : ℕ) : (V k).normAt κ b (infraredScale D.shell k) ≤ ENNReal.ofReal (B * r) := by
    rw [show V k = _ from criticalCanonicalReferenceInput_eq_complex_ofReal D l z hz k]
    exact HB D (fun k => (l k : ℂ)) zc k (fun k => sourceRGShellPairing D (g k))
      r hr.le (min_le_left _ _) (fun k _ => hlC k) (fun k _ => hzC k) (fun k _ => hShell k)
  have hExact (k : ℕ) : (V k).ExactMomentumSupport (jetEnlargedSamplingRadius D k) := by
    rw [show V k = _ from criticalCanonicalReferenceInput_eq_complex_ofReal D l z hz k]
    exact (HS D (fun k => (l k : ℂ)) zc k r hr.le ((min_le_right _ _).trans (min_le_left _ _))
      (fun i _ => hlC i) (fun i _ => hzC i) (fun i _ => hS i)).1 k le_rfl
  have hS' (k : ℕ) : SourceRGShellBounds D k κ c₁ cΓ (g k) :=
    ⟨⟨(hS k).1.1, referencePlanar_shellControl_mono (hS k).1.2.some hκ.le hκle⟩, (hS k).2⟩
  have hres (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    refine le_trans ?_ (hreserve ζ hζ)
    gcongr
    linarith
  have hBr : 0 ≤ B * r := mul_nonneg hB.le hr.le
  have hsmall : c₁ / cΓ * (B * r) ≤ 1 := by
    have hr' : r ≤ cΓ / (c₁ * B) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      _ ≤ c₁ / cΓ * (B * (cΓ / (c₁ * B))) := by gcongr
      _ = 1 := by field_simp
  have hTurn := x110CanonicalPretrim_quarterTurn_of_control D l z hz hsmallZ
    hκ (zero_lt_one.trans_le hb) hBr hsmall hres hS' hNorm hExact j
  have ht : Tendsto D.A.symm (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) := by
    have hc : ContinuousAt D.A.symm (0 : ℝ × ℝ) := D.A.symm.continuous.continuousAt
    simpa only [map_zero] using hc.tendsto
  have hrot :
      let f (p : ℝ × ℝ) := K.symbol 1 (jetQuadraticLabels 0) (fun _ => D.A.symm p)
      ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), f (-p.2, p.1) = Complex.I * f p := by
    filter_upwards [ht.eventually (x110QuarterTurnAt_germ D j _ hTurn 0)] with p hp
    change K.symbol 1 (jetQuadraticLabels 0) (fun _ => x110QuarterTurn D (D.A.symm p)) =
      (∏ i, referenceWickQuarterTurnLegPhase (jetQuadraticLabels 0 i)) *
        K.symbol 1 (jetQuadraticLabels 0) (fun _ => D.A.symm p) at hp
    simpa only [x110QuarterTurn_apply, D.A.apply_symm_apply,
      coefficientRgReferenceQuadraticWord_adaptedPhases.1] using hp
  refine ⟨?_, ?_⟩
  · have h := hrot.self_of_nhds
    have hpair : (-((0 : ℝ × ℝ).2), (0 : ℝ × ℝ).1) = (0 : ℝ × ℝ) := by
      change (-(0 : ℝ), (0 : ℝ)) = _
      rw [neg_zero]
      rfl
    have hx : K.symbol 1 (jetQuadraticLabels 0) 0 =
        Complex.I * K.symbol 1 (jetQuadraticLabels 0) 0 := by
      simpa only [hpair, map_zero, Pi.zero_def] using h
    have hI : (1 : ℂ) - Complex.I ≠ 0 := by norm_num [Complex.ext_iff]
    exact (mul_eq_zero.mp (show (1 - Complex.I) * K.symbol 1 (jetQuadraticLabels 0) 0 = 0 by
      rw [sub_mul, one_mul, sub_eq_zero]; exact hx)).resolve_left hI
  · have hf := sourceRGGaussianStep_normalize_finiteAt_of_shellControl D g j
      (zero_lt_one.trans_le hb) (hS' j).1.2.some 1 (by simp) (hres 1 (by simp))
      _ hBr hsmall (hNorm j)
    have hFin : K.FiniteAt κ b (infraredScale D.shell (j + 1)) := by
      have hUnit : K.normalize 1 = K := by
        apply JetKernel.ext_value
        funext n a y
        simp [JetKernel.normalize]
      rw [← hUnit, show K = _ from x110CanonicalOutput_eq_complex D l z hz j]
      exact hf
    exact referenceComplexSlope_of_quarterTurn D K
      (hFin.referenceQuadratic_differentiableAt hκ (zero_lt_one.trans_le hb)
        (div_pos D.shell.dStar.property (by positivity)) 0) hrot

/-- The zero-top physical restart has its massless Dirac germ on
every eligible resize. The radius is in canonical quartic units
and is chosen before the member, resize, and depth (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioTaylorZeroSeed_diracV2_on_resizes (support : ℝ) (hsupport : 0 < support) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let E := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val),
            ∀ (u z : ℕ → ℝ), z 0 = 0 → (∀ k, |u k| ≤ r) → (∀ k, |z k| ≤ 1 / 96) →
            ∀ j : ℕ,
              let D := criticalResizeCutoff E cut hcut
              let K := printedFixedRatioTaylorZeroSeedV2 D u z j
              K.symbol 1 (jetQuadraticLabels 0) 0 = 0 ∧
                ∃ c : ℂ, HasFDerivAt
                  (fun q : ℝ × ℝ => K.symbol 1 (jetQuadraticLabels 0) (fun _ => q))
                  (c • D.shell.differential 0) 0 := by
  obtain ⟨S₀, _, C, hS₀, _, _, H⟩ := printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  obtain ⟨S₁, _, B, hS₁, _, hB, HD⟩ := printedPhysicalQuartic_detBounds_on_resizes support hsupport
  obtain ⟨r₀, hr₀, Hdir⟩ :=
    printedFixedRatioTaylor_dirac_of_shellControlV2 C.κ_pos C.c₁_pos C.cΓ_pos
  refine ⟨min S₀ S₁, r₀ / B, lt_min hS₀ hS₁, div_pos hr₀ hB, ?_⟩
  intro W s b P hs i y E cut hcut u z hz hu hsmallZ j D K
  let Δ := |D.A.toLinearEquiv.toLinearMap.det|
  let u₀ := Function.update u 0 0
  let l (k : ℕ) := Δ * u₀ k
  have hΔ : Δ ≤ B := (HD W s b P (hs.trans (min_le_right _ _)) i y cut hcut).2
  have hl (k : ℕ) : |l k| ≤ r₀ := by
    have hk : |u₀ k| ≤ r₀ / B := by
      unfold u₀
      by_cases h : k = 0
      · subst k
        rw [Function.update_self, abs_zero]
        positivity
      · rw [Function.update_of_ne h]
        exact hu k
    rw [show l k = Δ * u₀ k from rfl, abs_mul, abs_of_nonneg (abs_nonneg _)]
    exact (mul_le_mul_of_nonneg_right hΔ (abs_nonneg _)).trans
      (by rw [mul_comm]; exact (le_div_iff₀ hB).mp hk)
  have hShell (k : ℕ) : Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D (fun i => (z i : ℂ)) true k)) C.κ
      (infraredScale D.shell k) C.c₁ C.cΓ) := by
    have hz' : ‖(z k : ℂ)‖ ≤ 1 / 96 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hsmallZ k
    have hg : criticalComplexShells D (fun i => (z i : ℂ)) true k =
        criticalComplexShells D (fun _ => (z k : ℂ)) true k := by
      funext w q
      simp [criticalComplexShells, jetWickAdaptedRunningMultiplier]
    rw [hg]
    exact (H W s b P (hs.trans (min_le_left _ _)) i y cut hcut).2 _ hz' k
  rw [show K = criticalCanonicalReferenceUnrescaled D l z (1 + j) from
    printedFixedRatioTaylorZeroSeedV2_eq_canonical_eraseTop D u z j]
  exact Hdir D l z hz hl hsmallZ hShell (1 + j)

end TiltedIsing.Impl.Reference.GMT17Printed
