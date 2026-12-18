-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCurvatureTerminalMark
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightSmallOuterComplexShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgCausalCurvatureMark
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPropositionFour
import Mathlib.Tactic

/-! # The terminal curvature estimate on the equal-weight HMSOS chart -/

public section

namespace TiltedIsing.Impl.RG

open Dimers
open scoped ENNReal

/-- For the canonical scalar recursion on the equal-weight physical
chart, the terminal marked derivative has the curvature gain
`C * e * s₀ * (2/3)^j`. The cutoff ceiling, radius and constant are
chosen before the chart, scalar history and terminal shell. The
derivative is of the full normalized sampled output
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem hmsosEqualWeight_terminalCurvatureMark_of_witness
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData honeycombUnitWeights)) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ {c : ℝ} (A : HmsosEqualWeightMovingSourceClass c),
        A.witness = W → A.b ≤ 1 → A.s.val ≤ S →
        ∀ (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData),
          let P := sourceFastSetup A.fastFamily y
          D.shell.dStar = A.s →
          (∀ k, D.shell.D k = physicalDressedDispersion P k) →
          (∀ q, D.A q = physicalDispersionCoordinateMap P q) →
          (∀ q, D.shell.chi q = P.chi q) →
          ∀ (l : ℕ → ℂ) (e : ℝ), 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ j (t : ℝ), t ∈ Set.Icc 0 1 → ∃ v : JetFlowLocalVector,
              HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l
                (criticalComplexScalarHistory D l) j j (u : ℂ)) v (Set.Icc 0 1) t ∧
              ‖v‖ ≤ C * e * (A.s.val * (2 / 3 : ℝ) ^ j) := by
  obtain ⟨α, S, κ₀, c₁, cΓ, γ, e₀, Cscalar, hα, hS, hκ₀, hc₁, hcΓ, _, he₀, hCscalar, hchart⟩ :=
    hmsosEqualWeight_smallOuterComplexShells_of_witness W
  let Γ := max cΓ γ
  have hΓ : 0 < Γ := hcΓ.trans_le (le_max_left _ _)
  obtain ⟨κ, ρ, r₀, K, hκ, hκ₀', hρ, hr₀, hK, hreserve, hinput⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hΓ
  obtain ⟨CL, hCL, hterminal⟩ := coefficientRgCurvaturePath_terminalDerivative_of_inputBound hκ
  let α₀ := min α (1 / 96)
  let r := min (min e₀ r₀) (min (Real.sqrt (α₀ / Cscalar)) ((Γ / c₁) / K))
  let C := 2 * (CL * ρ⁻¹ ^ 2) *
    (4 * jetKernelOneStepSelfConstant * (Real.sqrt (2 * Γ) / ρ) ^ 2 + 2) * K
  have hρpos := zero_lt_one.trans_le hρ
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hα₀ : 0 < α₀ := lt_min hα (by norm_num)
  have hr : 0 < r := lt_min (lt_min he₀ hr₀) (lt_min
    (Real.sqrt_pos.mpr (div_pos hα₀ hCscalar)) (div_pos (div_pos hΓ hc₁) hK))
  refine ⟨min S (1 / 2), r, C, lt_min hS (by norm_num), hr, hC, ?_⟩
  intro c A hW hb hs y D P hscale hsymbol hmap hchi l e he her hl j t ht
  obtain ⟨hscalar, hshell⟩ := hchart A hW hb (hs.trans (min_le_left _ _)) y D hscale hsymbol hmap hchi
  let z := criticalComplexScalarHistory D l
  have hz (k : ℕ) : ‖z k‖ ≤ α₀ := by
    refine (hscalar l e he (her.trans ((min_le_left _ _).trans (min_le_left _ _))) hl k).trans ?_
    have hr' := her.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hsq := pow_le_pow_left₀ he hr' 2
    rw [Real.sq_sqrt (div_nonneg hα₀.le hCscalar.le)] at hsq
    exact (mul_le_mul_of_nonneg_left hsq hCscalar.le).trans_eq (by field_simp)
  have hzα k : ‖z k‖ ≤ α := (hz k).trans (min_le_left _ _)
  have hz96 k : ‖z k‖ ≤ 1 / 96 := (hz k).trans (min_le_right _ _)
  let μ := (infraredScale D.shell j : ℂ) / criticalComplexCumulativeNormalization z (j - 1)
  let d := ‖μ‖
  let x := K * e
  obtain ⟨_, hRef, hDiff, hd, hdj⟩ := hshell z hzα j
  have hhalf : d ≤ 1 / 2 := hdj.trans ((mul_le_of_le_one_right A.s.property.le
    (pow_le_one₀ (by norm_num) (by norm_num))).trans (hs.trans (min_le_right _ _)))
  have hsmall : (c₁ / Γ) * x ≤ 1 := by
    have he' : e ≤ (Γ / c₁) / K := her.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hx' : x ≤ Γ / c₁ := by
      dsimp only [x]
      rw [mul_comm]
      exact (le_div_iff₀ hK).mp he'
    exact (mul_le_mul_of_nonneg_left hx' (div_nonneg hc₁.le hΓ.le)).trans_eq (by field_simp)
  have hζ : ‖(1 + z (j + 1)) - 1‖ ≤ 1 / 96 := by simpa using hz96 (j + 1)
  have htermreserve := hreserve (1 + z (j + 1)) hζ
  have htermreserve' : 1 / Real.sqrt (2 * ‖1 + z (j + 1)‖) +
      4 * (Real.sqrt (2 * Γ) / ρ) ≤ 1 := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity : 0 ≤ 2 * ‖1 + z (j + 1)‖)]
    exact htermreserve
  have shrink {k : ℕ} {g : Fin 2 → ℝ × ℝ → ℂ} {L G : ℝ}
      (h : SourceRGShellBounds D k κ₀ L G g) : SourceRGShellBounds D k κ L G g := by
    obtain ⟨⟨hSupp, ⟨T⟩⟩, hSm⟩ := h
    exact ⟨⟨hSupp, coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le hκ₀'⟩, hSm⟩
  have hRef' := shrink (hRef.gram_mono (le_max_left _ _ : cΓ ≤ Γ))
  have hDiff' := shrink (sourceRGShellBounds_sub_of_normalizedCurvature hd
    (criticalComplexShells D z false j) (criticalComplexShells D z true j)
    (hDiff.gram_mono (le_max_right _ _ : γ ≤ Γ)))
  have hV := hinput D l z j (fun k => sourceRGShellPairing D (criticalComplexShells D z false k))
    e he (her.trans ((min_le_left _ _).trans (min_le_right _ _))) (fun k _ => hl k)
    (fun k _ => hz96 k) (fun k _ => ((hshell z hzα k).1.gram_mono (le_max_left _ _ : cΓ ≤ Γ)).1.2)
  have hx : 0 ≤ x := mul_nonneg hK.le he
  obtain ⟨v, hv, hnorm⟩ := hterminal D l z j hρ hd hhalf hx hRef' hDiff' hζ htermreserve' hsmall hV t ht
  have hlinear := jetPropagatorMark_oneStep_envelope_linear (CL * ρ⁻¹ ^ 2)
    jetKernelOneStepSelfConstant (Real.sqrt (2 * Γ) / ρ) (c₁ / Γ) x (by positivity) hx hsmall
  refine ⟨v, hv, hnorm.trans ((mul_le_mul_of_nonneg_left hlinear (by positivity : 0 ≤ 2 * d)).trans ?_)⟩
  calc
    _ = C * e * d := by dsimp [C, x]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdj (mul_nonneg hC.le he)

end TiltedIsing.Impl.RG
