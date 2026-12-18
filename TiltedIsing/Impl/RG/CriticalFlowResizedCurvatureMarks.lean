-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowResizedShells
public import TiltedIsing.Impl.RG.CoefficientRgCurvatureTerminalMark
import TiltedIsing.Impl.RG.CoefficientRgCurvatureRestartedReadout
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPropositionFour
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksConvex
import Mathlib.Tactic

/-! # One-shell curvature changes on the selected native chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- For the canonical scalar recursion on the selected native chart, the terminal marked derivative has the curvature gain
`C * e * s₀ * (2/3)^j`. The cutoff ceiling, radius and constant are
chosen before the chart, scalar history and terminal shell. The
derivative is of the full normalized sampled output
(§5.4.2 [`sec:critical-flow`]). -/
private theorem physicalPacketFour_terminalCurvatureMark_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (l : ℕ → ℂ) (e : ℝ), 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ j (t : ℝ), t ∈ Set.Icc 0 1 → ∃ v : JetFlowLocalVector,
              HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l
                (criticalComplexScalarHistory D l) j j (u : ℂ)) v (Set.Icc 0 1) t ∧
              ‖v‖ ≤ C * e * (D.shell.dStar.val * (2 / 3 : ℝ) ^ j) := by
  obtain ⟨α, S, κ₀, c₁, cΓ, γ, e₀, Cscalar, hα, hS, hκ₀, hc₁, hcΓ, _, he₀, hCscalar, hchart⟩ :=
    physicalPacketFour_curvatureShells_on_resizes support hsupport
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
  intro W s b P hs i y base cut hcut D l e he her hl j t ht
  obtain ⟨hscalar, hshell⟩ := hchart W s b P (hs.trans (min_le_left _ _)) i y cut hcut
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
  have hstar : D.shell.dStar.val ≤ s.val := by
    refine hcut.trans ?_
    change (P.O i y).shell.dStar.val / 2 ≤ s.val
    have hOuter : (P.O i y).shell.dStar = s := (P.chart i y).1
    rw [hOuter]
    linarith only [s.property]
  have hhalf : d ≤ 1 / 2 := by
    refine hdj.trans ((mul_le_of_le_one_right D.shell.dStar.property.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_)
    exact hstar.trans (hs.trans (min_le_right _ _))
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

private noncomputable def resizedCurvatureShell_mono
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ s c G c' G' : ℝ} (T : JetKernelTreeShellControl g κ s c G)
    (hc : c ≤ c') (hG : G ≤ G') : JetKernelTreeShellControl g κ s c' G' :=
  { T with
    line_pos := T.line_pos.trans_le hc
    gram_pos := T.gram_pos.trans_le hG
    left_bound := fun l => (T.left_bound l).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hG T.scale_pos.le))
        (pow_nonneg T.scale_pos.le _))
    right_bound := fun l => (T.right_bound l).trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hG T.scale_pos.le))
        (pow_nonneg T.scale_pos.le _))
    line_bound := fun l m => (T.line_bound l m).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg T.scale_pos.le _))
        T.scale_pos.le) }

/-- The signed complex curvature pencil gives a nonterminal derivative
bound on the selected native chart. The constants precede the cutoff,
chart point, quartic history, marked shell and terminal shell. The suffix
has (n) steps before its terminal normalized readout (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
private theorem physicalPacketFour_nonterminalCurvatureMark_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r K : ℝ, 0 < S ∧ 0 < r ∧ 0 < K ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (l : ℕ → ℂ) (e : ℝ), 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ k n (t : ℝ), t ∈ Set.Icc 0 1 → ∃ v : JetFlowLocalVector,
              HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l
                (criticalComplexScalarHistory D l) (k + 1 + n) k (u : ℂ)) v (Set.Icc 0 1) t ∧
              ‖v‖ ≤ K * e * (D.shell.dStar.val * (2 / 3 : ℝ) ^ k) * jetFlowDecay ^ n := by
  let referenceSampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨α, S, κ₀, c₁, Γ₀, γ, e₀, B, hα, hS, hκ₀, hc₁, hΓ₀, _, he₀, hB, hchart⟩ :=
    physicalPacketFour_curvatureShells_on_resizes support hsupport
  let Γ := max Γ₀ γ
  have hΓ : 0 < Γ := hΓ₀.trans_le (le_max_left _ _)
  obtain ⟨cκ, hcκ, hchoose⟩ := jetFlow_choose_calculus_constants
  let κ := min κ₀ cκ
  obtain ⟨C, hκ, hc, hCg, bounds⟩ :=
    hchoose ⟨κ, lt_min hκ₀ hcκ⟩ (min_le_right _ _) (2 * c₁) (2 * Γ)
      (by positivity) (by positivity)
  let M := C.cR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 + 2)
  let Kₐ := C.C₁ * C.CLoc ^ 2 * C.ε₀
  let Kₓ := C.CLoc + Kₐ
  let Pmax := 1 + Kₐ + M * Kₓ
  let K := 2 * M * Kₓ * C.calculusMemoryConstant
  let r := min (min e₀ C.ε₀)
    (min (min (Real.sqrt (α / B)) B⁻¹) (3 * C.cS * C.ε₀ / Pmax))
  have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₁ : 0 ≤ C.C₁ := by
    unfold JetFlowConstants.C₁
    have hCR : 0 ≤ C.cR := zero_le_one.trans bounds.cR_ge_one
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCR) (div_nonneg C.c₁_pos.le C.cΓ_pos.le))
      (sub_nonneg.mpr hq.le)
  have hCLoc : 0 < C.CLoc := by
    have hρ := zero_lt_one.trans_le C.rho_ge_one
    unfold JetFlowConstants.CLoc
    positivity
  have hKₐ : 0 ≤ Kₐ := by dsimp [Kₐ]; positivity [C.epsilon_pos]
  have hKₓ : 0 < Kₓ := add_pos_of_pos_of_nonneg hCLoc hKₐ
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hCR : 0 < C.cR := zero_lt_one.trans_le bounds.cR_ge_one
  have hM : 0 < M := by dsimp [M]; positivity
  have hPmax : 0 < Pmax := by dsimp [Pmax]; positivity
  have hMemory := (jetFlowConstants_calculusMemoryConstant_bounds C).1
  have hK : 0 < K := by dsimp [K]; positivity
  have hr : 0 < r := lt_min (lt_min he₀ C.epsilon_pos)
    (lt_min (lt_min (Real.sqrt_pos.mpr (div_pos hα hB)) (inv_pos.mpr hB))
      (div_pos (by positivity [C.cS_pos, C.epsilon_pos]) hPmax))
  refine ⟨min S (1 / 2), r, K, lt_min hS (by norm_num), hr, hK, ?_⟩
  intro W s b P hs i y base cut hcut D l e he her hl k n t ht
  let z := criticalComplexScalarHistory D l
  obtain ⟨hscalar, hshell⟩ := hchart W s b P (hs.trans (min_le_left _ _)) i y cut hcut
  have heC : e ≤ C.ε₀ := her.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hze i : ‖z i‖ ≤ e := by
    have hbnd := hscalar l e he (her.trans ((min_le_left _ _).trans (min_le_left _ _))) hl i
    have heB : e ≤ B⁻¹ :=
      her.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hBe : e * B ≤ 1 := (le_div_iff₀ hB).mp (by simpa only [one_div] using heB)
    exact hbnd.trans (by nlinarith [mul_le_mul_of_nonneg_right hBe he])
  have hzα i : ‖z i‖ ≤ α := by
    refine (hscalar l e he (her.trans ((min_le_left _ _).trans (min_le_left _ _))) hl i).trans ?_
    have hrad : e ≤ Real.sqrt (α / B) :=
      her.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hsq := pow_le_pow_left₀ he hrad 2
    rw [Real.sq_sqrt (div_nonneg hα.le hB.le)] at hsq
    exact (mul_le_mul_of_nonneg_left hsq hB.le).trans_eq (by field_simp)
  have hκ' : C.κ ≤ κ₀ := by rw [hκ]; exact min_le_left _ _
  have hline : C.c₁ / 2 = c₁ := by rw [hc]; ring
  have hgram : C.cΓ / 2 = Γ := by rw [hCg]; ring
  let g i := sourceRGShellPairing D (criticalComplexShells D z false i)
  let g₀ i := sourceRGShellPairing D (criticalComplexShells D z true i)
  let Δg := sourceRGShellPairing D
    (fun w q => criticalComplexShells D z false k w q - criticalComplexShells D z true k w q)
  let d := ‖(infraredScale D.shell k : ℂ) / criticalComplexCumulativeNormalization z (k - 1)‖
  let j := k + 1 + n
  let H := criticalComplexCurvatureHistory l z j
  let G := jetKernelCanonicalIntegration g
  let Z := JetKernel.zero D.shell.p
  let I := G.irrelevantFlow D.shell H Z k
  let a := C.C₁ * (C.CLoc * e) ^ 2
  let x := C.CLoc * e + a
  let ζ := 1 + z (k + 1)
  obtain ⟨_, hRef, hDiff, hd, hdj⟩ := hshell z hzα k
  have hstar : D.shell.dStar.val ≤ s.val := by
    refine hcut.trans ?_
    change (P.O i y).shell.dStar.val / 2 ≤ s.val
    have hOuter : (P.O i y).shell.dStar = s := (P.chart i y).1
    rw [hOuter]
    linarith only [s.property]
  have hhalf : d ≤ 1 / 2 := by
    refine hdj.trans ((mul_le_of_le_one_right D.shell.dStar.property.le
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ?_)
    exact hstar.trans (hs.trans (min_le_right _ _))
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    dsimp only [ζ]
    rw [add_sub_cancel_left]
    exact (hze _).trans (heC.trans (C.epsilon_le.trans (min_le_left _ _)))
  have hnorm : H.normalization k = ζ := by
    change (if k < j then 1 + z (k + 1) else 1) = ζ
    rw [ite_eq_left (show k < j by dsimp [j]; omega)]
  have hOrd i : JetKernelTreeShellControl (g i) C.κ (infraredScale D.shell i) C.c₁ C.cΓ := by
    let T := Classical.choice (((hshell z hzα i).1.gram_mono (le_max_left _ _ : Γ₀ ≤ Γ)).1.2)
    exact resizedCurvatureShell_mono (Classical.choice (coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le hκ'))
      (by rw [hc]; linarith) (by rw [hCg]; linarith)
  have hReference i : JetKernelTreeShellControl (g₀ i) C.κ (infraredScale D.shell i) (C.c₁ / 2) (C.cΓ / 2) := by
    rw [hline, hgram]
    let T := Classical.choice (((hshell z hzα i).2.1.gram_mono (le_max_left _ _ : Γ₀ ≤ Γ)).1.2)
    exact Classical.choice (coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le hκ')
  have hΔ := sourceRGShellBounds_sub_of_normalizedCurvature hd
    (criticalComplexShells D z false k) (criticalComplexShells D z true k)
    (hDiff.gram_mono (le_max_right _ _ : γ ≤ Γ))
  have hΔ' : JetKernelTreeShellControl Δg C.κ (infraredScale D.shell k)
      (d * (C.c₁ / 2)) (d * (C.cΓ / 2)) := by
    rw [hline, hgram]
    let T := Classical.choice hΔ.1.2
    exact Classical.choice (coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le hκ')
  have hIr : I.IsIrrelevant := G.irrelevantFlow_isIrrelevant D.shell H Z k
  have hIk : G.irrelevantFlow D.shell (criticalComplexCurvatureHistory l z k) Z k = I := by
    exact canonicalIrrelevantFlow_congr_prefix D.shell Z k (g := g) (g' := g)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => by
        change (if i < k then 1 + z (i + 1) else 1) = (if i < j then 1 + z (i + 1) else 1)
        rw [ite_eq_left hi, ite_eq_left (hi.trans (show k < j by dsimp [j]; omega))])
  obtain ⟨hI₀, hV₀⟩ := coefficientRgCurvaturePrefix_of_calculusBounds C bounds D g l z k e he heC
    (fun i _ => hl i) (fun i _ => hze i) (fun i _ => hOrd i)
  rw [← coefficientRgReferenceSampler_flow, hIk] at hI₀
  have hV : ((JetKernel.localize D.shell.p (infraredScale D.shell k) (H.localCoefficients k)).add I).normAt
      C.κ C.ρ (infraredScale D.shell k) ≤ ENNReal.ofReal x := by
    change ((JetKernel.localize D.shell.p (infraredScale D.shell k) _).add
      (@JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _ G D.shell
        (criticalComplexCurvatureHistory l z k) Z k)).normAt _ _ _ ≤ _ at hV₀
    rwa [← coefficientRgReferenceSampler_flow, hIk] at hV₀
  have ha : 0 ≤ a := mul_nonneg hC₁ (sq_nonneg _)
  have hx : 0 ≤ x := add_nonneg (mul_nonneg hCLoc.le he) ha
  have hsmall : (C.c₁ / C.cΓ) * x ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left _ (div_pos C.c₁_pos C.cΓ_pos).le)
      (jetFlowConstants_inputRadius_small C bounds.cR_ge_one).le
    simpa only [x, a, mul_zero, zero_add, add_zero] using
      jetFlowConstants_input_norm_radius C e 0 he heC le_rfl (by positivity [C.cS_pos]) k
  obtain ⟨U, hU, hUb, hUd⟩ := coefficientRgCurvatureRestart_of_shellControl C bounds D.shell k
    (coefficientRgReferenceSampler_valid D (k + 1)) (g₀ k) Δg ζ (H.localCoefficients k) I
    hd hhalf hx ha hζ (hReference k) hΔ' hsmall hIr hI₀ hV
  have ha' : a ≤ Kₐ * e := by
    calc
      a = (C.C₁ * C.CLoc ^ 2) * (e * e) := by dsimp [a]; ring
      _ ≤ (C.C₁ * C.CLoc ^ 2) * (C.ε₀ * e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right heC he) (mul_nonneg hC₁ (sq_nonneg _))
      _ = Kₐ * e := by dsimp [Kₐ]; ring
  have hx' : x ≤ Kₓ * e := by dsimp [x, Kₓ]; rw [add_mul]; exact add_le_add_right ha' _
  have hU' u (hu : ‖u‖ ≤ d⁻¹) : ‖U u‖ ≤ 3 * C.cS * C.ε₀ := by
    refine (hUb u hu).trans ?_
    have hbnd : e ≤ 3 * C.cS * C.ε₀ / Pmax :=
      her.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmax := (le_div_iff₀ hPmax).mp hbnd
    have hsum := add_le_add ha' (mul_le_mul_of_nonneg_left hx' hM.le)
    change a + M * x ≤ _
    dsimp [Pmax] at hmax
    nlinarith only [hmax, hsum, he]
  have hpencil (u : ℂ) : (g₀ k).perturb Δg u = jetPropagatorMarkConvex (g₀ k) (g k) u := by
    have hp : g k = (g₀ k).perturb Δg 1 :=
      sourceRGShellPairing_eq_curvaturePencil_of_bounds _ _ hRef hΔ
    apply jetPropagatorMark_pairing_ext
    funext i i'
    rw [jetPropagatorMarkConvex_value, hp]
    simp only [JetKernelOneStepPairingData.perturb, one_mul]
    ring
  obtain ⟨v, hv, hvb⟩ := hUd t ht
  obtain ⟨w, hw, hwb⟩ := coefficientRgCurvatureReadout_hasDerivWithinAt_of_restart C bounds D l z k n
    (fun i => (hl i).trans heC) (fun i => (hze i).trans heC)
    (fun i => resizedCurvatureShell_mono (hReference i) (by linarith [C.c₁_pos]) (by linarith [C.cΓ_pos]))
    hd hhalf U (fun u hu => by
      rw [hU u hu, hpencil, ← hnorm, coefficientRgReferenceSampler_trim]
      have hIF := coefficientRgReferenceSampler_flow D G H Z k
      unfold JetKernelIntegration.flowInput
      rw [← hIF]) hU' t ht v hv
  refine ⟨w, hw, hwb.trans ?_⟩
  have hpow : 0 ≤ jetFlowDecay ^ n := pow_nonneg (Real.rpow_nonneg (by norm_num) _) _
  calc
    _ ≤ C.calculusMemoryConstant * jetFlowDecay ^ n * (2 * d * (M * x)) :=
      mul_le_mul_of_nonneg_left hvb (mul_nonneg hMemory.le hpow)
    _ = (2 * M * C.calculusMemoryConstant * jetFlowDecay ^ n) * (x * d) := by ring
    _ ≤ (2 * M * C.calculusMemoryConstant * jetFlowDecay ^ n) *
        ((Kₓ * e) * (D.shell.dStar.val * (2 / 3 : ℝ) ^ k)) := by
      gcongr
    _ = _ := by dsimp [K]; ring

/-- All curvature marks on the selected native chart are bounded
by the same coefficient and decay profile, with the terminal field
ratio included at every scale. This discharges the marked-shell input
of `sourceCriticalComplexNonreferenceBeta_le_of_shellMarks` on that
chart (§5.4.2 [`sec:critical-flow`]). -/
theorem physicalPacketFour_curvatureMarks_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
          let D := criticalResizeCutoff base cut hcut
          ∀ (l : ℕ → ℂ) (e : ℝ), 0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
            ∀ j k, k ≤ j → ∀ (t : ℝ), t ∈ Set.Icc 0 1 → ∃ v : JetFlowLocalVector,
              HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l
                (criticalComplexScalarHistory D l) j k (u : ℂ)) v (Set.Icc 0 1) t ∧
              ‖v‖ ≤ C * e * (jetFlowDecay ^ (j - k) * (D.shell.dStar.val * (2 / 3 : ℝ) ^ k)) := by
  obtain ⟨S₀, r₀, C₀, hS₀, hr₀, hC₀, hterminal⟩ := physicalPacketFour_terminalCurvatureMark_on_resizes support hsupport
  obtain ⟨S₁, r₁, C₁, hS₁, hr₁, hC₁, hnonterminal⟩ := physicalPacketFour_nonterminalCurvatureMark_on_resizes support hsupport
  have hq : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  let C := max C₀ (C₁ / jetFlowDecay)
  refine ⟨min S₀ S₁, min r₀ r₁, C, lt_min hS₀ hS₁, lt_min hr₀ hr₁,
    hC₀.trans_le (le_max_left _ _), ?_⟩
  intro W s b P hs i y base cut hcut D l e he her hl j k hj t ht
  obtain rfl | hlt := hj.eq_or_lt
  · obtain ⟨v, hv, hvb⟩ := hterminal W s b P (hs.trans (min_le_left _ _)) i y cut hcut l e he (her.trans (min_le_left _ _)) hl k t ht
    refine ⟨v, hv, hvb.trans ?_⟩
    rw [Nat.sub_self, pow_zero, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
      (by positivity [D.shell.dStar.property])
  · let n := j - (k + 1)
    have heq : k + 1 + n = j := Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
    have hjk : j - k = n + 1 := by omega
    obtain ⟨v, hv, hvb⟩ := hnonterminal W s b P (hs.trans (min_le_right _ _)) i y cut hcut l e he (her.trans (min_le_right _ _)) hl k n t ht
    change HasDerivWithinAt (fun u : ℝ => criticalComplexCurvaturePath D l
      (criticalComplexScalarHistory D l) (k + 1 + n) k (u : ℂ)) v (Set.Icc 0 1) t at hv
    rw [heq] at hv
    change ‖v‖ ≤ C₁ * e * (D.shell.dStar.val * (2 / 3 : ℝ) ^ k) * jetFlowDecay ^ n at hvb
    refine ⟨v, hv, hvb.trans ?_⟩
    calc
      _ = (C₁ / jetFlowDecay) * e * (jetFlowDecay ^ (n + 1) * (D.shell.dStar.val * (2 / 3 : ℝ) ^ k)) := by
        rw [pow_succ]
        field_simp [hq.ne']
      _ ≤ _ := by
        rw [hjk]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
          (by positivity [D.shell.dStar.property])

end TiltedIsing.Impl.RG.Packet3
