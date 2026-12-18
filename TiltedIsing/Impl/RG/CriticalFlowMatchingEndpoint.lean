-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
import TiltedIsing.Impl.RG.CoefficientRgEndpointCompensation
import TiltedIsing.Impl.RG.JetKernelSelfLocalCongruence
import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import Mathlib.Tactic

/-! # The quadratic compensator at the cutoff correction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

private theorem packetFour_compensatingKernel_degree
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (y : PhysicalChartParameter)
    {n : ℕ} (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    (JetKernel.localize p s (coefficientRgCompensatingJet y)).value n a x = 0 := by
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum,
    jetLocalQuadratic_value_of_ne _ _ _ _ hn, coefficientRgCompensatingJet,
    jetLocalQuartic_zero_value, Finset.sum_const_zero, add_zero]

/-- A contracted unary term has at least four input fields. Adding the
quadratic compensator therefore changes only the carry and the terms
with at least two inputs. -/
theorem physicalPacketFour_selfPart_compensated_eq
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ)
    (U : JetKernel p) (s : ℝ) (y : PhysicalChartParameter) :
    (jetKernelCanonicalIntegration g).selfPart j (coefficientRgCompensatedInitialInteraction U s y) =
      (jetKernelCanonicalIntegration g).selfPart j U := by
  apply JetKernel.ext_value
  funext n a x
  apply tsum_congr
  intro z
  let J := JetKernel.localize p s (coefficientRgCompensatingJet y)
  change (JetKernel.oneStepColorContraction (g j) 1 z.datum (fun _ => U.add J)).value n a x =
    (JetKernel.oneStepColorContraction (g j) 1 z.datum (fun _ => U)).value n a x
  have hlength (i : Fin 1) : (z.datum.family.words i).length ≠ 2 := by
    rw [show i = 0 from Subsingleton.elim _ _,
      jetKernelOneStep_single_word_length z.datum.family]
    change z.datum.pairs + z.datum.pairs + z.datum.external ≠ 2
    have hp : 0 < z.datum.pairs := z.pairs_pos
    have hn : 2 ≤ z.datum.external := z.datum.nonconstant
    omega
  have hMask : jetKernelOneStepMaskedInput z.datum.family z.datum.mask (fun _ => U.add J) =
      jetKernelOneStepMaskedInput z.datum.family z.datum.mask (fun _ => U) := by
    funext i l c
    unfold jetKernelOneStepMaskedInput
    split_ifs
    · change U.value _ l c + J.value _ l c = U.value _ l c
      rw [packetFour_compensatingKernel_degree p s y (hlength i), add_zero]
    · rfl
  by_cases hn : n = z.datum.external
  · subst n
    simp only [JetKernel.oneStepColorContraction_value, hMask]
  · dsimp only [JetKernelOneStepColorDatum.external] at hn
    simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, dite_eq_right hn]

/-- The native corrected endpoint minus the explicit compensator has a
linear cost in the original interaction and a quadratic branching cost
in the compensated input. The bound is on the full kernel, before taking
the matching jets (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_correctedRemainder_le_of_outerNorms
    (O : AdaptedInfraredCutoffData) (U : JetKernel O.shell.p) (y : PhysicalChartParameter)
    {κ ρ c₁ cΓ d x : ℝ}
    (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) c₁ cΓ)
    (hρ : 0 < ρ) (hReserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hd : 0 ≤ d) (hx : 0 ≤ x) (hSmall : (c₁ / cΓ) * x ≤ 1) :
    let s := infraredScale O.shell 0
    let J := JetKernel.localize O.shell.p s (coefficientRgCompensatingJet y)
    let V := coefficientRgCompensatedInitialInteraction U s y
    U.normAt κ ρ s ≤ ENNReal.ofReal d →
    V.normAt κ ρ s ≤ ENNReal.ofReal x →
    ((physicalNativeUVBulkKernel O V).add (J.smul (-1))).normAt κ ρ (s / 2) ≤
      ENNReal.ofReal ((4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2) * d +
        2 * (c₁ / cΓ) * x^2) := by
  intro s J V hU hV
  let g := fun _ : ℕ => sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let G := jetKernelCanonicalIntegration g
  let N := fun K : JetKernel O.shell.p => K.normalize 1
  have hN (K : JetKernel O.shell.p) : N K = K := by
    apply JetKernel.ext_value
    funext n a z
    simp [N, JetKernel.normalize]
  have hSelf : G.selfPart 0 V = G.selfPart 0 U :=
    physicalPacketFour_selfPart_compensated_eq g 0 U s y
  have hEq : (physicalNativeUVBulkKernel O V).add (J.smul (-1)) =
      ((N U).add (N (G.selfPart 0 U))).add (N (G.branchingPart 0 V)) := by
    rw [hN, hN, hN, ← hSelf]
    apply JetKernel.ext_value
    funext n a z
    change (U.value n a z + J.value n a z + (G.selfPart 0 V).value n a z +
      (G.branchingPart 0 V).value n a z) + (-1) * J.value n a z = _
    simp only [JetKernel.add]
    ring
  have hs : 0 < s := P.scale_pos
  have hζ : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hR : (2 * ‖(1 : ℂ)‖)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 := by
    simpa only [norm_one, mul_one] using hReserve
  have hOne := P.oneStepEstimate ρ (1 / 96) 1 hρ le_rfl
  let m := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
  have hm : 0 ≤ m := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
  have hCarry : (N U).normAt κ ρ (s / 2) ≤ ENNReal.ofReal (4 * d) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact (U.rawCarry_normAt_halve_le P.kappa_nonneg hρ.le hs 1 hζ).trans
      (mul_le_mul_right hU _)
  have hUnary : (N (G.selfPart 0 U)).normAt κ ρ (s / 2) ≤ ENNReal.ofReal (m * d) := by
    rw [ENNReal.ofReal_mul hm]
    exact ((N (G.selfPart 0 U)).normAt_half_le_pretrimNorm κ ρ s P.kappa_nonneg hs.le).trans
      ((G.selfPart_pretrimNorm_le_of_oneStepNormEstimate 0 κ ρ s c₁ cΓ
        jetKernelOneStepSelfConstant (1 / 96) 1 hOne hζ hR U).trans (mul_le_mul_right hU _))
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg P.line_pos.le P.gram_pos.le
  have hBranch : (N (G.branchingPart 0 V)).normAt κ ρ (s / 2) ≤
      ENNReal.ofReal (2 * (c₁ / cΓ) * x^2) :=
    ((N (G.branchingPart 0 V)).normAt_half_le_pretrimNorm κ ρ s P.kappa_nonneg hs.le).trans
      (G.branchingPart_quadratic_bound_of_oneStepNormEstimate 0 κ ρ s c₁ cΓ
        jetKernelOneStepSelfConstant (1 / 96) 1 hOne hζ hR V x hx hV hlam hSmall)
  have hFirst : ((N U).add (N (G.selfPart 0 U))).normAt κ ρ (s / 2) ≤
      ENNReal.ofReal (4 * d) + ENNReal.ofReal (m * d) :=
    (JetKernel.add_normAt_le _ _ _ _ _ (half_pos hs).le).trans (add_le_add hCarry hUnary)
  rw [hEq]
  calc
    _ ≤ (ENNReal.ofReal (4 * d) + ENNReal.ofReal (m * d)) +
        ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) :=
      (JetKernel.add_normAt_le _ _ _ _ _ (half_pos hs).le).trans (add_le_add hFirst hBranch)
    _ = _ := by
      have h₄ : 0 ≤ 4 * d := mul_nonneg (by norm_num) hd
      have hmd : 0 ≤ m * d := mul_nonneg hm hd
      rw [← ENNReal.ofReal_add h₄ hmd, ← ENNReal.ofReal_add (add_nonneg h₄ hmd)
        (mul_nonneg (mul_nonneg two_pos.le hlam) (sq_nonneg x))]
      congr 1
      dsimp [m]
      ring

end TiltedIsing.Impl.RG.Packet3
