-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgQuadraticBetaHistory
import TiltedIsing.Impl.RG.JetKernelHistoryLocalIdentification
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic

/-! # Signed beta comparison along the quadratic segment -/

public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped ENNReal Topology

variable [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
  (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
  (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
  (H : JetKernelPrescribedHistory) (j : ℕ)
  (S : ∀ h, h ≤ j → JetKernelTreeShellControl (g h) C.κ (infraredScale D h) C.c₁ C.cΓ)
  (hd : ∀ h, h ≤ j → JetSamplingKernel.Valid D (h + 1))
  (htrim : ∀ h, h ≤ j → ∀ K : JetKernel p,
    (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D (h + 1)) ≤
      ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
  (hread : ∀ K : JetKernel p, K.FiniteAt C.κ C.ρ (infraredScale D j / 2) →
    ENNReal.ofReal ((K.localReadout (infraredScale D j / 2)).magnitude : ℝ) ≤
      ENNReal.ofReal (C.CL * C.ρ⁻¹ ^ 2) * K.normAt C.κ C.ρ (infraredScale D j / 2))

include bounds S hd htrim hread

set_option backward.isDefEq.respectTransparency false in
/-- Changing the quadratic history at fixed quartic input and
normalization pays a factor of the actual history amplitude. This is a
difference of the signed contracted readouts with zero initial remainder,
uniform in the terminal scale (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgSampledBeta_quadraticDifference_le
    {e : ℝ} (he : 0 ≤ e) (heC : e ≤ C.ε₀)
    (M : Fin (j + 1) → JetFlowLocalVector) (hM : ∀ k, (M k).2.2 = 0)
    (hlocal : ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ h, h ≤ j →
      (((jetFlowHistoryAdd H j (fun k => ((t : ℂ) • M k, 0))).localCoefficients h).magnitude : ℝ) ≤ e)
    (hz : ∀ h, h ≤ j → ‖H.normalization h - 1‖ ≤ e) :
    let G := jetKernelCanonicalIntegration g
    let H₁ := jetFlowHistoryAdd H j (fun k => (M k, 0))
    ‖jetFlowLocalEncode (jetFlowBetaFromWithSampling G D H₁ (JetKernel.zero p) j) -
      jetFlowLocalEncode (jetFlowBetaFromWithSampling G D H (JetKernel.zero p) j)‖ ≤
      (C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) * (C.CLoc + C.C₁ * C.CLoc ^ 2 * C.ε₀) * C.CLoc) *
        e * ∑ k : Fin (j + 1), jetFlowDecay ^ (j - k.val) * ‖M k‖ := by
  classical
  intro G H₁
  let E := JetKernelTreeFlowSpace p C D 0
  let X := JetFlowVariables E j
  let v : X := (0, fun k => (M k, 0))
  let J := Complex.ofRealCLM.smulRight v
  let Ht (t : ℝ) := jetFlowHistoryAdd H j (fun k => ((t : ℂ) • M k, 0))
  let F (t : ℝ) := jetFlowLocalEncode (jetFlowBetaFromWithSampling G D (Ht t) (JetKernel.zero p) j)
  let B (t : ℝ) := jetKernelFiniteHistoryBetaMap C g D (Ht t) j S hd htrim hread
  let L := C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ)
  let R := C.CLoc + C.C₁ * C.CLoc ^ 2 * C.ε₀
  have hN t : (Ht t).normalization = H.normalization := by
    funext k
    simp [Ht, jetFlowHistoryAdd]
  have hbase : ‖(0 : E)‖ ≤ 3 * C.cS * C.ε₀ := by
    rw [norm_zero]
    positivity [C.cS_pos, C.epsilon_pos]
  have hζ t h (hh : h ≤ j) : ‖(Ht t).normalization h - 1‖ ≤ e := by
    rw [hN t]
    exact hz h hh
  have hD t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt F (fderiv ℂ (B t) (0, 0) v) t := by
    have hl := fun h hh => (hlocal t ht h hh).trans heC
    have hζ' := fun h hh => (hζ t h hh).trans heC
    have hA := (jetKernelFiniteHistoryBetaMap_analyticAt_admissible C bounds g D (Ht t)
      j S hd htrim hread 0 hbase hl hζ').differentiableAt.hasFDerivAt
    let x (u : ℝ) := J (u - t)
    have hx : HasDerivAt x v t := by
      have hsub : HasDerivAt (fun u : ℝ => u - t) 1 t := by
        simpa only [sub_zero, id_eq] using (hasDerivAt_id t).fun_sub (hasDerivAt_const t t)
      have hJ : J 1 = v := by
        change ((1 : ℝ) : ℂ) • v = v
        simp
      simpa only [Function.comp_def, x, hJ] using J.hasFDerivAt.comp_hasDerivAt t hsub
    have hx0 : x t = (0, 0) := by change J (t - t) = 0; simp
    have hdiff : HasDerivAt (fun u => B t (x u)) (fderiv ℂ (B t) (0, 0) v) t :=
      (hA.restrictScalars ℝ).comp_hasDerivAt_of_eq t hx hx0.symm
    apply hdiff.congr_of_eventuallyEq
    have hdom := jetKernelFiniteHistoryDomain_eventually C bounds g D (Ht t) j S hd htrim
      0 hbase hl hζ'
    have hlim : Tendsto x (𝓝 t) (𝓝 ((0, 0) : X)) := by
      rw [← hx0]
      exact hx.continuousAt
    filter_upwards [hlim.eventually hdom] with u hu
    rw [show B t (x u) = _ from
      jetKernelFiniteHistoryBetaMap_eq_of_domain C g D (Ht t) j S hd htrim hread (x u) hu]
    have hxscale : x u = ((u - t : ℝ) : ℂ) • v := rfl
    have hx1 : (x u).1 = 0 := by
      rw [hxscale]
      exact smul_zero _
    have hx2 (h : Fin (j + 1)) : (x u).2 h = (((u - t : ℝ) : ℂ) • M h, 0) := by
      rw [hxscale]
      change (_, ((u - t : ℝ) : ℂ) * 0) = _
      rw [mul_zero]
    have hadd : jetFlowHistoryAdd (Ht t) j (x u).2 = Ht u := by
      have hlocal' : (jetFlowHistoryAdd (Ht t) j (x u).2).localCoefficients =
          (Ht u).localCoefficients := by
        funext h
        by_cases hh : h < j + 1
        · simp only [Ht, jetFlowHistoryAdd, dite_eq_left hh, hx2]
          change jetFlowLocalDecode (jetFlowLocalEncode (H.localCoefficients h) +
            (t : ℂ) • M ⟨h, hh⟩ + ((u - t : ℝ) : ℂ) • M ⟨h, hh⟩) = _
          rw [add_assoc, ← add_smul, Complex.ofReal_sub, add_sub_cancel]
        · simp only [Ht, jetFlowHistoryAdd, dite_eq_right hh]
      have hz' : (jetFlowHistoryAdd (Ht t) j (x u).2).normalization = (Ht u).normalization := by
        funext h
        simp [jetFlowHistoryAdd, hx2, hN t, hN u]
      exact congrArg₂ JetKernelPrescribedHistory.mk hlocal' hz'
    rw [hx1, hadd]
    rfl
  have hv : v = ∑ k : Fin (j + 1), jetFlowScaleDirection k (M k, 0) := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      simp [v, jetFlowScaleDirection]
    · funext k
      rw [Prod.snd_sum, Finset.sum_apply]
      simp [v, jetFlowScaleDirection, Pi.single_apply]
  have hL : 0 ≤ L := by dsimp [L]; positivity [C.CL_pos, C.c₁_pos, C.cΓ_pos]
  have hR : 0 ≤ R := by
    have hRc : 0 ≤ C.cR := (by norm_num : (0 : ℝ) ≤ 1).trans bounds.cR_ge_one
    have hgap : 0 < 1 - jetFlowDecay := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    dsimp [R, JetFlowConstants.CLoc, JetFlowConstants.C₁]
    positivity [C.c₁_pos, C.cΓ_pos, C.epsilon_pos]
  have hCLoc : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hb t (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ‖fderiv ℂ (B t) (0, 0) v‖ ≤ L * R * C.CLoc * e *
        ∑ k : Fin (j + 1), jetFlowDecay ^ (j - k.val) * ‖M k‖ := by
    have hl := hlocal t ht
    rw [hv, map_sum, Finset.mul_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro k _
    let Q := jetKernelTreeFlowNormParameters C D k
    let a := jetKernelHistoryStagePoint C g D (Ht t) j S hd htrim (0 : E) k (by omega)
    have hstep := coefficientRgFiniteBeta_fderiv_quadratic_le C bounds g D (Ht t) j S hd htrim hread
      0 hbase (fun h hh => (hl h hh).trans heC) (fun h hh => (hζ t h hh).trans heC) k (M k) (hM k)
    have hinput : ‖jetKernelFlowInputChart p Q a.1‖ ≤ R * e :=
      coefficientRgHistoryInput_norm_le_of_zeroInitial C bounds g D (Ht t) j S hd htrim he heC hl
        (hζ t) k (by omega)
    have hmark : ‖jetKernelLocalInput p Q (M k)‖ ≤ C.CLoc * ‖M k‖ :=
      jetKernelLocalInput_norm_le p Q (M k)
    apply hstep.trans
    change jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) *
      ‖jetKernelFlowInputChart p Q a.1‖ * ‖jetKernelLocalInput p Q (M k)‖ ≤ _
    rw [show jetFlowDecay ^ (j - k.val) * C.CL * C.ρ⁻¹ ^ 2 * 4 * (C.c₁ / C.cΓ) =
      jetFlowDecay ^ (j - k.val) * L by dsimp [L]; ring]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hinput (mul_nonneg (pow_nonneg hq _) hL))
      hmark (norm_nonneg _) (by positivity)).trans_eq
    ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hD t ht).hasDerivWithinAt)
    (fun t ht => hb t ⟨ht.1, ht.2.le⟩)
  have h0 : Ht 0 = H := by
    simpa only [Ht, Complex.ofReal_zero, zero_smul] using
      (show jetFlowHistoryAdd H j (fun _ => (0, 0)) = H from jetFlowHistoryAdd_zero H j)
  have h1 : Ht 1 = H₁ := by simp [Ht, H₁]
  simpa only [F, h0, h1, L, R] using h

end TiltedIsing.Impl.RG
