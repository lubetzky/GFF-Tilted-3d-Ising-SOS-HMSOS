-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeSampledInitial
public import TiltedIsing.Impl.RG.ReferencePlanarF57
public import TiltedIsing.Impl.RG.JetKernelTreeSampledStepIdentification
import Mathlib.Tactic

/-! # Signed flow of the physical singleton
 The singleton at scale zero is already
trimmed. Its signed expanded family sums to the prescribed irrelevant flow
with the same sampler that controls the positive initial-subfamily bound. -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The signed tree series realizes the irrelevant flow when the
prescribed shell data give the normal summation laws for the contractions.
The sampler validity and all positive majorants are supplied by the
adapted datum and the marked flow record. -/
theorem referencePlanar_p115_signedTreeFlow_of_shellControl
    (D : AdaptedInfraredCutoffData) (C : JetFlowConstants)
    (g : ℕ → JetKernelOneStepPairingData D.shell.p)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ)
    (hflow : ReferencePlanarP115MarkedTreeFlow D C (jetKernelCanonicalIntegration g) H j ε δ)
    (hV : V.IsIrrelevant)
    (hinit : (∑' _ : Unit, V.normAt C.κ C.ρ (infraredScale D.shell 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ))
    (hS : ∀ h ≤ j, Nonempty (JetKernelTreeShellControl (g h) C.κ
      (infraredScale D.shell h) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    ∀ h ≤ j + 1,
      JetKernel.tsum (jetKernelTreeSampledPositiveFamily (jetKernelCanonicalIntegration g)
        D.shell H (fun _ : Unit => V) h) =
        (jetKernelCanonicalIntegration g).irrelevantFlow D.shell H V h := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let G := jetKernelCanonicalIntegration g
  let K₀ := fun _ : Unit => V
  have hρ : 0 < C.ρ := by linarith [C.rho_ge_one]
  have hcR : 0 ≤ C.cR := by
    unfold JetFlowConstants.cR
    exact (mul_pos (mul_pos (by norm_num) C.cS_pos)
      (lt_max_of_lt_left C.mom₁_pos)).le
  have hm := jetKernelTreeSampledPositiveFamily_sum_normAt_le_preabsorption_of_trimBound
    C G D.shell H K₀ (fun _ => hV) j ε δ hδ hflow.δε hflow.εbound hinit
    hflow.step hflow.norm hflow.reserve hflow.trim hflow.localBound hflow.small
  intro h
  induction h with
  | zero =>
    intro _
    apply JetKernel.ext_value
    funext n a x
    change (∑' _ : Unit, V.value n a x) = (V.trim D.shell 0).value n a x
    rw [hV.trim_eq D.shell 0, tsum_fintype, Fintype.sum_unique]
  | succ h ih =>
    intro hh
    have hj : h ≤ j := by omega
    obtain ⟨S⟩ := hS h hj
    have hl := hflow.localBound h hj
    have hnu (w : Fin 2) : ‖(H.localCoefficients h).nu w‖ ≤ ε := by
      have ht := Finset.le_sup (s := Finset.univ)
        (f := fun w : Fin 2 => ‖(H.localCoefficients h).nu w‖₊) (Finset.mem_univ w)
      exact (show ‖(H.localCoefficients h).nu w‖ ≤
        ((H.localCoefficients h).magnitude : ℝ) by
          exact_mod_cast ht.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl
    have hv (w a : Fin 2) : ‖(H.localCoefficients h).slope w a‖ ≤ ε := by
      have ht := Finset.le_sup (s := Finset.univ)
        (f := fun wa : Fin 2 × Fin 2 => ‖(H.localCoefficients h).slope wa.1 wa.2‖₊)
        (Finset.mem_univ (w,a))
      exact (show ‖(H.localCoefficients h).slope w a‖ ≤
        ((H.localCoefficients h).magnitude : ℝ) by
          exact_mod_cast ht.trans ((le_max_right _ _).trans (le_max_left _ _))).trans hl
    have hq : ‖(H.localCoefficients h).quartic‖ ≤ ε := by
      apply le_trans _ hl
      exact_mod_cast le_max_right
        (max (Finset.univ.sup (fun w : Fin 2 => ‖(H.localCoefficients h).nu w‖₊))
          (Finset.univ.sup (fun wa : Fin 2 × Fin 2 =>
            ‖(H.localCoefficients h).slope wa.1 wa.2‖₊)))
        ‖(H.localCoefficients h).quartic‖₊
    have hstep := jetKernelTreeSampledPositiveStepTerm_tsum_eq_of_trimBound g D.shell h
      C.κ C.ρ (infraredScale D.shell h) C.c₁ C.cΓ ε C.cR
      (jetKernelTreePreabsorptionMajorant C ε δ h) (H.localCoefficients h) (H.normalization h)
      S C.κ_pos hρ (hδ.trans hflow.δε)
      (hflow.εbound.trans (C.epsilon_le.trans (min_le_left _ _)))
      hcR (hflow.norm h hj) (hflow.reserve h hj) (jetF54SamplingKernel_valid D (h + 1))
      (hflow.trim h hj) (jetKernelTreeSampledPositiveFamily G D.shell H K₀ h)
      (jetKernelTreeSampledPositiveFamily_isIrrelevant G D.shell H K₀ (fun _ => hV) h)
      (jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ h)
      (hm h (by omega)) hnu hv hq (hflow.small h hj)
    change JetKernel.tsum (jetKernelTreeSampledPositiveStepTerm G D.shell h
      (jetKernelTreeSampledPositiveFamily G D.shell H K₀ h) (infraredScale D.shell h)
      (H.localCoefficients h) (H.normalization h)) = _
    rw [hstep, ih (by omega)]
    rfl

end TiltedIsing.Impl.RG
