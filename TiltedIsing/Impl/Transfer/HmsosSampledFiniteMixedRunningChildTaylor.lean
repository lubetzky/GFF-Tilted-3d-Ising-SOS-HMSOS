-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningMixedTaylor
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
import all TiltedIsing.Impl.RG.CoefficientRgSourcePhysicalTaylorDisc
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants

/-! # The actual periodized Taylor child on its intrinsic source tuple -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

/-- The physical phase and complete-word factorial multiply the Taylor
coefficient on every allocated child. Order zero reads the ordinary
endpoint. A positive order is the intrinsic running tuple on the
assigned edges, including repeated labels (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gaugedRunningChild_taylor_eq_intrinsic
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) {E : Finset CoefficientRgEdge} {n m : ℕ}
    (mask : (Fin n → JetLeg) → Prop) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (c : ℂ) (e : Fin m → E) :
    let F (S : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource S) :=
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j A n α x
    let O := (sourceRGSourceFreeInput D g H V j).value n α x
    ∀ {p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ} {R : ℝ≥0∞},
      HasFPowerSeriesOnBall (F E) p 0 R →
      coefficientRgSourceTaylorReadout (fun A => c * (if mask α then O + F E A else 0)) e =
        c * sourceRGMixedRunningChild D g H V w j mask α x (Subtype.val ∘ e) := by
  classical
  intro F O p R hP
  by_cases hMask : mask α
  · rw [sourceRGMixedRunningChild, ite_eq_left hMask]
    by_cases hm : m = 0
    · subst m
      have hz : F E 0 = 0 := by
        have h := sourceRGSourceFieldDifference_zero D g H V _
          (coefficientRgFirstStepSourceField_zero w D.shell.p E) j
        exact congrFun (congrFun (congrFun h n) α) x
      rw [coefficientRgSourceTaylorReadout_zero_order]
      simp only [ite_eq_left hMask, eq_self, ite_true, hz, add_zero, O]
    · have hF : ∀ {S} (_ : S ⊆ E) (A : CoefficientRgFiniteSource S),
          F S A = F E (coefficientRgSourceExtendTo S E A) := by
        intro S hSE A
        have h := sourceRGSourceFieldDifference_comp D g H V
          (coefficientRgFirstStepSourceField w D.shell.p)
          (coefficientRgFirstStepSourceField w D.shell.p) (coefficientRgSourceExtendTo S E)
          (fun A' => by
            unfold coefficientRgFirstStepSourceField
            rw [coefficientRgFirstStepSourcePart_eq_of_extension w A' _
              (coefficientRgSourceExtendTo_zeroExtension hSE A')]) j A
        exact congrFun (congrFun (congrFun h.symm n) α) x
      have hTuple := sourceTupleReadout_eq_on_of_powerSeries F hP hF e
      rw [ite_eq_right hm]
      have he : (fun A : CoefficientRgFiniteSource E => c * (if mask α then O + F E A else 0)) =
          fun A => c • (O + F E A) := by
        funext A
        rw [ite_eq_left hMask, smul_eq_mul]
      rw [he]
      change coefficientRgSourceTaylorReadout (fun A => c • (O + F E A)) e =
        c * coefficientRgSourceTupleReadout F (Subtype.val ∘ e)
      rw [hTuple]
      unfold coefficientRgSourceTaylorReadout
      have hAdd : iteratedFDeriv ℂ m (fun t => O + F E t) 0 =
          iteratedFDeriv ℂ m (fun _ : CoefficientRgFiniteSource E => O) 0 +
            iteratedFDeriv ℂ m (F E) 0 :=
        iteratedFDeriv_add_apply contDiffAt_const hP.analyticAt.contDiffAt
      rw [iteratedFDeriv_const_smul_apply' (analyticAt_const.fun_add hP.analyticAt).contDiffAt,
        hAdd, iteratedFDeriv_const_of_ne hm]
      simp only [Pi.zero_apply, zero_add, smul_apply, smul_eq_mul, mul_left_comm]
  · simp only [sourceRGMixedRunningChild, ite_eq_right hMask, mul_zero]
    by_cases hm : m = 0
    · subst m
      exact coefficientRgSourceTaylorReadout_zero_order _ e
    · unfold coefficientRgSourceTaylorReadout
      rw [iteratedFDeriv_const_of_ne hm]
      exact mul_zero _

end TiltedIsing.Impl.Transfer

end
