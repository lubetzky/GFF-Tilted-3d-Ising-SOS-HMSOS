-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Spatial derivatives of a specified occurrence in the signed native cumulant -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private noncomputable def retainedPhaseCLM (T : ℝ) (k : ℤ × ℤ) (b : Bool) :
    (ℝ × ℝ) →L[ℝ] ℂ :=
  (if b then -Complex.I else Complex.I) •
    (Complex.ofRealCLM.comp (momentumPairingCLM (referenceDensityShellMomentum T k)))

private theorem retainedPhaseCLM_apply (T : ℝ) (k : ℤ × ℤ) (b : Bool) (x : ℝ × ℝ) :
    retainedPhaseCLM T k b x =
      referenceDensityTorusRawFourierPhase T k (if b then x else -x) := by
  cases b
  · simp [retainedPhaseCLM, momentumPairingCLM, momentumPairing,
      referenceDensityTorusRawFourierPhase]
    ring
  · simp [retainedPhaseCLM, momentumPairingCLM, momentumPairing,
      referenceDensityTorusRawFourierPhase]

/-- The momentum factors belong to the same fermion occurrence as its
native period phase. For an empty list this is the original position probe. -/
@[expose] noncomputable def nativeOrdinaryOccurrenceJet (c L T : ℝ) (a : ℂ)
    (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (x : ℝ × ℝ) : Gen (irDim c L) :=
  ∑ j : IRPair c L,
    (if decide (j.2 = 1) = β.1 then
      ((T : ℂ)^2)⁻¹ * Complex.exp (referenceDensityTorusRawFourierPhase T j.1.val
        (if β.2 then x else -x)) *
        (dirs.map (fun v => referenceDensityTorusRawFourierPhase T j.1.val
          (if β.2 then v else -v))).prod
      else 0) •
    ((if β.2 then -a⁻¹ else a⁻¹) • Pi.single (phiIdx (irEquiv c L j) (!β.2)) 1)

theorem nativeOrdinaryOccurrenceJet_nil (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (x : ℝ × ℝ) :
    nativeOrdinaryOccurrenceJet c L T a β [] x =
      packet7C3RetainedPositionProbe c L T a β x := by
  simp [nativeOrdinaryOccurrenceJet, packet7C3RetainedPositionProbe]

private theorem hasDerivAt_occurrenceJet_read (c L T : ℝ) (a : ℂ) (β : Bool × Bool)
    (K : Gen (irDim c L) →ₗ[ℂ] ℂ) (dirs : List (ℝ × ℝ)) (x v : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => K (nativeOrdinaryOccurrenceJet c L T a β dirs (x + u • v)))
      (K (nativeOrdinaryOccurrenceJet c L T a β (v :: dirs) (x + t • v))) t := by
  simp only [nativeOrdinaryOccurrenceJet, map_sum, map_smul, smul_eq_mul]
  simp_rw [← retainedPhaseCLM_apply]
  apply HasDerivAt.fun_sum
  intro j _
  by_cases hj : decide (j.2 = 1) = β.1
  · simp only [ite_eq_left hj]
    let M := retainedPhaseCLM T j.1.val β.2
    have h : HasDerivAt (fun u : ℝ => M (x + u • v)) (M v) t :=
      M.hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const v).const_add x)
    have he := h.cexp.const_mul (((T : ℂ)^2)⁻¹)
    convert (he.mul_const (dirs.map M).prod).mul_const
      ((if β.2 then -a⁻¹ else a⁻¹) * K (Pi.single (phiIdx (irEquiv c L j) (!β.2)) 1))
      using 1
    simp only [List.map_cons, List.prod_cons, M]
    ring
  · simpa only [ite_eq_right hj, zero_mul] using (hasDerivAt_const t (0 : ℂ))

/-- The Taylor remainder of an incoming occurrence inside the signed shell
cumulant uses derivatives on that same occurrence, with the exact native
phase multipliers. The other occurrences and all other input blocks are fixed.
This applies to the Taylor jets of the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`] before the signed
placement is summed. -/
theorem nativeOrdinaryCumulant_occurrenceJet
    {b n : ℕ} (c L T : ℝ) (a : ℂ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (j : Fin b) (Z : Fin b → Alg (irDim c L))
    (i : Fin n) (Y : Fin n → Gen (irDim c L)) (β : Bool × Bool)
    (x v : ℝ × ℝ) :
    let F (dirs : List (ℝ × ℝ)) (t : ℝ) :=
      let word := ExteriorAlgebra.ιMulti ℂ n
        (Function.update Y i (nativeOrdinaryOccurrenceJet c L T a β dirs (x + t • v)))
      read (phiEmbed (gaussianCovarianceJointCumulant C (fun l =>
        splitAlg (substitute (Function.update Z j word l)))))
    F [] 1 - F [] 0 = (∫ t in (0 : ℝ)..1, F [v] t) ∧
    F [] 1 - F [] 0 - F [v] 0 =
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * F [v,v] t := by
  classical
  intro F
  let K := ((centeredCumulantTest C read).toLinearMap Z j).comp
    ((ExteriorAlgebra.ιMulti ℂ n).toMultilinearMap.toLinearMap Y i)
  have hK (dirs : List (ℝ × ℝ)) (u : ℝ) :
      K (nativeOrdinaryOccurrenceJet c L T a β dirs (x + u • v)) = F dirs u := by
    simp only [K, F, LinearMap.comp_apply, MultilinearMap.toLinearMap_apply,
      centeredCumulantTest_apply]
    rfl
  have hD (dirs : List (ℝ × ℝ)) (t : ℝ) :
      HasDerivAt (F dirs) (F (v :: dirs) t) t := by
    simpa only [hK] using hasDerivAt_occurrenceJet_read c L T a β K dirs x v t
  have hC (dirs : List (ℝ × ℝ)) : Continuous (F dirs) :=
    continuous_iff_continuousAt.mpr fun t => (hD dirs t).continuousAt
  have hInt (dirs : List (ℝ × ℝ)) :
      IntervalIntegrable (F dirs) volume 0 1 := (hC dirs).intervalIntegrable _ _
  have hOne : (∫ t in (0 : ℝ)..1, F [v] t) = F [] 1 - F [] 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD [] t) (hInt [v])
  refine ⟨hOne.symm, ?_⟩
  let u (t : ℝ) : ℂ := 1 - (t : ℂ)
  have hu (t : ℝ) : HasDerivAt u (-1) t := by
    simpa [u] using Complex.ofRealCLM.hasDerivAt.const_sub (1 : ℂ)
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := (1 : ℝ)) hcu.continuousOn (hC [v]).continuousOn
    (fun t _ => hu t) (fun t _ => hD [v] t) (intervalIntegrable_const (c := (-1 : ℂ))) (hInt [v,v])
  change (∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) * F [v,v] t) = _ at hParts
  rw [show u 1 = 0 by simp [u], show u 0 = 1 by simp [u]] at hParts
  simp only [zero_mul, one_mul, zero_sub, neg_one_mul, intervalIntegral.integral_neg] at hParts
  rw [hParts, hOne]
  abel

end TiltedIsing.Impl.Reference.Packet7R1
