-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
import all TiltedIsing.Impl.RG.CriticalFlowNativeUVSourceAnalytic
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! # Both scalar coefficients of the selected native UV response -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Filter Packet3 Lozenge
open scoped Topology ENNReal

local instance uvBulkReadoutFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- In the selected UV response the coefficient of the fixed-scale
correction is the normalized permutation sum of its signed ordered
rows. The sum retains permutations of repeated labels, including
those whose positions and edge types coincide. -/
theorem uvSource_taylor_eq_outer_add_orderedAverage_of_correctionBound
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (σ : NNReal) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {C : ℝ} (hC : 0 < C)
    (hCorr : ∀ {j : ℕ}, 0 < j → ∀ e : Fin j → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn e)‖ ≤ C^j)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E) :
    coefficientRgSourceTaylorReadout (T.uvSource (E := E)) e =
      coefficientRgSourceTaylorReadout (coefficientRgFirstStepUltravioletSource T.bulk E) e +
      ((m+1).factorial : ℂ)⁻¹ * ∑ τ : Equiv.Perm (Fin (m+1)),
        connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
          (fun | [] => T.outerInput.value
               | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
          (List.ofFn (Subtype.val ∘ e ∘ τ)) := by
  classical
  let W := uvCorrectionCoefficient T
  let c j (e : Fin j → E) := W j (Subtype.val ∘ e)
  let S (A : CoefficientRgFiniteSource E) := ∑' j, coefficientRgSourceTaylorSum j (c j) A
  let U := coefficientRgFirstStepUltravioletSource T.bulk E
  have hW (j : ℕ) (v : Fin j → CoefficientRgEdge) : ‖W j v‖ ≤ C ^ j := by
    cases j with
    | zero => simp [W, uvCorrectionCoefficient]
    | succ j => exact hCorr (Nat.succ_pos j) v
  obtain ⟨hp, _⟩ := coefficientRgSource_hasPowerSeries_of_orderedBound E W hC hW
  obtain ⟨pU, hpU⟩ := coefficientRgUltraviolet_hasPowerSeries_of_markedNorm T.bulk
    T.spatialWeight T.fieldWeight σ hσ hMarked E
  let r := 1 / (2 * C * ((E.card : ℝ) + 1))
  have hr : 0 < r := by unfold r; positivity
  have hGerm : T.uvSource (E := E) =ᶠ[𝓝 0] fun A => U A + S A := by
    filter_upwards [Metric.eball_mem_nhds (0 : CoefficientRgFiniteSource E)
      (ENNReal.ofReal_pos.mpr hr)] with A hA
    have hAll : HasSum (fun j => coefficientRgSourceTaylorSum j (c j) A) (S A) := by
      simpa only [S, c, coefficientRgSourceTaylorMultilinear_apply_const, zero_add] using hp.hasSum hA
    have hShift := hAll.summable.sum_add_tsum_nat_add 1
    simp only [Finset.sum_range_one, show coefficientRgSourceTaylorSum 0 (c 0) A = 0 by
      simp [c, W, coefficientRgSourceTaylorSum, uvCorrectionCoefficient], zero_add] at hShift
    unfold uvSource
    exact congrArg (U A + ·) hShift
  let v (i : Fin (m+1)) : CoefficientRgFiniteSource E := Pi.single (e i) 1
  unfold coefficientRgSourceTaylorReadout
  rw [(hGerm.iteratedFDeriv ℂ (m+1)).eq_of_nhds,
    fun_iteratedFDeriv_add_apply (f := U) (g := S) hpU.analyticAt.contDiffAt hp.analyticAt.contDiffAt,
    add_apply, mul_add]
  congr 1
  rw [hp.iteratedFDeriv_eq_sum_of_completeSpace v]
  congr 1
  apply Finset.sum_congr rfl
  intro τ _
  rw [coefficientRgSourceTaylorMultilinear_apply, Finset.sum_eq_single (e ∘ τ)]
  · simp only [v, Function.comp_apply, Pi.single_eq_same, Finset.prod_const_one, mul_one]
    rfl
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    exact Pi.single_eq_of_ne hi 1
  · simp

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
