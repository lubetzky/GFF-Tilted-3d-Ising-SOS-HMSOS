-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeSourceRestriction
import TiltedIsing.Impl.RG.CoefficientRgSourceUltravioletMarkedTaylor
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # Source polydisc for the native ultraviolet scalar -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3
open scoped ENNReal NNReal

/-- Geometric labelled coefficients give a power series on a source
polydisc with radius inversely proportional to the finite support size.
The derivative is the normalized permutation average of the coefficients,
so the bound also applies to nonsymmetric ordered input coefficients. -/
theorem coefficientRgSource_hasPowerSeries_of_orderedBound
    (E : Finset CoefficientRgEdge) (W : ∀ m : ℕ, (Fin m → CoefficientRgEdge) → ℂ)
    {C : ℝ} (hC : 0 < C) (hW : ∀ m e, ‖W m e‖ ≤ C ^ m) :
    let S := fun A : CoefficientRgFiniteSource E =>
      ∑' m, coefficientRgSourceTaylorSum m (fun e => W m (Subtype.val ∘ e)) A
    HasFPowerSeriesOnBall (𝕜 := ℂ) S
      (fun m => coefficientRgSourceTaylorMultilinear m (fun e => W m (Subtype.val ∘ e))) 0
      (ENNReal.ofReal (1 / (2 * C * (E.card + 1)))) ∧
      ∀ m (e : Fin m → E) (B : ℝ),
        (∀ σ : Equiv.Perm (Fin m), ‖W m (Subtype.val ∘ e ∘ σ)‖ ≤ B) →
        ‖coefficientRgSourceTaylorReadout S e‖ ≤ B := by
  classical
  intro S
  let r := 1 / (2 * C * ((E.card : ℝ) + 1))
  have hr : 0 < r := by unfold r; positivity
  have hCard : (E.card : ℝ) * C * r ≤ 1 / 2 := calc
    _ ≤ ((E.card : ℝ) + 1) * C * r := by
      nlinarith only [mul_pos hC hr]
    _ = _ := by unfold r; field_simp
  let p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun m => coefficientRgSourceTaylorMultilinear m (fun e => W m (Subtype.val ∘ e))
  have hp (m : ℕ) : ‖p m‖ ≤ ((E.card : ℝ) * C) ^ m := by
    rw [mul_pow]
    exact norm_coefficientRgSourceTaylorMultilinear_le m _ (C ^ m)
      (pow_nonneg hC.le _) (fun e => hW m (Subtype.val ∘ e))
  have hP : HasFPowerSeriesOnBall S p 0 (ENNReal.ofReal r) := by
    refine ⟨?_, ENNReal.ofReal_pos.mpr hr, ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_bound _ 1 (r := r.toNNReal) fun m => ?_
      rw [Real.coe_toNNReal _ hr.le]
      refine (mul_le_mul_of_nonneg_right (hp m) (pow_nonneg hr.le _)).trans ?_
      rw [← mul_pow]
      exact pow_le_one₀ (by positivity) (hCard.trans (by norm_num))
    · intro A hA
      have hA' : ‖A‖ < r := by rwa [Metric.mem_eball, edist_lt_ofReal, dist_zero_right] at hA
      have h := mul_le_mul_of_nonneg_left hA'.le (show 0 ≤ (E.card : ℝ) * C by positivity)
      rw [zero_add]
      have hs : Summable fun m => coefficientRgSourceTaylorSum m (fun e => W m (Subtype.val ∘ e)) A := by
        apply Summable.of_norm_bounded summable_geometric_two
        intro m
        have hNorm := norm_coefficientRgSourceTaylorSum_le m _ (C ^ m) (fun e => hW m (Subtype.val ∘ e)) A
        rw [← mul_pow, ← mul_pow] at hNorm
        exact hNorm.trans (pow_le_pow_left₀ (by positivity) (h.trans hCard) _)
      simpa only [p, coefficientRgSourceTaylorMultilinear_apply_const] using hs.hasSum
  refine ⟨hP, ?_⟩
  intro m e B hB
  let v (i : Fin m) : CoefficientRgFiniteSource E := Pi.single (e i) 1
  have hEval (σ : Equiv.Perm (Fin m)) : p m (v ∘ σ) = W m (Subtype.val ∘ e ∘ σ) := by
    unfold p
    rw [coefficientRgSourceTaylorMultilinear_apply, Finset.sum_eq_single (e ∘ σ)]
    · simp [v]
    · intro b _ hb
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      exact Pi.single_eq_of_ne hi 1
    · simp
  change ‖(m.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ m S 0 v‖ ≤ B
  rw [hP.iteratedFDeriv_eq_sum_of_completeSpace v]
  have hSum : (∑ σ : Equiv.Perm (Fin m), p m (v ∘ σ)) =
      ∑ σ : Equiv.Perm (Fin m), W m (Subtype.val ∘ e ∘ σ) :=
    Finset.sum_congr rfl fun σ _ => hEval σ
  change ‖(m.factorial : ℂ)⁻¹ * (∑ σ : Equiv.Perm (Fin m), p m (v ∘ σ))‖ ≤ B
  rw [hSum, norm_mul, norm_inv, Complex.norm_natCast]
  have hNorm := norm_sum_le (Finset.univ : Finset (Equiv.Perm (Fin m)))
    (fun σ => W m (Subtype.val ∘ e ∘ σ))
  refine (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hB σ) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

namespace Packet8NativeTrajectoryAt

local instance packetFiveUVSourceFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The positive-source scalar of the change from the outer chart to
the native low pass, as it occurs in the physical UV term. -/
private noncomputable def uvCorrectionCoefficient
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) :
    (m : ℕ) → (Fin m → CoefficientRgEdge) → ℂ
  | 0, _ => 0
  | _ + 1, e =>
    connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
      (fun | [] => T.outerInput.value
           | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs)) (List.ofFn e)

/-- At the actual compensated UV scalar, a geometric bound on the
correction coefficients gives a power series on the common disc of
the first integration and the correction. The first integration's
power series follows from the marked norm. -/
theorem uvSource_hasPowerSeries_of_correctionBound
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : ℝ≥0) (hσ : 0 < σ)
    (hMarked : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {C : ℝ} (hC : 0 < C)
    (hBound : ∀ {m : ℕ}, 0 < m → ∀ e : Fin m → CoefficientRgEdge,
      ‖connectedScalar (sourceRGShellPairing T.outer (Weak51.movingNativeCorrectionSymbol T.outer))
        (fun | [] => T.outerInput.value
             | f :: fs => firstStepOrderedSourceEndpoint T.bulk T.outer.shell.p (f, fs))
        (List.ofFn e)‖ ≤ C ^ m)
    (E : Finset CoefficientRgEdge) :
    ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (T.uvSource (E := E)) p 0
      (ENNReal.ofReal (min (σ : ℝ) (1 / (2 * C * (E.card + 1))))) := by
  let W := uvCorrectionCoefficient T
  have hW (m : ℕ) (e : Fin m → CoefficientRgEdge) : ‖W m e‖ ≤ C ^ m := by
    cases m with
    | zero => simp [W, uvCorrectionCoefficient]
    | succ m => exact hBound (Nat.succ_pos m) e
  obtain ⟨hp, _⟩ := coefficientRgSource_hasPowerSeries_of_orderedBound E W hC hW
  let p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun m => coefficientRgSourceTaylorMultilinear m (fun e => W m (Subtype.val ∘ e))
  obtain ⟨q, hq⟩ := coefficientRgUltraviolet_hasPowerSeries_of_markedNorm T.bulk
    T.spatialWeight T.fieldWeight σ hσ hMarked E
  let r := 1 / (2 * C * ((E.card : ℝ) + 1))
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 < (σ : ℝ) := by exact_mod_cast hσ
  let R := ENNReal.ofReal (min (σ : ℝ) r)
  have hR : 0 < R := ENNReal.ofReal_pos.mpr (lt_min hs hr)
  let S (A : CoefficientRgFiniteSource E) :=
    ∑' m, coefficientRgSourceTaylorSum m (fun e => W m (Subtype.val ∘ e)) A
  have hsum : HasFPowerSeriesOnBall
      (fun A => coefficientRgFirstStepUltravioletSource T.bulk E A + S A) (q + p) 0 R :=
    (hq.mono hR (ENNReal.ofReal_le_ofReal (min_le_left ..))).add
      (hp.mono hR (ENNReal.ofReal_le_ofReal (min_le_right ..)))
  refine ⟨q + p, hsum.congr ?_⟩
  intro A hA
  have hAR : A ∈ Metric.eball 0 (ENNReal.ofReal r) :=
    Metric.eball_subset_eball (ENNReal.ofReal_le_ofReal (min_le_right ..)) hA
  have hAll : HasSum (fun m => coefficientRgSourceTaylorSum m
      (fun e => W m (Subtype.val ∘ e)) A) (S A) := by
    simpa only [coefficientRgSourceTaylorMultilinear_apply_const, zero_add] using hp.hasSum hAR
  have hShift := hAll.summable.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, show coefficientRgSourceTaylorSum 0
    (fun e : Fin 0 → E => W 0 (Subtype.val ∘ e)) A = 0 by
      simp [coefficientRgSourceTaylorSum, W, uvCorrectionCoefficient], zero_add] at hShift
  change _ + S A = T.uvSource A
  unfold uvSource
  dsimp only
  exact congrArg (_ + ·) hShift.symm

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
