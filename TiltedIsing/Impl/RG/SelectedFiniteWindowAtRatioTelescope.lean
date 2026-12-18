-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarOccurrenceTest
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrence
import TiltedIsing.Impl.Reference.LabelledHistoryDifference
import TiltedIsing.Impl.Reference.PositionPlanePlacementMass

/-! # Signed vertex differences at the auxiliary incoming ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1

/-- Within one finite period, the signed telescoping of placed histories
holds at the supplied incoming ratio. Each changed vertex retains all
derivative labels and uses the same translations and pin as the
original history. -/
theorem selectedTorusPlacedHistoryAtRatio_sub_eq_sum
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (factor : ℂ) :
    let row (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
      nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio D z j L)
        A pick H root χ ψ dirs keepSource anchor W factor
    row U - row V =
      ∑ i, row (fun k => if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  intro row
  let T := packet7InitialRadius D / 2 * L
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let μ : Measure X := Measure.pi (fun _ =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  letI : ∀ _ : Fin H.1.val.toList.length, IsFiniteMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) :=
    fun _ => isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  letI : IsFiniteMeasure μ := by dsimp only [μ]; infer_instance
  let shift (p : Y × X) := nativePositionHistoryPlacement A pick H root p.1 p.2
  let pos (p : Y × X) (k : Σ i, Fin (f i)) := shift p k.1 (.inl k.2)
  let out (p : Y × X) : (Fin t ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun k => pos p (pick (.inr (.inr k))))
      (fun k => shift p (keepSource k).1 (.inr (keepSource k).2))
  let keep (p : Y × X) := referenceUV_wrapReanchor T anchor (out p)
  let d (k : Fin q) := dirs (pick (.inl k)).1 (pick (.inl k)).2
  let e (k : Fin q) := dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2
  let pairs (p : Y × X) := ((fun k => pos p (pick (.inl k))),
    (fun k => pos p (pick (.inr (.inl k)))))
  let Cov (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
    (selectedTorusGeometryAtRatio D z j L).covariance χ ψ x.1 x.2 d e
  let dens (M : Matrix (Fin q) (Fin q) ℂ) :=
    nativePositionHistoryDensity A M H.1.val H.2.val
  let sign (p : Y × X) := referenceUV_liftSign (referenceUV_wrapImages T anchor (out p))
  let G (p : Y × X) := sign p * (factor * dens (Cov (pairs p)))
  have hShift : Measurable shift := nativePositionHistoryPlacement_measurable A pick H root
  have hPos (k : Σ i, Fin (f i)) : Measurable (fun p : Y × X => pos p k) :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hShift)
  have hOut : Measurable out := by
    apply Measurable.of_eval
    rintro (k | k)
    · exact hPos (pick (.inr (.inr k)))
    · exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hShift)
  have hKeep : Measurable keep := (referenceUV_wrapReanchor_measurable T anchor).comp hOut
  have hSign : Measurable sign :=
    (measurable_of_countable (referenceUV_liftSign (f := t) (q := m))).comp
      ((referenceUV_wrapImages_measurable T anchor).comp hOut)
  have hPairs : Measurable pairs :=
    (Measurable.of_eval fun k => hPos (pick (.inl k))).prodMk
      (Measurable.of_eval fun k => hPos (pick (.inr (.inl k))))
  obtain ⟨hCov,K,hK,hIn⟩ := selectedTorusGeometryAtRatio_covariance_continuous_bounded D L z j χ ψ d e
  have hDens : Continuous dens := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  have hG : Measurable G := hSign.mul (measurable_const.mul ((hDens.comp hCov).measurable.comp hPairs))
  obtain ⟨C,hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp (hK.image hDens).isBounded
  have hBound (p : Y × X) : ‖G p‖ ≤ ‖factor‖ * C := by
    have hs : ‖sign p‖ ≤ 1 := by
      have h := referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor (out p))
      rw [← ofReal_norm] at h
      exact ENNReal.ofReal_le_one.mp h.le
    have hd : ‖dens (Cov (pairs p))‖ ≤ C := by
      have hMem : dens (Cov (pairs p)) ∈ dens '' K := ⟨Cov (pairs p),hIn (pairs p),rfl⟩
      simpa only [Metric.mem_closedBall, dist_zero_right] using hC hMem
    rw [show G p = sign p * (factor * dens (Cov (pairs p))) from rfl, norm_mul, norm_mul]
    exact (mul_le_of_le_one_left (by positivity) hs).trans
      (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  have hRow (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :
      row W = pinnedHistoryPushforward (referenceUV_coefficientProduct W) μ G keep := rfl
  simp only [hRow]
  exact pinnedHistoryPushforward_product_sub_eq_sum U V μ G hG
    (fun _ => ‖factor‖ * C) (integrable_const _) hBound keep hKeep

/-- Every retained subset inherits the signed vertex telescope at the
same supplied incoming ratio, before field division or localization. -/
theorem selectedTorusRetainedSubsetAtRatio_sub_eq_sum
    (D : AdaptedInfraredCutoffData) (z : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ i, Fin (f i) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (inputScale : Fin (r+1) → ℂ) (factor : ℂ) :
    let row (W : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :=
      K.coefficient (selectedTorusGeometryAtRatio D z j L) root dirs keepSource W inputScale factor
    row U - row V =
      ∑ i, row (fun k => if k = i then U k - V k else if k < i then U k else V k) := by
  classical
  intro row
  dsimp only [row, NativePositionRetainedSubset.coefficient]
  rw [← Finset.sum_sub_distrib, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  exact selectedTorusPlacedHistoryAtRatio_sub_eq_sum D z j L _ _ H root _ _ dirs keepSource _ U V _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
