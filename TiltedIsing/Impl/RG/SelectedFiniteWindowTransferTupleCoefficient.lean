-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferTupleRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import TiltedIsing.Impl.Reference.PositionSubsetPairing
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import TiltedIsing.Impl.RG.SelectedMovingRatioSection
import TiltedIsing.Impl.Reference.ContinuumPinnedPair
import Mathlib.Tactic

/-! # Logarithmic normalization of finite-window receiving tuples -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem transferTuple_placedHistory_finite
    {r q n m : ℕ} {f src : Fin (r+1) → ℕ}
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin n ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    IsFiniteMeasure (nativePositionPlacedHistoryRow
      (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L) A pick H 0 χ ψ dirs keep anchor U 1).variation := by
  let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
  let T := packet7InitialRadius w.D / 2 * w.L
  let μ := referenceUV_coefficientProduct U
  let ν := G.translations H.1.val.toList.length
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let : IsFiniteMeasure ν := finiteWindowTranslations_finite w g j _
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin H.1.val.toList.length → ℝ × ℝ
  let z (p : Y × X) := nativePositionHistoryPlacement A pick H 0 p.1 p.2
  let pos (p : Y × X) (l : Σ i, Fin (f i)) := z p l.1 (.inl l.2)
  let b (i : Fin q) := pick (.inl i)
  let e (i : Fin q) := pick (.inr (.inl i))
  let x (p : Y × X) : (Fin n ⊕ Fin m) → ℝ × ℝ :=
    Sum.elim (fun i => pos p (pick (.inr (.inr i)))) (fun i => z p (keep i).1 (.inr (keep i).2))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let d' (i : Fin q) := dirs (e i).1 (e i).2
  let cov (y : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) := G.covariance χ ψ y.1 y.2 d d'
  let args (p : Y × X) := (fun i => pos p (b i), fun i => pos p (e i))
  let density (M : Matrix (Fin q) (Fin q) ℂ) := nativePositionHistoryDensity A M H.1.val H.2.val
  have hz : Measurable z := nativePositionHistoryPlacement_measurable A pick H 0
  have hslot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin (src i)) :
      Measurable (fun p => z p i l) :=
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp hz)
  have hp (l : Σ i, Fin (f i)) : Measurable (fun p => pos p l) := hslot l.1 (.inl l.2)
  have hx : Measurable x := Measurable.of_eval fun slot => by
    cases slot with
    | inl i => exact hp (pick (.inr (.inr i)))
    | inr i => exact hslot (keep i).1 (.inr (keep i).2)
  have hArgs : Measurable args :=
    (Measurable.of_eval fun i => hp (b i)).prodMk (Measurable.of_eval fun i => hp (e i))
  obtain ⟨hCov, K, hK, hBound⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L (zAt w g j) j χ ψ d d'
  have hDensity : Continuous density := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  have hInt := finiteWindowHistoryDensity_integrable (μ.variation.prod ν)
    (cov ∘ args) (hCov.measurable.comp hArgs) density hDensity K hK (fun p => hBound (args p))
  have hPhase : Measurable (fun p => G.phase anchor (x p)) := by
    change Measurable (referenceUV_liftSign ∘ referenceUV_wrapImages T anchor ∘ x)
    exact ((measurable_of_countable (fun a : (Fin n ⊕ Fin m) → ℤ × ℤ =>
      referenceUV_liftSign a)).comp (referenceUV_wrapImages_measurable T anchor)).comp hx
  have hUnit (p) : ‖G.phase anchor (x p)‖ ≤ 1 := by
    change ‖referenceUV_liftSign (referenceUV_wrapImages T anchor (x p))‖ ≤ 1
    have h := congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor (x p)))
    exact le_of_eq (by simpa only [toReal_enorm, ENNReal.toReal_one] using h)
  let F p := G.phase anchor (x p) * density (cov (args p))
  have hF : Measurable F := hPhase.mul (hDensity.measurable.comp (hCov.measurable.comp hArgs))
  have hFI : Integrable F (μ.variation.prod ν) :=
    hInt.bdd_mul hPhase.aestronglyMeasurable (Filter.Eventually.of_forall hUnit)
  have hOut : Measurable (fun p => G.reanchor anchor (x p)) :=
    (referenceUV_wrapReanchor_measurable T anchor).comp hx
  simpa only [nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow, one_mul]
    using (pinnedHistoryPushforward_spec μ ν F hF hFI _ hOut).1

/-- The grouped positive-field measures give the signed transfer-tested
logarithmic order of one tuple. With an additional reciprocal vertex
count, the existing rooted coefficient has the logarithm's factorial. -/
theorem packet8_finiteWindowTransferTuple_coord_eq_logCoefficients
    (w : Window) (g : ℝ) (j : ℕ)
    [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m ≃ Σ i, Fin (src i)) (p : Fin m → ℤ × ℤ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    let C := (packet7C3Parameters w.D).shellCovariance c w.L j (zAt w g j)
    let G := selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L
    let Valid := {S : ∀ i, Finset (Fin (f i)) //
      0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S}
    let K (S : Valid) := nativePositionRetainedSubsetOfSlots hf β S
    let ν (S : Valid) := (K S).coefficient G 0 dirs keep U (fun _ => 1) ((r+1 : ℂ)⁻¹)
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c w.L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (p l)) →
    let X i := finiteWindowTransferWord w (β i) (dirs i) (fun l => p (keep.symm ⟨i,l⟩)) (U i)
    (∑ S, (basis _).coord u (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) p (ν S))) =
      ((r+1).factorial : ℂ)⁻¹ * (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal C) (fun i => splitAlg (substitute (X i))))) := by
  classical
  intro c T C G Valid K ν hNeutral X
  let read := (basis (irDim c w.L)).coord u
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
  let e : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let Hs (S : Valid) := JetKernelOneStepWickHistories
    (K S).occurrences.blackVertex (K S).occurrences.whiteVertex
  let row (S : Valid) (H : Hs S) := nativePositionPlacedHistoryRow G (K S).occurrences
    (K S).pick H 0 (fun l => (β ((K S).pick (.inl l)).1 ((K S).pick (.inl l)).2).1)
    (fun l => (β ((K S).pick (.inr (.inl l))).1 ((K S).pick (.inr (.inl l))).2).1)
    dirs keep (.inl ⟨0,(K S).degree_pos⟩) U 1
  let F (S : Valid) (x : (Fin (K S).degree ⊕ Fin m) → ℝ × ℝ) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a read (K S).colors
      (fun l => ((K S).directions dirs l).map e) (x ∘ Sum.inl) *
        ∏ l, (finiteWindowTransferCharacter T (x (.inr l)) (p l))⁻¹
  have hHist (S : Valid) (H : Hs S) : IsFiniteMeasure (row S H).variation :=
    transferTuple_placedHistory_finite w g j _ _ H _ _ dirs keep _ U
  have hFin (S : Valid) : IsFiniteMeasure (ν S).variation := by
    dsimp only [ν]
    rw [nativePositionSubsetCoefficient_eq_scaledHistorySum]
    exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  have hm (S : Valid) : Measurable (F S) ∧ ∃ B : ℝ, ∀ y, ‖F S y‖ ≤ B :=
    finiteWindowTransferTest_measurable_bounded c w.L T a u
      (K S).colors (fun l => ((K S).directions dirs l).map e) p
  let scale : ℂ := ((r+1).factorial : ℂ)⁻¹
  have hNorm : ((r+1 : ℂ)⁻¹) * (r.factorial : ℂ)⁻¹ = scale := by
    dsimp only [scale]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev, mul_comm]
  have hRow (S : Valid) :
      read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) p (ν S)) =
        (T : ℂ)^2 * (scale * ∑ H : Hs S, ∫ᵛ y, F S y
          ∂[ContinuousLinearMap.mul ℝ ℂ; row S H]) := by
    let : IsFiniteMeasure (ν S).variation := hFin S
    have hRead := finiteWindowTransferWord_coord_eq_area_mul_pinned w (K S).colors
      ((K S).directions dirs) p (ν S) u hNeutral
    change _ = (T : ℂ)^2 * (∫ᵛ y, F S y ∂[ContinuousLinearMap.mul ℝ ℂ; ν S]) at hRead
    rw [hRead]
    congr 1
    obtain ⟨hMeas, B, hBound⟩ := hm S
    have hPair := (K S).coefficient_pair_eq_historySum_of_finiteRows G 0 dirs keep U
      (fun _ => 1) ((r+1 : ℂ)⁻¹) (F S) hMeas B hBound (hHist S)
    simpa only [ν, one_pow, Finset.prod_const_one, mul_one, hNorm, row, Hs] using hPair
  have hRaw := packet8_finiteWindowTransferTuple_coord_eq_positiveHistories
    w g j hf β dirs keep p U u hu hNeutral
  change read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => splitAlg (substitute (X i))))) =
      (T : ℂ)^2 * ∑ S : Valid, ∑ H : Hs S, ∫ᵛ y, F S y
        ∂[ContinuousLinearMap.mul ℝ ℂ; row S H] at hRaw
  change (∑ S, read (finiteWindowTransferWord w (K S).colors ((K S).directions dirs) p (ν S))) =
    scale * read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i)))))
  simp only [hRow]
  rw [hRaw, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => mul_left_comm _ _ _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
