-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferTerminalMasked
import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetIdentity
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord

/-! # Terminal Fourier readout pinned at the second source -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem terminalSourceTest_wrap_sourceOne (T : ℝ) [Fact (0 < T)] (n : ℤ × ℤ)
    (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
    let p := packet7C3WardPeriodicMode T n
    let F (y : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :=
      o4WardSamplingPhase (-p) (y (.inr 0)) * o4WardSamplingPhase p (y (.inr 1))
    referenceUV_liftSign (referenceUV_wrapImages T (.inr 1) x) *
      F (referenceUV_wrapReanchor T (.inr 1) x) = F x := by
  let swap : Fin 0 ⊕ Fin 2 → Fin 0 ⊕ Fin 2 :=
    Sum.elim Fin.elim0 (fun l => Sum.inr (if l = 0 then 1 else 0))
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hneg : packet7C3WardPeriodicMode T (-n) = -packet7C3WardPeriodicMode T n := by
    ext <;> simp [packet7C3WardPeriodicMode, mul_neg]
  have hw (l : Fin 2) :
      referenceUV_wrapReanchor T (.inr 0) (x ∘ swap) (.inr l) =
        referenceUV_wrapReanchor T (.inr 1) x (swap (.inr l)) := by
    rfl
  have h := p8TerminalSourceTest_wrap T (-n) (x ∘ swap)
  dsimp only at h ⊢
  simp only [referenceUV_liftSign, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at h ⊢
  rw [hw, hw, hneg, neg_neg] at h
  simp only [swap, Sum.elim_inr, if_pos rfl, if_neg h10, Function.comp_apply] at h
  rw [mul_comm] at h
  exact h.trans (mul_comm _ _)

private theorem terminalHistoryTest_sourceOne_eq_transferDensity
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (χ ψ : Fin q → Bool) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (keep : Fin 2 ≃ Σ k, Fin (src k)) (n : ℤ × ℤ)
    (y : ∀ k, (Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) :
    let T := packet7InitialRadius D/2*L
    let p := packet7C3WardPeriodicMode T n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
    let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := ∏ l, o4WardSamplingPhase (v l) (x l)
    let pos k := y (pick k).1 (.inl (pick k).2)
    let M := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (pos ∘ Sum.inl) (pos ∘ Sum.inr ∘ Sum.inl)
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
    (∏ l : Fin 2, (finiteWindowTransferCharacter T
      (y (keep l).1 (.inr (keep l).2)) (if l = 0 then -n else n))⁻¹) *
      nativePositionHistoryDensity A M H.1.val H.2.val =
      nativeMixedLabelledRestoredWordTest D g j L A e u H.1.val H.2.val pick χ ψ dirs keep
        (.inr 1) F y := by
  intro T p v e u F pos M
  unfold nativeMixedLabelledRestoredWordTest
  dsimp only
  let out : (Fin 0 ⊕ Fin 2) → ℝ × ℝ := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr)
    (fun l => y (keep l).1 (.inr (keep l).2))
  have hv (z : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) :
      (∏ l, o4WardSamplingPhase (v l) (z l)) =
        o4WardSamplingPhase (-p) (z (.inr 0)) * o4WardSamplingPhase p (z (.inr 1)) := by
    simp [Fintype.prod_sum_type, Fin.prod_univ_two, v]
  rw [referenceUV_markedDensity_eq_nativePositionHistoryDensity,
    nativeCenteredRetainedWord_coord_eq_one, mul_one]
  change _ = (referenceUV_liftSign (referenceUV_wrapImages T (.inr 1) out) *
    (∏ l, o4WardSamplingPhase (v l) (referenceUV_wrapReanchor T (.inr 1) out l))) * _
  rw [hv, terminalSourceTest_wrap_sourceOne T n out]
  exact congrArg (· * nativePositionHistoryDensity A M H.1.val H.2.val)
    (p8TerminalSourceTest_eq_transferCharacters T n out).symm

/-- One terminal history contributes its opposite-frequency Fourier readout
with the second source as the pin and the receiving torus area normalization. -/
theorem p8TerminalHistory_areaIntegral_eq_fourier_sourceOne
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
    (hb : A.blackVertex = fun k => (pick (.inl k)).1)
    (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
    (hf : ∀ k, Even (f k)) (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let p := packet7C3WardPeriodicMode T n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    let ν := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H root χ ψ dirs keep (.inr 1) U 1
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    let pos y k := y (pick k).1 (.inl (pick k).2)
    let M y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (pos y ∘ Sum.inl) (pos y ∘ Sum.inr ∘ Sum.inl)
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
    let integral := ((L : ℂ)^2)⁻¹ * (∫ᵛ y,
        (∏ l : Fin 2, (finiteWindowTransferCharacter T
          (y (keep l).1 (.inr (keep l).2)) (if l = 0 then -n else n))⁻¹) *
          nativePositionHistoryDensity A (M y) H.1.val H.2.val
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ])
    IsFiniteMeasure ν.variation ∧
      integral = ((c / 2 : ℝ) : ℂ)^2 * p8IndexedFourierChildReadout ν v := by
  intro D c T p v ν τ pos M integral
  obtain ⟨_, κ, _, hκ, hHistory⟩ := selectedPositionTorusHistory_weightedCoefficient P
  let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
  let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := ∏ l, o4WardSamplingPhase (v l) (x l)
  obtain ⟨coeff, he, hm, -⟩ := hHistory i g j hz hL 0 le_rfl hκ.le
    A e u pick χ ψ keep (.inr 1) dirs hd hb hw H hf (by simp : Even 0) root
  have hν : coeff U = ν := by
    rw [he U]
    exact congrArg _ (nativeCenteredRetainedWord_coord_eq_one 0)
  obtain ⟨hfin, -, hTest⟩ := hm U
  have hF : Measurable F := Finset.measurable_prod _ (fun l _ =>
    (o4WardSamplingPhase_continuous (v l)).measurable.comp (measurable_pi_apply l))
  have hB (x) : ‖F x‖ ≤ 1 := by simp [F, o4WardSamplingPhase_norm]
  rw [hν] at hfin hTest
  refine ⟨hfin, ?_⟩
  change integral = ((c / 2 : ℝ) : ℂ)^2 *
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])
  rw [hTest F hF 1 hB]
  have hScale : (((c / 2 : ℝ) : ℂ)^2) * ((T : ℂ)^2)⁻¹ = ((L : ℂ)^2)⁻¹ := by
    have hc : (((c / 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (packet7InitialRadius_half_pos D).ne'
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    rw [show (T : ℂ) = ((c / 2 : ℝ) : ℂ) * (L : ℂ) from Complex.ofReal_mul _ _]
    field_simp
  rw [← mul_assoc, hScale]
  apply congrArg ((((L : ℂ)^2)⁻¹) * ·)
  apply VectorMeasure.integral_congr_ae
  refine Filter.Eventually.of_forall fun y => ?_
  exact terminalHistoryTest_sourceOne_eq_transferDensity D g j L A pick H χ ψ dirs keep n y

/-- Summing the signed empty-placement histories of one terminal tuple
gives the Fourier read of their source-one anchored row. The conversion
from physical area to chart area remains on the Fourier side. -/
theorem p8TerminalPlacedTuple_areaIntegral_eq_anchoredFourier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r q : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ k, Fin (f k))
    (hb : A.blackVertex = fun k => (pick (.inl k)).1)
    (hw : A.whiteVertex = fun k => (pick (.inr (.inl k))).1)
    (root : Fin (r+1)) (χ ψ : Fin q → Bool)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (hd : ∀ k l, (dirs k l).length ≤ 2)
    (hf : ∀ k, Even (f k)) (keep : Fin 2 ≃ Σ k, Fin (src k))
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
    [∀ k, IsFiniteMeasure (U k).variation] (n : ℤ × ℤ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let p := packet7C3WardPeriodicMode T n
    let v : Fin 0 ⊕ Fin 2 → ℝ × ℝ := Sum.elim Fin.elim0 (fun l => if l = 0 then -p else p)
    let S := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let ν (H : S) := nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j L)
      A pick H root χ ψ dirs keep (.inr 1) U 1
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient T (U k))
    let pos y k := y (pick k).1 (.inl (pick k).2)
    let M y := nativeOrdinaryLabelledPlacementCovariance D g j L χ ψ
      (pos y ∘ Sum.inl) (pos y ∘ Sum.inr ∘ Sum.inl)
      (fun k => dirs (pick (.inl k)).1 (pick (.inl k)).2)
      (fun k => dirs (pick (.inr (.inl k))).1 (pick (.inr (.inl k))).2)
    let phase y := ∏ l : Fin 2, (finiteWindowTransferCharacter T
      (y (keep l).1 (.inr (keep l).2)) (if l = 0 then -n else n))⁻¹
    ((L : ℂ)^2)⁻¹ * (∫ᵛ y, phase y *
      ∑ H : S, nativePositionHistoryDensity A (M y) H.1.val H.2.val
        ∂[ContinuousLinearMap.mul ℝ ℂ; τ]) =
      ((c/2 : ℝ) : ℂ)^2 * p8IndexedFourierChildReadout (∑ H : S, ν H) v := by
  classical
  intro D c T p v S ν τ pos M phase
  let F (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) := ∏ l, o4WardSamplingPhase (v l) (x l)
  let e (l : Fin 0) : GeneratorSpace 0 := Pi.single (nativeCenteredRetainedGenerator l) 1
  let u := Finset.univ.image (@nativeCenteredRetainedGenerator 0)
  have hF : Measurable F := Finset.measurable_prod _ fun l _ =>
    (o4WardSamplingPhase_continuous (v l)).measurable.comp (measurable_pi_apply l)
  have hBound (x : (Fin 0 ⊕ Fin 2) → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
    simp [F, o4WardSamplingPhase_norm]
  have hFinite (k : Fin (r+1)) : IsFiniteMeasure (referenceUV_restoreCoefficient T (U k)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U k))
  letI : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite _
  let part (H : S) y := phase y * nativePositionHistoryDensity A (M y) H.1.val H.2.val
  have hInt (H : S) : τ.Integrable (part H) := by
    have hEq : part H = _ := funext fun y =>
      terminalHistoryTest_sourceOne_eq_transferDensity D g j L A pick H χ ψ dirs keep n y
    rw [hEq]
    obtain ⟨hm, K, hK⟩ := mixedRestoredWordTest_measurable_bounded
      D g j L hL A e u H.1.val H.1.property H.2.val pick χ ψ dirs keep (.inr 1) F hF 1 hBound
    exact Integrable.of_bound hm.aestronglyMeasurable K (ae_of_all _ hK)
  have hTerm (H : S) := p8TerminalHistory_areaIntegral_eq_fourier_sourceOne
    P i g j hz hL A pick hb hw H root χ ψ dirs hd hf keep U n
  have hν (H : S) : (ν H).Integrable F := by
    letI : IsFiniteMeasure (ν H).variation := (hTerm H).1
    exact Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hBound)
  simp only [Finset.mul_sum]
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hInt H), Finset.mul_sum]
  change _ = ((c/2 : ℝ) : ℂ)^2 * ∫ᵛ x, F x
    ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ H : S, ν H]
  rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun H _ => hν H), Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => (hTerm H).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
