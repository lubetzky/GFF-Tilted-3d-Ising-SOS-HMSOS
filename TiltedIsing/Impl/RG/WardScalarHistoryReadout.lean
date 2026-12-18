-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardOrdinaryHistoryPair
public import TiltedIsing.Impl.RG.WardAbsoluteScalarHistory
import all TiltedIsing.Impl.Reference.LatticeMixedSignedWord
import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
import Mathlib.Tactic

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1

/-- A fully contracted signed history reads its scalar as the total mass
of the absolute row. Its only output position is the prescribed source
position, and the scalar test is constant there. -/
theorem wardScalarHistory_pair_eq_mass
    {r q : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (hRoot : 0 < src 0)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D/2*L
    let keepSource := fun _ : Fin 1 => (⟨0,⟨0,hRoot⟩⟩ : Σ i, Fin (src i))
    let word := nativeMixedLabelledRestoredWordTest D g j L A
      (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ H.1.val H.2.val pick χ ψ dirs
      keepSource (.inr 0) (fun _ => 1)
    let V (i : Fin (r+1)) := if i = 0 then U i else referenceUV_restoreCoefficient T (U i)
    let row := nativePositionPlacedHistoryRow (wardAbsoluteShellGeometry D g j L)
      A pick H 0 χ ψ dirs keepSource (.inr 0) U 1
    (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      row Set.univ := by
  intro T keepSource word V row
  let S := H.1.val
  let Y := ∀ i, (Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ
  let X := Fin S.toList.length → ℝ × ℝ
  let vol : Measure X := Measure.pi (fun _ : Fin S.toList.length =>
    (volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2)))
  let μ := referenceUV_coefficientProduct U
  let shifted (p : Y × X) := nativePositionHistoryPlacement A pick H 0 p.1 p.2
  let out (p : Y × X) : (Fin 0 ⊕ Fin 1) → ℝ × ℝ :=
    Sum.elim (fun l => shifted p (pick (.inr (.inr l))).1 (.inl (pick (.inr (.inr l))).2))
      (fun l => shifted p (keepSource l).1 (.inr (keepSource l).2))
  let den (p : Y × X) := word (shifted p)
  have hPair := wardOrdinaryHistory_pair_eq_central hf (by simp : Even 0) D g j L hL A
    (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ pick χ ψ dirs keepSource (.inr 0) H (fun _ => 1)
    measurable_const 1 (fun _ => norm_one.le) 0 U
  rw [show (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]) =
      ∫ᵛ y, (∫ x, den (y,x) ∂vol) ∂[ContinuousLinearMap.mul ℝ ℂ; μ] from hPair]
  have hShift : Measurable shifted := nativePositionHistoryPlacement_measurable A pick H 0
  have hOut : Measurable out := by
    apply Measurable.of_eval
    rintro (i | i)
    · exact i.elim0
    · exact ((measurable_pi_apply _).comp (measurable_pi_apply _)).comp hShift
  obtain ⟨hw, C, hC⟩ := mixedRestoredWordTest_measurable_bounded D g j L hL A
    (Fin.elim0 : Fin 0 → GeneratorSpace 0) ∅ S H.1.property H.2.val pick χ ψ dirs
    keepSource (.inr 0) (fun _ => 1) measurable_const 1 (fun _ => norm_one.le)
  haveI : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  haveI : ∀ _ : Fin S.toList.length, IsFiniteMeasure
      ((volume : Measure (ℝ × ℝ)).restrict (Metric.closedBall 0 (T/2))) :=
    fun _ => isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hd : Measurable den := hw.comp hShift
  have hdI : Integrable den (μ.variation.prod vol) :=
    Integrable.of_bound hd.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => hC (shifted p))
  have hRow : row = pinnedHistoryPushforward μ vol den out := by
    simp only [row, nativePositionPlacedHistoryRow, nativePositionConnectedHistoryRow,
      wardAbsoluteShellGeometry, nativePositionShellGeometryT, one_mul, id_eq]
    apply congrArg (fun F => pinnedHistoryPushforward μ vol F out)
    funext p
    symm
    unfold den word nativeMixedLabelledRestoredWordTest
    have hUnit : (monomialBasis 0).coord ∅ (ExteriorAlgebra.ιMulti ℂ 0 Fin.elim0) = 1 :=
      nativeCenteredRetainedWord_coord_eq_one 0
    simp only [referenceUV_liftSign, Fin.prod_univ_zero, mul_one, one_mul,
      referenceUV_markedDensity_eq_nativePositionHistoryDensity, hUnit]
    rfl
  rw [hRow]
  have hs := pinnedHistoryPushforward_spec μ vol den hd hdI out hOut
  letI := hs.1
  have h := hs.2.2 (fun _ => (1 : ℂ)) measurable_const 1 (fun _ => norm_one.le)
  simpa only [VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', one_mul] using h.symm

end TiltedIsing.Impl.RG.Weak51.WardMerger
