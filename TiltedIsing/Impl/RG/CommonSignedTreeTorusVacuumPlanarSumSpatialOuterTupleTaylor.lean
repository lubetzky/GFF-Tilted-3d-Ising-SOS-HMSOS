-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTaylorMultiplicity
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor
import Mathlib.Tactic

/-! # Labelled Taylor readouts of the finite outer input tuples -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

private theorem vacuumPlanarSpatial_sourceMonomial_eq
    {J : Finset CoefficientRgEdge} (A : CoefficientRgFiniteSource J)
    (m : CoefficientRgFirstStepPlanarMultiIndex) :
    coefficientRgFirstStepSourceMonomial A m = mvMonomialValue (movingSourceExtend J A) m := rfl

private theorem vacuumPlanarSpatial_unitSourceMonomial
    (J : Finset CoefficientRgEdge) (m : CoefficientRgFirstStepPlanarMultiIndex) :
    coefficientRgFirstStepSourceMonomial (1 : CoefficientRgFiniteSource J) m =
      if m.support ⊆ J then 1 else 0 := by
  classical
  unfold coefficientRgFirstStepSourceMonomial
  by_cases hs : m.support ⊆ J
  · rw [ite_eq_left hs]
    exact Finset.prod_eq_one (fun e he => by rw [dite_eq_left (hs he)]; simp)
  · rw [ite_eq_right hs]
    obtain ⟨e,he,hej⟩ := Finset.not_subset.mp hs
    exact Finset.prod_eq_zero he (by
      rw [dite_eq_right hej]
      exact zero_pow (Finsupp.mem_support_iff.mp he))

/-- At any connected order, the labelled readout of the literal tuple
amplitude uses the edge multiplicities in its coefficient.
Repeated edge labels share the same coefficient and retain the common
source Taylor normalization. -/
theorem vacuumPlanarSpatial_outerTuple_labelledTaylor
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (J : Finset CoefficientRgEdge)
    (i : FirstTreeInputTupleIndex FirstSourceCombinedInput)
    {n : ℕ} (hn : n ≠ 0) (e : Fin n → J) :
    coefficientRgSourceTaylorReadout
      (fun A : CoefficientRgFiniteSource J => ∏ v, movingFirstSourceCoefficient Q w J A (i.2 v)) e =
        movingSourceTupleTaylor Q w (coefficientRgSourceTupleMultiIndex e) i *
          vacuumPlanarTaylorMultiplicity e := by
  classical
  let c (m : FirstBulkSourceMultiIndex) := movingSourceTupleTaylor Q w m i
  let f (A : CoefficientRgFiniteSource J) := ∏ v, movingFirstSourceCoefficient Q w J A (i.2 v)
  let k : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ := fun _ m => c m
  have hAbs : Summable (fun m : FirstBulkSourceMultiIndex =>
      if m = 0 ∨ ¬ m.support ⊆ J then 0 else ‖k ∅ m‖ * (1 : ℝ) ^ m.toMultiset.toList.length) := by
    have h := (movingSourceTupleTaylor_absEval Q w J (1 : CoefficientRgFiniteSource J) i).1
    apply h.of_nonneg_of_le
    · intro m
      split <;> positivity
    · intro m
      change _ ≤ ‖c m * mvMonomialValue (movingSourceExtend J (1 : CoefficientRgFiniteSource J)) m‖
      rw [← vacuumPlanarSpatial_sourceMonomial_eq, vacuumPlanarSpatial_unitSourceMonomial]
      by_cases hz : m = 0
      · simp [hz]
      by_cases hm : m.support ⊆ J <;> simp [hz, hm, k]
  have hfun : coefficientRgFirstStepUltravioletSource k J =
      fun A => f A - f 0 := by
    funext A
    have h := (movingSourceTupleTaylor_hasSum_sourcePart Q w J A i).tsum_eq
    simpa only [coefficientRgFirstStepUltravioletSource, coefficientRgFirstStepSourcePart,
      vacuumPlanarSpatial_sourceMonomial_eq, k, c, f] using h
  have hf : f = coefficientRgFirstStepUltravioletSource k J + (fun _ => f 0) := by
    funext A
    rw [Pi.add_apply, hfun]
    exact (sub_add_cancel (f A) (f 0)).symm
  obtain ⟨P,hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
    k J one_pos hAbs
  change coefficientRgSourceTaylorReadout f e = _
  rw [hf, coefficientRgSourceTaylorReadout,
    iteratedFDeriv_add_apply hP.analyticAt.contDiffAt (contDiffAt_const (c := f 0)),
    iteratedFDeriv_const_of_ne hn, Pi.zero_apply, add_zero]
  exact vacuumPlanar_ultravioletReadout_eq_multiplicity k J one_pos hAbs e

end TiltedIsing.Impl.RG.Packet3

