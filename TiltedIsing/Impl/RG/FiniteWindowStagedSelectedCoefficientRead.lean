-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedSelectedSubsetRead
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseBridge
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing

/-! # Signed coefficient readback with several direction slots -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TwoRun
open TiltedIsing.Impl.Grassmann

private theorem stagedSelectedCoefficient_atPrescribedRatio_smul (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (o : Fin p ↪ Fin (r+1))
    (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β)) (multiplier : ℂ) :
    stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K multiplier =
      multiplier • stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K 1 := by
  unfold stagedMixedRetainedCoefficient_atPrescribedRatio
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [stagedMixedRetainedHistoryRow_atPrescribedRatio, pinnedHistoryPushforward,
    stagedMixedRetainedHistoryDensity_atPrescribedRatio, one_mul]
  rw [← VectorMeasure.map_smul, ← withDensityᵥ_smul']
  congr 2
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- The scaled connected cumulant on selected ordinary slots has the signed
outgoing presentation with one factor shared by all retained subsets. -/
theorem stagedCumulantTestWithCovariance_selectedVertices_eq_retainedCoefficients_atPrescribedRatio
    (w : Window) (ζ : ℂ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (o : Fin p ↪ Fin (r+1)) (multiplier : ℂ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let ord (i : Fin (r+1)) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    let factor := multiplier * ((r+1).factorial : ℂ)⁻¹ * ∏ i, (tt i).coeff
    multiplier * stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1)
      (fun i => if ord i then (tt i).ordinaryValue else (tt i).value) =
      ∑' K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β),
        (stagedRetainedTerm tt K (stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K factor)
          (stagedMixedRetainedCoefficient_finite_atPrescribedRatio w ζ j tt o K factor)).value u := by
  classical
  intro ord factor
  let β (i : Fin (r+1)) := (tt i).β
  let f (i : Fin (r+1)) := (tt i).f
  let Valid := { S : ∀ i, Finset (Fin (f i)) //
    0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S }
  let Ktype := NativePositionRetainedSubset f β
  letI : Finite Ktype := finite_retainedSubset _ _
  letI : Fintype Ktype := Fintype.ofFinite _
  let E : Valid ≃ Ktype :=
    { toFun := nativePositionRetainedSubsetOfSlots (fun i => (tt i).even_f) β
      invFun := fun K => ⟨K.slots, K.positive, K.balanced⟩
      left_inv := fun _ => rfl
      right_inv := fun K => by cases K; rfl }
  let a := stagedFieldUnit w
  let c := packet7InitialRadius w.D
  let T := stagedTorus w
  let dirs (i : Fin (r+1)) := (tt i).dirs
  let scale : ℂ := ((r+1).factorial : ℂ)⁻¹
  let read := (basis _).coord u
  let F (K : Ktype) (y : Pos K.degree 0) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a read K.colors
      (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl)
  let ν (K : Ktype) := stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K 1
  let val (K : Ktype) := ∫ᵛ x, F K x ∂[ContinuousLinearMap.mul ℝ ℂ; ν K]
  have hTest (K : Ktype) : Measurable (F K) ∧ ∃ B : ℝ, ∀ y, ‖F K y‖ ≤ B := by
    obtain ⟨hF, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a read
      K.colors (fun l => (K.directions dirs l).map ![(1,0),(0,1)])
    exact ⟨hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _), B, fun y => hB (y ∘ Sum.inl)⟩
  have hScale (K : Ktype) :
      (∫ᵛ y, nativeOrdinaryLabelledRetainedRead c w.L T a (scale • read) K.colors
        (fun l => (K.directions dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl)
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν K]) = scale * val K := by
    let : IsFiniteMeasure (ν K).variation := stagedMixedRetainedCoefficient_finite_atPrescribedRatio w ζ j tt o K 1
    obtain ⟨hF, B, hB⟩ := hTest K
    exact referenceUV_pair_const_mul (ν K) (F K)
      (Integrable.of_bound hF.aestronglyMeasurable B (.of_forall hB)) scale
  have hVal (K : Ktype) :
      (stagedRetainedTerm tt K (stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K factor)
          (stagedMixedRetainedCoefficient_finite_atPrescribedRatio w ζ j tt o K factor)).value u = factor * val K := by
    change 1 * (∫ᵛ x, F K x ∂[ContinuousLinearMap.mul ℝ ℂ;
      stagedMixedRetainedCoefficient_atPrescribedRatio w ζ j tt o K factor]) = _
    let : IsFiniteMeasure (ν K).variation := stagedMixedRetainedCoefficient_finite_atPrescribedRatio w ζ j tt o K 1
    obtain ⟨hF, B, hB⟩ := hTest K
    rw [one_mul, stagedSelectedCoefficient_atPrescribedRatio_smul, coefficientPair_complex_smul _ _ _ hF B hB]
    exact referenceUV_pair_const_mul (ν K) (F K)
      (Integrable.of_bound hF.aestronglyMeasurable B (.of_forall hB)) factor
  have hCumulant : stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1)
      (fun i => if ord i then (tt i).ordinaryValue else (tt i).value) =
      (∏ i, (tt i).coeff) * ∑ S : Valid, scale * val (E S) := by
    refine (stagedCumulantTestWithCovariance_selectedVertices_eq_positiveSubsetIntegrals_atPrescribedRatio w ζ j tt ord u hu).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    exact (stagedSelectedSubset_pair_eq_retainedCoefficient_atPrescribedRatio w ζ j tt o (scale • read) S).trans (hScale (E S))
  rw [hCumulant, tsum_fintype, ← Finset.mul_sum]
  calc
    _ = factor * ∑ S : Valid, val (E S) := by unfold factor scale; ring
    _ = factor * ∑ K : Ktype, val K :=
      congrArg (fun x => factor * x) (Fintype.sum_equiv E _ _ fun _ => rfl)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun K _ => (hVal K).symm

/-- The selected-ratio retained coefficient read for the scaled connected cumulant. -/
theorem stagedCumulantTest_selectedVertices_eq_retainedCoefficients
    (w : Window) (g : ℝ) (j : ℕ) {r p : ℕ}
    (tt : Fin (r+1) → StagedTerm w) (o : Fin p ↪ Fin (r+1)) (multiplier : ℂ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let ord (i : Fin (r+1)) := @decide (i ∈ Set.range o) (Classical.propDecidable _)
    let factor := multiplier * ((r+1).factorial : ℂ)⁻¹ * ∏ i, (tt i).coeff
    multiplier * stagedCumulantTest w g j u (r+1)
      (fun i => if ord i then (tt i).ordinaryValue else (tt i).value) =
      ∑' K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β),
        (stagedRetainedTerm tt K (stagedMixedRetainedCoefficient w g j tt o K factor)
          (stagedMixedRetainedCoefficient_finite w g j tt o K factor)).value u :=
  stagedCumulantTestWithCovariance_selectedVertices_eq_retainedCoefficients_atPrescribedRatio w (zAt w g j) j tt o multiplier u hu

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
