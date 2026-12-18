-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedVertices
import TiltedIsing.Impl.RG.FiniteWindowStagedMixedSubsets
import all TiltedIsing.Impl.RG.SelectedFiniteWindowTransferTupleRead

import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryWickDensity

/-! # Retained subsets with ordinary and direction vertices in prescribed slots -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock TwoRun
open TiltedIsing.Impl.Grassmann

/-- At a nonempty tested coordinate the staged cumulant keeps precisely the positive
balanced subsets, with each input integrated against its own slot measure. -/
theorem stagedCumulantTestWithCovariance_selectedVertices_eq_positiveSubsetIntegrals_atPrescribedRatio
    (w : Window) (ζ : ℂ) (j : ℕ) {r : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (ordinary : Fin (r + 1) → Bool)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let f (i : Fin (r+1)) := (tt i).f
    let β (i : Fin (r+1)) := (tt i).β
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let P (S : ∀ i, Finset (Fin (f i))) (y : ∀ i, Pos (f i) 0) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        if l ∈ S i then (0, phiGen (stagedJet w (β i l) ((tt i).rdirs l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c w.L T (stagedFieldUnit w) (β i l) ((tt i).rdirs l)
          (y i (.inl l)), 0))
    let read := (((r+1).factorial : ℂ)⁻¹) • (basis _).coord u
    stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1)
      (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value) =
      (∏ i, (tt i).coeff) *
        ∑ S : {S : ∀ i, Finset (Fin (f i)) //
          0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S},
          ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant
            (Matrix.diagonal (stagedShellCov w j ζ)) (P S.val y)))
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
              (stagedVertexMeasure tt ordinary)] := by
  classical
  intro f β c T P read
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : Fact (0 < packet7InitialRadius w.D / 2 * w.L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let μ := stagedVertexMeasure tt ordinary
  let : ∀ i, IsFiniteMeasure (μ i).variation := stagedVertexMeasure_finite tt ordinary
  let X (y : ∀ i, Pos (f i) 0) (i : Fin (r+1)) :=
    stagedWedge w (β i) (tt i).rdirs (y i ∘ Sum.inl)
  let v (y : ∀ i, Pos (f i) 0) (i : Fin (r+1)) : PreparedCoords w :=
    fun U => (basis _).coord U (X y i)
  have hShell (y : ∀ i, Pos (f i) 0) (i : Fin (r+1)) :
      packet9ShellOfCoordinates (v y i) = X y i := by
    apply (basis _).repr.injective
    apply Finsupp.ext
    intro U
    exact stagedShell_coord w (v y i) U
  have hpoint (y : ∀ i, Pos (f i) 0) : stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1) (v y) =
      read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedShellCov w j ζ))
        (fun i => splitAlg (substitute (X y i))))) := by
    rw [stagedCumulantTestWithCovariance_apply]
    simp only [hShell, read, LinearMap.smul_apply, smul_eq_mul]
  let term (S : ∀ i, Finset (Fin (f i))) := ∫ᵛ y, read (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedShellCov w j ζ)) (P S y)))
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ]
  let Good (S : ∀ i, Finset (Fin (f i))) :=
    0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S
  have hZero (S : {S // ¬ Good S}) : term S.val = 0 := by
    have h (y : ∀ i, Pos (f i) 0) : (basis _).coord u
        (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedShellCov w j ζ))
          (P S.val y))) = 0 :=
      auxiliaryTuple_discardedSubset_coord_zero_atRatio w.D w.L ζ j (fun i => (tt i).even_f) β
        (fun i => (tt i).dirs) S.val S.property y u hu
    simp only [term, read, LinearMap.smul_apply, h, smul_zero, VectorMeasure.integral_zero]
  have h := stagedMultilinearTest_selectedVertices_eq_integral w tt ordinary
    (stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1))
  change _ = (∏ i, (tt i).coeff) * ∫ᵛ y, stagedCumulantTestWithCovariance w (stagedShellCov w j ζ) u (r+1) (v y)
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] at h
  rw [h]
  congr 1
  simp only [hpoint]
  have hSum := nativeOrdinaryCumulantIntegral_eq_retainedSubsets_of_finiteVariation
    c w.L T (stagedFieldUnit w) (Matrix.diagonal (stagedShellCov w j ζ))
    β (fun i => (tt i).rdirs) μ read
  refine hSum.trans ?_
  change (∑ S, term S) = ∑ S : Subtype Good, term S.val
  rw [← Fintype.sum_subtype_add_sum_subtype Good term,
    Finset.sum_eq_zero (fun S _ => hZero S), add_zero]

/-- The selected-ratio expansion over positive balanced subsets. -/
theorem stagedCumulantTest_selectedVertices_eq_positiveSubsetIntegrals
    (w : Window) (g : ℝ) (j : ℕ) {r : ℕ}
    (tt : Fin (r + 1) → StagedTerm w) (ordinary : Fin (r + 1) → Bool)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    let f (i : Fin (r+1)) := (tt i).f
    let β (i : Fin (r+1)) := (tt i).β
    let c := packet7InitialRadius w.D
    let T := stagedTorus w
    let P (S : ∀ i, Finset (Fin (f i))) (y : ∀ i, Pos (f i) 0) (i : Fin (r+1)) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        if l ∈ S i then (0, phiGen (stagedJet w (β i l) ((tt i).rdirs l) (y i (.inl l))))
        else (nativeOrdinaryFastJet c w.L T (stagedFieldUnit w) (β i l) ((tt i).rdirs l)
          (y i (.inl l)), 0))
    let read := (((r+1).factorial : ℂ)⁻¹) • (basis _).coord u
    stagedCumulantTest w g j u (r+1)
      (fun i => if ordinary i then (tt i).ordinaryValue else (tt i).value) =
      (∏ i, (tt i).coeff) *
        ∑ S : {S : ∀ i, Finset (Fin (f i)) //
          0 < ∑ i, (S i).card ∧ NativePositionSlotsBalanced β S},
          ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant
            (Matrix.diagonal (stagedStepCov w g j)) (P S.val y)))
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
              (stagedVertexMeasure tt ordinary)] :=
  stagedCumulantTestWithCovariance_selectedVertices_eq_positiveSubsetIntegrals_atPrescribedRatio w (zAt w g j) j tt ordinary u hu

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
