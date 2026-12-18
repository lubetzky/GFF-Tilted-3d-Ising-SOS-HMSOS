-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial
import Mathlib.Tactic

/-! # The signed field coefficient on its reflected physical support -/

public section

namespace TiltedIsing.Impl.RG.P188

open Lozenge Packet3

/-- At a fixed field tuple, the source dependence is the based monomial
series on its reflected support, with its ordering sign and Fermi
phase. The zero-jet guard is part of the exact identity. -/
theorem firstStepSourceField_eq_basedMonomials
    [LinearOrder FieldOccurrence] (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) (E : Finset CoefficientRgEdge)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let k := if 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
      initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (α i).1) x else 0
    (fun A : CoefficientRgFiniteSource E => coefficientRgFirstStepSourceField w p A n α x) =
      coefficientRgFirstStepUltravioletSource (fun _ μ => k * w (Finset.univ.image v) μ) E := by
  classical
  intro v k
  funext A
  by_cases h : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left h,
      coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport,
      coefficientRgFirstStepUltravioletSource, coefficientRgFirstStepSourcePart, k]
    rw [mul_right_comm, ← tsum_mul_left]
    apply tsum_congr
    intro μ
    by_cases hμ : μ = 0
    · simp [hμ]
    · simp only [ite_eq_right hμ]
      rw [← mul_assoc]
      apply congrArg (fun S : Finset FieldOccurrence =>
        initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (α i).1) x *
          w S μ * coefficientRgFirstStepSourceMonomial A μ)
      ext z
      simp only [Finset.mem_image, v]
  · simp [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, h, k,
      coefficientRgFirstStepUltravioletSource, coefficientRgFirstStepSourcePart]

/-- The ordered first-step endpoint and the scalar Taylor readout use
one monomial series after freezing the field tuple. -/
theorem firstStepOrderedSourceEndpoint_eq_basedTupleReadout
    [LinearOrder FieldOccurrence] (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (p : Fin 2 → ℝ × ℝ) (e : PosWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let k := if 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero then
      initialEndpoint_orderingSign v * infraredFermiPhase p (fun i => (α i).1) x else 0
    firstStepOrderedSourceEndpoint w p e n α x =
      coefficientRgSourceTupleReadout
        (coefficientRgFirstStepUltravioletSource (fun _ μ => k * w (Finset.univ.image v) μ))
        (e.1 :: e.2).get := by
  intro v k
  unfold firstStepOrderedSourceEndpoint
  congr 1
  funext E
  exact firstStepSourceField_eq_basedMonomials w p E n α x

end TiltedIsing.Impl.RG.P188
