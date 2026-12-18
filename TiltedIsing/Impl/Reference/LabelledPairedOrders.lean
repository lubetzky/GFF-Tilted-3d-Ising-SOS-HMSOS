-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import Mathlib.Tactic

/-! # Connected orders of the restored derivative-labelled input -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The independent restored coefficients can be paired before or
after taking their ordered shell cumulant. This is valid for the
centered pencil, with either the vacuum or the outgoing pair readout. -/
theorem nativeOrdinaryPairedJetWords_cumulant_eq_integral
    {b : ℕ} {f : Fin b → ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    let X (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin b) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l =>
        nativeOrdinaryOccurrenceJet c L T a (β i l) ((dirs i l).map ![(1,0),(0,1)]) (y i (.inl l)))
    let μ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i =>
      splitAlg (substitute (nativeOrdinaryPairedJetWord c L T a (β i) (dirs i) (U i)))))) =
      ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (X y i)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro X μ
  let m := irDim c L
  let v (i : Fin b) (y : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
    ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => nativeOrdinaryOccurrenceJet c L T a (β i l) ((dirs i l).map ![(1,0),(0,1)]) (y (.inl l)))
  let ν (i : Fin b) := referenceUV_restoreCoefficient T (U i)
  haveI allFinite (i : Fin b) : IsFiniteMeasure (ν i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let F : MultilinearMap ℂ (fun _ : Fin b => Alg m) ℂ := centeredCumulantTest C read
  have hI (i : Fin b) (u : Finset (Fin (4*m))) :
      (ν i).Integrable (fun y => (basis m).coord u (v i y)) :=
    by
      obtain ⟨hm, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
        ((basis m).coord u) (β i) (fun l => (dirs i l).map ![(1,0),(0,1)])
      exact Integrable.of_bound (hm.comp
        (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin (f i) ⊕ Fin 0))).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun y => hB (y ∘ Sum.inl))
  have h := referenceUV_coefficientProduct_pair_multilinear ν (basis m) F v hI
  change (∫ᵛ y, F (X y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
    F (fun i => nativeOrdinaryPairedJetWord c L T a (β i) (dirs i) (U i)) at h
  simpa only [F, centeredCumulantTest_apply] using h.symm

/-- Absolute convergence on the finite native exterior coordinates
suffices to assemble the independent input orders in a connected
coefficient. This retains the original factorial even when the
incoming orders are indexed by an infinite family. -/
theorem nativeOrdinaryPairedJetWords_stepLogCoefficient_hasSum_of_coordinates
    {I : Type*} (f : I → ℕ) (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (C : Fin (irDim c L) → ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (J : Alg (irDim c L)) (n : ℕ) :
    let Y (i : I) := nativeOrdinaryPairedJetWord c L T a (β i) (dirs i) (U i)
    (∀ u, Summable (fun i => ‖(basis _).coord u (Y i)‖)) →
    (∀ u, HasSum (fun i => (basis _).coord u (Y i)) ((basis _).coord u J)) →
    let μ (k : Fin n → I) :=
      referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U (k i)))
    let X (k : Fin n → I) (y : ∀ i, (Fin (f (k i)) ⊕ Fin 0) → ℝ × ℝ) (i : Fin n) :=
      ExteriorAlgebra.ιMulti ℂ (f (k i)) (fun l =>
        nativeOrdinaryOccurrenceJet c L T a (β (k i) l)
          ((dirs (k i) l).map ![(1,0),(0,1)]) (y i (.inl l)))
    HasSum (fun k : Fin n → I => (n.factorial : ℂ)⁻¹ *
      ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (X k y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ k])
      (read (stepLogCoefficient C (substitute J) n)) := by
  classical
  intro Y hs hJ μ X
  let m := irDim c L
  let C' := Matrix.diagonal C
  let F : MultilinearMap ℂ (fun _ : Fin n => Alg m) ℂ := centeredCumulantTest C' read
  let b := basis m
  have hsum : HasSum (fun p : Fin n → I => F (Y ∘ p)) (F (fun _ => J)) :=
    hasSum_basis_multilinear b F Y J hs hJ
  simp only [stepLogCoefficient_eq_cumulant, map_smul, smul_eq_mul]
  have hJ' : F (fun _ => J) =
      read (phiEmbed (gaussianCovarianceJointCumulant C' (fun _ : Fin n => splitAlg (substitute J)))) :=
    centeredCumulantTest_apply C' read (fun _ : Fin n => J)
  change HasSum _ ((n.factorial : ℂ)⁻¹ *
    read (phiEmbed (gaussianCovarianceJointCumulant C' (fun _ : Fin n => splitAlg (substitute J)))))
  rw [← hJ']
  refine (hsum.mul_left ((n.factorial : ℂ)⁻¹)).congr_fun fun k => ?_
  have hk : F (Y ∘ k) = ∫ᵛ y, read (phiEmbed (gaussianCovarianceJointCumulant C'
      (fun i => splitAlg (substitute (X k y i))))) ∂[ContinuousLinearMap.mul ℝ ℂ; μ k] :=
    (centeredCumulantTest_apply C' read (Y ∘ k)).trans
      (nativeOrdinaryPairedJetWords_cumulant_eq_integral c L T a (fun i => β (k i))
        (fun i => dirs (k i)) (fun i => U (k i)) C' read)
  exact congrArg ((n.factorial : ℂ)⁻¹ * ·) hk.symm

end TiltedIsing.Impl.Reference.Packet7R1
