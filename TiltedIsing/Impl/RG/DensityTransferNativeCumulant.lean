-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
public import TiltedIsing.Impl.Reference.NativeLagRows
import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing

/-! # Transfer-word cumulants at the complex receiving covariance -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Restore each vertex with its assigned source transfers before taking
the cumulant at the native receiving covariance. The equivalent
integral keeps these characters on their own vertices. -/
theorem nativeTransferWord_cumulant_read_eq_integral
    (w : Window) (g : ℂ) (j : ℕ) {k : ℕ} {f m : Fin k → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (q : ∀ i, Fin (m i) → ℤ × ℤ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (read : Alg (irDim (packet7InitialRadius w.D) w.L) →ₗ[ℂ] ℂ) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance w.D g w.L j)
    let word i := finiteWindowTransferWord w (β i) (dirs i) (q i) (U i)
    let V (i : Fin k) (y : (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => nativeOrdinaryOccurrenceJet c w.L T a (β i l)
        ((dirs i l).map ![(1,0),(0,1)]) (y (.inl l)))
    let phase (i : Fin k) (y : (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :=
      ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q i l))⁻¹
    let μ i := referenceUV_restoreCoefficient T (U i)
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (word i))))) =
      ∫ᵛ y, (∏ i, phase i (y i)) *
        read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (V i (y i))))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] := by
  classical
  intro c T a C word V phase μ
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let allFinite (i : Fin k) : IsFiniteMeasure (μ i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (U i))
  let b := basis (irDim c w.L)
  let F := centeredCumulantTest (n := k) C read
  let v i y := phase i y • V i y
  have hCoord (i : Fin k) (S : Finset (Fin (4*irDim c w.L))) :
      (fun y => b.coord S (v i y)) = fun y =>
        nativeOrdinaryLabelledRetainedRead c w.L T a (b.coord S) (β i)
          (fun l => (dirs i l).map ![(1,0),(0,1)]) (y ∘ Sum.inl) * phase i y := by
    funext y
    simp only [v, map_smul, smul_eq_mul]
    exact mul_comm _ _
  have hInt (i : Fin k) (S : Finset (Fin (4*irDim c w.L))) :
      (μ i).Integrable (fun y => b.coord S (v i y)) := by
    rw [hCoord]
    obtain ⟨hMeas, B, hB⟩ := finiteWindowTransferTest_measurable_bounded c w.L T a S (β i)
      (fun l => (dirs i l).map ![(1,0),(0,1)]) (q i)
    exact Integrable.of_bound hMeas.aestronglyMeasurable B (ae_of_all _ hB)
  have hWord (i : Fin k) :
      (∑ S, (∫ᵛ y, b.coord S (v i y) ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • b S) =
        word i := by
    calc
      _ = ∑ S, b.coord S (word i) • b S := by
        apply Finset.sum_congr rfl
        intro S _
        congr 1
        rw [hCoord]
        exact (finiteWindowTransferWord_coord w (β i) (dirs i) (q i) (U i) S).symm
      _ = word i := b.sum_repr _
  have h := referenceUV_coefficientProduct_pair_multilinear μ b F v hInt
  simp_rw [hWord] at h
  simpa only [v, F.map_smul_univ, smul_eq_mul, F, centeredCumulantTest_apply] using h.symm

/-- The coordinate read of the restored transfer-word cumulant. -/
theorem nativeTransferWord_cumulant_eq_integral
    (w : Window) (g : ℂ) (j : ℕ) {k : ℕ} {f m : Fin k → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (q : ∀ i, Fin (m i) → ℤ × ℤ)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :
    let c := packet7InitialRadius w.D
    let T := c/2*w.L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters w.D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance w.D g w.L j)
    let read := (basis _).coord u
    let word i := finiteWindowTransferWord w (β i) (dirs i) (q i) (U i)
    let V (i : Fin k) (y : (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ (f i) (fun l => nativeOrdinaryOccurrenceJet c w.L T a (β i l)
        ((dirs i l).map ![(1,0),(0,1)]) (y (.inl l)))
    let phase (i : Fin k) (y : (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) :=
      ∏ l, (finiteWindowTransferCharacter T (y (.inr l)) (q i l))⁻¹
    let μ i := referenceUV_restoreCoefficient T (U i)
    read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (word i))))) =
      ∫ᵛ y, (∏ i, phase i (y i)) *
        read (phiEmbed (gaussianCovarianceJointCumulant C (fun i => splitAlg (substitute (V i (y i))))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] :=
  nativeTransferWord_cumulant_read_eq_integral w g j β dirs q U ((basis _).coord u)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
