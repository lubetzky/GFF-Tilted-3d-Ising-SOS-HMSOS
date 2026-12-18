-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumTree
public import TiltedIsing.Impl.Reference.C3WardVacuumIncomingSeries

/-! # The occupied scalar shell integrated against the restored measures -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

/-- The cumulant of the actual occupied incoming vertices is the integral
of the signed tree sum on the same product of restored measures. A
colour imbalance gives a zero integrand before taking any norm. -/
theorem packet7C3WardVacuumCumulant_eq_integral_markedTree
    {n : ℕ} [Nonempty (Fin n)] (P : GMT20Parameters) (c L T : ℝ) [Fact (0 < T)]
    (j : ℕ) (z a : ℂ) (f : Fin n → ℕ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (hf : ∀ i, Even (f i))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] :
    let μ i := referenceUV_restoreCoefficient T (K i)
    let V (i : Fin n) := ∑ u : Finset (Fin (4*irDim c L)),
      (∫ᵛ x, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ (f i)
        (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x (.inl k))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ i]) • basis _ u
    let D := Matrix.diagonal (packet7C3WardShellVacuumCovariance P c L j z)
    let σ := jetKernelOneStepInputEnum f
    let role := referenceUV_torusPlacedRole β (fun _ _ => none (α := Fin 0))
    let probe x k :=
      packet7C3RetainedPositionProbe c L T a (β (σ.symm k).1 (σ.symm k).2)
        (x (σ.symm k).1 (.inl (σ.symm k).2))
    let C x := Matrix.of fun b w => ∑ k,
      probe x b (phiIdx k false) * packet7C3WardShellVacuumCovariance P c L j z k *
        probe x w (phiIdx k true)
    ExteriorAlgebra.algebraMapInv
        (gaussianCovarianceJointCumulant D (fun i => splitAlg (substitute (V i)))) =
      ∫ᵛ x, (if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
        let m := firstTreeRoleCount role .fastBlack
        let t := firstTreeRoleCount role .external
        let e := firstTreeBalancedRoleEnum role h
        gaussianMarkedTreeCoefficient (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) e)
          (fun b : Fin m => e (Fin.castAdd t (Fin.castAdd m b)))
          (fun w : Fin m => e (Fin.castAdd t (Fin.natAdd m w)))
          (fun _ => (0 : GeneratorSpace 0)) (C x) ∅
        else 0)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] := by
  intro μ V D σ role probe C
  rw [packet7C3WardVacuumCumulant_eq_integral_occupiedWords P c L T j z a f β K]
  simp_rw [packet7C3WardVacuumCumulant_eq_markedTree P c L T j z a β hf]
  rfl

end TiltedIsing.Impl.Reference
