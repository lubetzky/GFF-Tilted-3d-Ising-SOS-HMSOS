-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardOccupiedExpansion
import all TiltedIsing.Impl.Reference.C3WardVacuumIncomingSeries
import all TiltedIsing.Impl.Reference.GMT17PrintedRecursiveSeries
import TiltedIsing.Impl.Reference.C3QuarticOccupiedChoices

/-! # Ordinary occupied-shell readouts with slow fields -/

public section

open Filter MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The connected ordinary shell map followed by a linear readout. -/
noncomputable def packet7C3OccupiedCumulantReadout {m n : ℕ} (C : Fin m → ℂ)
    (l : Algebra m →ₗ[ℂ] ℂ) : MultilinearMap ℂ (fun _ : Fin n => Alg m) ℂ :=
  l.compMultilinearMap ((firstSourceCumulantMultilinear (V := Fin n)
    (externalCovarianceFunctional (d := m) (Matrix.diagonal C))).compLinearMap
      (fun _ => (splitAlg.comp substitute).toLinearMap))

theorem packet7C3OccupiedCumulantReadout_apply {m n : ℕ} (C : Fin m → ℂ)
    (l : Algebra m →ₗ[ℂ] ℂ) (V : Fin n → Alg m) :
    packet7C3OccupiedCumulantReadout C l V =
      l (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (V i)))) := by
  simp only [packet7C3OccupiedCumulantReadout, MultilinearMap.compLinearMap_apply,
    LinearMap.compMultilinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    firstSourceCumulantMultilinear_gaussian]

/-- At any prescribed arity, an absolutely convergent coordinate expansion
of the incoming action gives the signed occupied expansion of the step
logarithm coefficient. In a quartic or kinetic application the readout
includes the finite Fourier volume factors. -/
theorem packet7C3StepLog_readout_hasSum_of_occupiedVertices
    {X : Type} {m : ℕ} (C : Fin m → ℂ) (V : Alg m) (W : X → Alg m)
    (hW : ∀ l : Alg m →ₗ[ℂ] ℂ, HasSum (fun x => l (W x)) (l V)) (n : ℕ)
    (l : Alg m →ₗ[ℂ] ℂ) :
    let R := packet7C3OccupiedCumulantReadout (n := n) C (l.comp phiEmbed.toLinearMap)
    HasSum (fun k : Fin n → X => ((n.factorial : ℂ)⁻¹) * R (fun i => W (k i)))
      (l (stepLogCoefficient C (substitute V) n)) := by
  classical
  intro R
  let b := basis m
  have hExpand (A : Fin n → Alg m) :
      R A = ∑ x : Fin n → Finset (Fin (4*m)), (∏ i, b.coord (x i) (A i)) * R (fun i => b (x i)) := by
    conv_lhs => rw [← funext (fun i : Fin n => b.sum_repr (A i))]
    simp only [R.map_sum, R.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  have hTerm (x : Fin n → Finset (Fin (4*m))) : HasSum
      (fun k : Fin n → X => (∏ i, b.coord (x i) (W (k i))) * R (fun i => b (x i)))
      ((∏ i, b.coord (x i) V) * R (fun i => b (x i))) := by
    have hProduct := GMT17Printed.hasSum_fin_product (fun i k => b.coord (x i) (W k))
      (fun i => (hW (b.coord (x i))).summable.norm)
    simp_rw [show ∀ i, (∑' r, b.coord (x i) (W r)) = b.coord (x i) V from
      fun i => (hW (b.coord (x i))).tsum_eq] at hProduct
    exact hProduct.mul_right (R (fun i => b (x i)))
  have hSum : HasSum (fun k : Fin n → X => R (fun i => W (k i))) (R (fun _ => V)) := by
    rw [hExpand (fun _ => V)]
    exact (hasSum_sum fun x (_ : x ∈ Finset.univ) => hTerm x).congr_fun
      (fun k => hExpand (fun i => W (k i)))
  have hRead : l (stepLogCoefficient C (substitute V) n) =
      ((n.factorial : ℂ)⁻¹) * R (fun _ => V) := by
    simp only [R, stepLogCoefficient_eq_cumulant, packet7C3OccupiedCumulantReadout_apply,
      map_smul, smul_eq_mul, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [hRead]
  exact hSum.mul_left ((n.factorial : ℂ)⁻¹)

/-- The readout of an occupied cumulant is the integral of its pointwise
position words against the original restored product of coefficient
measures. The rule applies to every finite diagonal shell covariance. -/
theorem packet7C3OccupiedCumulant_readout_eq_integral
    {n : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (f : Fin n → ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (C : Fin (irDim c L) → ℂ) (l : Algebra (irDim c L) →ₗ[ℂ] ℂ) :
    let μ i := referenceUV_restoreCoefficient T (K i)
    let W (i : Fin n) (x : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :=
      ExteriorAlgebra.ιMulti ℂ (f i)
        (fun k => packet7C3RetainedPositionProbe c L T a (β i k) (x (.inl k)))
    packet7C3OccupiedCumulantReadout C l
        (fun i => packet7C3WardOccupiedPolynomial c L T a (β i) (K i)) =
      ∫ᵛ x, packet7C3OccupiedCumulantReadout C l (fun i => W i (x i))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct μ] := by
  intro μ W
  letI restoredFinite (i : Fin n) : IsFiniteMeasure (μ i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T (K i))
  have hTest (i : Fin n) (u : Finset (Fin (4*irDim c L))) :
      (μ i).Integrable (fun x => (basis _).coord u (W i x)) := by
    obtain ⟨hmeas,B,hB⟩ := wardOccupiedProbe_coord_measurable_bounded c L T a (β i) u
    exact Integrable.of_bound hmeas.aestronglyMeasurable B (Eventually.of_forall hB)
  exact (referenceUV_coefficientProduct_pair_multilinear μ (basis (irDim c L))
    (packet7C3OccupiedCumulantReadout C l) W hTest).symm

end TiltedIsing.Impl.Reference
