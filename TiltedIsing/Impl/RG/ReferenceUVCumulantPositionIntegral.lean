-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import Mathlib.MeasureTheory.Integral.Pi
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import Mathlib.Tactic

/-! # Independent vertex integrals in a connected coefficient

The normalized Gaussian cumulant commutes with
independent integration of its bare vertex insertions. Expanding in
finite bases reduces the interchange to scalar product Fubini.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem multilinear_integral_pi
    {I J E A : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (b : Module.Basis J ℂ E) (F : MultilinearMap ℂ (fun _ : I => E) A)
    (v : ∀ i, X i → E) (hv : ∀ i, Integrable (v i) (μ i)) :
    Integrable (fun x => F (fun i => v i (x i))) (Measure.pi μ) ∧
      (∫ x, F (fun i => v i (x i)) ∂Measure.pi μ) =
        F (fun i => ∫ z, v i z ∂μ i) := by
  classical
  letI : FiniteDimensional ℂ E := Module.Finite.of_basis b
  let B (a : I → J) := F fun i => b (a i)
  let p (a : I → J) (i : I) (z : X i) := b.coord (a i) (v i z)
  have hexpand (w : I → E) : F w =
      ∑ a : I → J, (∏ i, b.coord (a i) (w i)) • B a := by
    have hrepr (i : I) : (∑ j, b.coord j (w i) • b j) = w i := b.sum_repr (w i)
    conv_lhs => rw [← funext hrepr]
    simp only [F.map_sum, F.map_smul_univ, B]
  have hint (a : I → J) (i : I) : Integrable (p a i) (μ i) :=
    (b.coord (a i)).toContinuousLinearMap.integrable_comp (hv i)
  have hp (a : I → J) : Integrable (fun x : ∀ i, X i => ∏ i, p a i (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep (hint a)
  have hpair (a : I → J) (i : I) :
      (∫ z, p a i z ∂μ i) = b.coord (a i) (∫ z, v i z ∂μ i) :=
    (b.coord (a i)).toContinuousLinearMap.integral_comp_comm (hv i)
  simp_rw [hexpand]
  refine ⟨integrable_finsetSum _ (fun a _ => (hp a).smul_const (B a)), ?_⟩
  rw [integral_finsetSum _ (fun a _ => (hp a).smul_const (B a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_const, integral_fintype_prod_eq_prod (p a)]
  simp_rw [hpair]

/-- The positionwise cumulant is integrable for independent
integrable vertex insertions, and its integral commutes with
the cumulant. -/
theorem referenceUV_gaussianCumulant_integrable_integral_pi
    {n d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (C : Matrix (Fin n) (Fin n) ℂ) (v : ∀ i, X i → GaussianExternalAlgebra n d)
    (hv : ∀ i, Integrable (v i) (μ i)) :
    Integrable (fun x => gaussianCovarianceJointCumulant C (fun i => v i (x i)))
      (Measure.pi μ) ∧
      (∫ x, gaussianCovarianceJointCumulant C (fun i => v i (x i)) ∂Measure.pi μ) =
        gaussianCovarianceJointCumulant C (fun i => ∫ z, v i z ∂μ i) := by
  classical
  let b := Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*n))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
  let F := firstSourceCumulantMultilinear (externalCovarianceFunctional (d := d) C) (V := I)
  have h (w : I → GaussianExternalAlgebra n d) :
      F w = gaussianCovarianceJointCumulant C w :=
    firstSourceCumulantMultilinear_gaussian C w
  have hfun : (fun x : ∀ i, X i => F (fun i => v i (x i))) =
      fun x => gaussianCovarianceJointCumulant C (fun i => v i (x i)) :=
    funext fun x => h _
  rw [← hfun, ← h (fun i => ∫ z, v i z ∂μ i)]
  exact multilinear_integral_pi (E := GaussianExternalAlgebra n d) μ b F v hv

/-- The actual Gaussian cumulant of the independently integrated
polynomials equals the integral of their positionwise cumulant.
The finite coefficient spaces permit arbitrary retained probes. -/
theorem referenceUV_gaussianCumulant_integral_pi
    {n d : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (C : Matrix (Fin n) (Fin n) ℂ) (v : ∀ i, X i → GaussianExternalAlgebra n d)
    (hv : ∀ i, Integrable (v i) (μ i)) :
    (∫ x, gaussianCovarianceJointCumulant C (fun i => v i (x i)) ∂Measure.pi μ) =
      gaussianCovarianceJointCumulant C (fun i => ∫ z, v i z ∂μ i) :=
  (referenceUV_gaussianCumulant_integrable_integral_pi μ C v hv).2

/-- Flattening the positions of independent vertices preserves the
product law, even when an individual slot law is a point mass. -/
theorem referenceUV_measurePreserving_vertexFlatten
    {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    {X : (Σ i, J i) → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving (fun (x : ∀ i, ∀ j : J i, X ⟨i,j⟩) (a : Σ i, J i) => x a.1 a.2)
      (Measure.pi fun i => Measure.pi fun j : J i => μ ⟨i,j⟩) (Measure.pi μ) := by
  let flatten := fun (x : ∀ i, ∀ j : J i, X ⟨i,j⟩) (a : Σ i, J i) => x a.1 a.2
  have hf : Measurable flatten :=
    Measurable.of_eval fun a => (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)
  refine ⟨hf, (Measure.pi_eq ?_).symm⟩
  intro box hb
  have hpre : flatten ⁻¹' (Set.univ.pi box) =
      Set.univ.pi (fun i => Set.univ.pi (fun j : J i => box ⟨i,j⟩)) := by
    ext x
    simp [flatten, Set.mem_univ_pi, Sigma.forall]
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hb), hpre, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

end TiltedIsing.Impl.RG
