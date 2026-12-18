-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! # Scalar cumulants of integrated finite density vertices -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem scalar_multilinear_expand
    {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [Ring A] [Algebra ℂ A]
    (b : Module.Basis B ℂ A) (F : MultilinearMap ℂ (fun _ : I => A) ℂ) (z : I → A) :
    F z = ∑ a : I → B, (∏ i, b.coord (a i) (z i)) • F (fun i => b (a i)) := by
  classical
  conv_lhs => rw [← funext (fun i => b.sum_repr (z i))]
  simp only [F.map_sum, F.map_smul_univ]
  rfl

/-- Scalar continuous coordinates suffice for continuity of the complete
cumulant, using only the finite basis of the exterior space. -/
theorem referenceDensityCumulant_continuous_of_coordinates
    {I A B X : Type*} [Fintype I] [LinearOrder I] [Fintype B] [TopologicalSpace X]
    [Ring A] [Algebra ℂ A] (b : Module.Basis B ℂ A) (E : A →ₗ[ℂ] ℂ)
    (v : X → I → A) (hv : ∀ i j, Continuous (fun x => b.coord j (v x i))) :
    Continuous (fun x => firstSourceCumulantMultilinear E (v x)) := by
  classical
  have he (x : X) : firstSourceCumulantMultilinear E (v x) =
      ∑ a : I → B, (∏ i, b.coord (a i) (v x i)) •
        firstSourceCumulantMultilinear E (fun i => b (a i)) :=
    scalar_multilinear_expand b _ _
  rw [funext he]
  exact continuous_finsetSum _ fun a _ =>
    (continuous_finsetProd _ fun i _ => hv i (a i)).smul continuous_const

/-- Measurable scalar coordinates give a measurable complete cumulant. -/
theorem referenceDensityCumulant_measurable_of_coordinates
    {I A B X : Type*} [Fintype I] [LinearOrder I] [Fintype B] [MeasurableSpace X]
    [Ring A] [Algebra ℂ A] (b : Module.Basis B ℂ A) (E : A →ₗ[ℂ] ℂ)
    (v : X → I → A) (hv : ∀ i j, Measurable (fun x => b.coord j (v x i))) :
    Measurable (fun x => firstSourceCumulantMultilinear E (v x)) := by
  classical
  have he (x : X) : firstSourceCumulantMultilinear E (v x) =
      ∑ a : I → B, (∏ i, b.coord (a i) (v x i)) •
        firstSourceCumulantMultilinear E (fun i => b (a i)) :=
    scalar_multilinear_expand b _ _
  rw [funext he]
  exact Finset.measurable_sum _ fun a _ =>
    (Finset.measurable_prod _ fun i _ => hv i (a i)).mul measurable_const

/-- Independent integration of finite-basis scalar coordinates commutes
with the connected cumulant. The vertex integrals can be specified by
their linear readouts in the original exterior algebra. -/
theorem referenceDensityCumulant_integral_pi
    {I A B : Type*} [Fintype I] [LinearOrder I] [Fintype B]
    [Ring A] [Algebra ℂ A] (b : Module.Basis B ℂ A) (E : A →ₗ[ℂ] ℂ)
    {X : I → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (v : ∀ i, X i → A) (w : I → A)
    (hi : ∀ i j, Integrable (fun x => b.coord j (v i x)) (μ i))
    (hw : ∀ i j, (∫ x, b.coord j (v i x) ∂μ i) = b.coord j (w i)) :
    (∫ x, firstSourceCumulantMultilinear E (fun i => v i (x i)) ∂Measure.pi μ) =
      firstSourceCumulantMultilinear E w := by
  classical
  let F := firstSourceCumulantMultilinear E (V := I)
  let p (a : I → B) (i : I) (x : X i) := b.coord (a i) (v i x)
  let c (a : I → B) := F (fun i => b (a i))
  have he (z : I → A) : F z =
      ∑ a : I → B, (∏ i, b.coord (a i) (z i)) • c a :=
    scalar_multilinear_expand b F z
  have hp (a : I → B) : Integrable (fun x : ∀ i, X i => ∏ i, p a i (x i)) (Measure.pi μ) :=
    Integrable.fintype_prod_dep (fun i => hi i (a i))
  change (∫ x, F (fun i => v i (x i)) ∂Measure.pi μ) = F w
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => (hp a).smul_const (c a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_smul_const, integral_fintype_prod_eq_prod (p a)]
  simp_rw [p, hw]

end TiltedIsing.Impl.RG
