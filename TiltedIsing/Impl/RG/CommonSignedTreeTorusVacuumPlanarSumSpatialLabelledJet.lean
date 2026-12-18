-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.TrivSqZeroExt
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-! # Two square-zero labelled source directions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped RightActions Topology

/-- The two labelled square-zero source variables over the coefficient
algebra. Their mixed coefficient survives even when the physical
directions coincide. -/
abbrev VacuumPlanarSpatialLabelledJet (B : Type*) :=
  TrivSqZeroExt (TrivSqZeroExt B B) (TrivSqZeroExt B B)

/-- The value, the two first derivatives, and the ordered mixed
derivative in the two labelled source slots. -/
@[expose] noncomputable def vacuumPlanarSpatial_labelledJet
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (f : A → B) (x u v : A) : VacuumPlanarSpatialLabelledJet B :=
  ⟨⟨f x, fderiv ℂ f x v⟩, ⟨fderiv ℂ f x u, fderiv ℂ (fun t => fderiv ℂ f t v) x u⟩⟩

private theorem vacuumPlanarSpatial_fderiv_product_slot
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B]
    (f g : A → B) {x : A} (a : A)
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    fderiv ℂ (fun t => f t * g t) x a =
      f x * fderiv ℂ g x a + fderiv ℂ f x a * g x := by
  rw [fderiv_fun_mul' hf hg]
  rfl

/-- The labelled two-jet preserves the product with its original
factor order. In particular the mixed coefficient carries both
allocations of one marked slot to each factor. -/
theorem vacuumPlanarSpatial_labelledJet_mul
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (f g : A → B) (x u v : A) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    vacuumPlanarSpatial_labelledJet (fun t => f t * g t) x u v =
      vacuumPlanarSpatial_labelledJet f x u v * vacuumPlanarSpatial_labelledJet g x u v := by
  let df (t : A) := fderiv ℂ f t v
  let dg (t : A) := fderiv ℂ g t v
  have hf' : AnalyticAt ℂ df x :=
    ((ContinuousLinearMap.apply ℂ B v).analyticAt _).comp hf.fderiv
  have hg' : AnalyticAt ℂ dg x :=
    ((ContinuousLinearMap.apply ℂ B v).analyticAt _).comp hg.fderiv
  have hLocal : (fun t => fderiv ℂ (fun y => f y * g y) t v) =ᶠ[𝓝 x]
      fun t => f t * dg t + df t * g t := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
    exact vacuumPlanarSpatial_fderiv_product_slot f g v hfy.differentiableAt hgy.differentiableAt
  have hMixed :
      fderiv ℂ (fun t => fderiv ℂ (fun y => f y * g y) t v) x u =
        (f x * fderiv ℂ dg x u + fderiv ℂ f x u * dg x) +
          (df x * fderiv ℂ g x u + fderiv ℂ df x u * g x) := by
    have hfg' : DifferentiableAt ℂ (fun t => f t * dg t) x := (hf.mul hg').differentiableAt
    have hf'g : DifferentiableAt ℂ (fun t => df t * g t) x := (hf'.mul hg).differentiableAt
    rw [hLocal.fderiv_eq, fderiv_fun_add hfg' hf'g, add_apply,
      vacuumPlanarSpatial_fderiv_product_slot f dg u hf.differentiableAt hg'.differentiableAt,
      vacuumPlanarSpatial_fderiv_product_slot df g u hf'.differentiableAt hg.differentiableAt]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · rfl
  · exact vacuumPlanarSpatial_fderiv_product_slot f g v hf.differentiableAt hg.differentiableAt
  · exact vacuumPlanarSpatial_fderiv_product_slot f g u hf.differentiableAt hg.differentiableAt
  · change _ = (f x * fderiv ℂ dg x u + df x * fderiv ℂ g x u) +
      (fderiv ℂ f x u * dg x + fderiv ℂ df x u * g x)
    exact hMixed.trans (by ac_rfl)

/-- Absolute summability of the four labelled coordinates implies
absolute summability in the square-zero coefficient algebra. -/
theorem vacuumPlanarSpatial_labelledJet_norm_summable
    {I B : Type*} [NormedRing B] (F : I → VacuumPlanarSpatialLabelledJet B)
    (h₀ : Summable (fun i => ‖(F i).fst.fst‖))
    (h₁ : Summable (fun i => ‖(F i).fst.snd‖))
    (h₂ : Summable (fun i => ‖(F i).snd.fst‖))
    (h₁₂ : Summable (fun i => ‖(F i).snd.snd‖)) :
    Summable (fun i => ‖F i‖) := by
  simpa only [TrivSqZeroExt.norm_def] using (h₀.add h₁).add (h₂.add h₁₂)

end TiltedIsing.Impl.RG.Packet3

