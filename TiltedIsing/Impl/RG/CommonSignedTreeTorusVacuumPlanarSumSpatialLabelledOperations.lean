-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledMap
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Finite operations on the labelled source coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Topology

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]

/-- A source-independent coefficient is the constant term of its jet. -/
theorem vacuumPlanarSpatial_labelledJet_const (c : B) (x u v : A) :
    vacuumPlanarSpatial_labelledJet (fun _ : A => c) x u v =
      ⟨⟨c,0⟩,⟨0,0⟩⟩ := by
  simp only [vacuumPlanarSpatial_labelledJet, fderiv_const_apply, ContinuousLinearMap.zero_apply]
  rfl

/-- The two source variables preserve addition of analytic germs. -/
theorem vacuumPlanarSpatial_labelledJet_add
    (f g : A → B) (x u v : A) (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    vacuumPlanarSpatial_labelledJet (fun t => f t + g t) x u v =
      vacuumPlanarSpatial_labelledJet f x u v + vacuumPlanarSpatial_labelledJet g x u v := by
  let df (t : A) := fderiv ℂ f t v
  let dg (t : A) := fderiv ℂ g t v
  have hf' : AnalyticAt ℂ df x :=
    ((ContinuousLinearMap.apply ℂ B v).analyticAt _).comp hf.fderiv
  have hg' : AnalyticAt ℂ dg x :=
    ((ContinuousLinearMap.apply ℂ B v).analyticAt _).comp hg.fderiv
  have hLocal : (fun t => fderiv ℂ (fun y => f y + g y) t v) =ᶠ[𝓝 x] fun t => df t + dg t := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
    rw [fderiv_fun_add hfy.differentiableAt hgy.differentiableAt]
    rfl
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · rfl
  · change (fderiv ℂ (fun t => f t + g t) x) v = (fderiv ℂ f x) v + (fderiv ℂ g x) v
    rw [fderiv_fun_add hf.differentiableAt hg.differentiableAt]
    rfl
  · change (fderiv ℂ (fun t => f t + g t) x) u = (fderiv ℂ f x) u + (fderiv ℂ g x) u
    rw [fderiv_fun_add hf.differentiableAt hg.differentiableAt]
    rfl
  · change (fderiv ℂ (fun t => fderiv ℂ (fun y => f y+g y) t v) x) u =
      fderiv ℂ df x u + fderiv ℂ dg x u
    rw [hLocal.fderiv_eq, fderiv_fun_add hf'.differentiableAt hg'.differentiableAt]
    rfl

/-- Multiplying by a source-independent scalar scales each coefficient. -/
theorem vacuumPlanarSpatial_labelledJet_smul
    (c : ℂ) (f : A → B) (x u v : A) (hf : AnalyticAt ℂ f x) :
    vacuumPlanarSpatial_labelledJet (fun t => c • f t) x u v =
      c • vacuumPlanarSpatial_labelledJet f x u v := by
  let L : B →L[ℂ] B := c • ContinuousLinearMap.id ℂ B
  exact vacuumPlanarSpatial_labelledJet_map L f x u v hf

/-- Finite sums of labelled source germs are read coefficientwise. -/
theorem vacuumPlanarSpatial_labelledJet_sum
    {I : Type*} (s : Finset I) (f : I → A → B) (x u v : A)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    vacuumPlanarSpatial_labelledJet (fun t => ∑ i ∈ s, f i t) x u v =
      ∑ i ∈ s, vacuumPlanarSpatial_labelledJet (f i) x u v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact vacuumPlanarSpatial_labelledJet_const 0 x u v
  | insert i s hi ih =>
    have hi' := hf i (Finset.mem_insert_self i s)
    have hs j (hj : j ∈ s) := hf j (Finset.mem_insert_of_mem hj)
    have ht := Finset.analyticAt_fun_sum s hs
    simp_rw [Finset.sum_insert hi]
    rw [vacuumPlanarSpatial_labelledJet_add _ _ _ _ _ hi' ht, ih hs]

end TiltedIsing.Impl.RG.Packet3

