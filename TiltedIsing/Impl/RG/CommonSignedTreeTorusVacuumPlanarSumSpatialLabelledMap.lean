-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialLabelledJet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Coefficientwise maps of the two labelled source variables -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped RightActions Topology

/-- Apply a linear map to each of the four source coefficients. -/
@[expose] def vacuumPlanarSpatial_labelledMap
    {B D : Type*} [AddCommMonoid B] [Module ℂ B] [AddCommMonoid D] [Module ℂ D]
    (L : B →ₗ[ℂ] D) : VacuumPlanarSpatialLabelledJet B →ₗ[ℂ] VacuumPlanarSpatialLabelledJet D where
  toFun z := ⟨⟨L z.fst.fst, L z.fst.snd⟩, ⟨L z.snd.fst, L z.snd.snd⟩⟩
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      exact map_add L _ _
  map_smul' a z := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      exact map_smul L a _

/-- Gaussian evaluation and exterior coefficient projections apply
to the source variables coefficientwise. -/
theorem vacuumPlanarSpatial_labelledJet_map
    {A B D : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    (L : B →L[ℂ] D) (f : A → B) (x u v : A) (hf : AnalyticAt ℂ f x) :
    vacuumPlanarSpatial_labelledJet (L ∘ f) x u v =
      vacuumPlanarSpatial_labelledMap L.toLinearMap (vacuumPlanarSpatial_labelledJet f x u v) := by
  let F (y : A) := fderiv ℂ f y v
  have hDerivative (y : A) (hy : DifferentiableAt ℂ f y) :
      fderiv ℂ (L ∘ f) y = L.comp (fderiv ℂ f y) :=
    (L.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
  have hF : AnalyticAt ℂ F x :=
    ((ContinuousLinearMap.apply ℂ B v).analyticAt _).comp hf.fderiv
  have hLocal : (fun y => fderiv ℂ (L ∘ f) y v) =ᶠ[𝓝 x] (L ∘ F) := by
    filter_upwards [hf.eventually_analyticAt] with y hy
    rw [hDerivative y hy.differentiableAt]
    rfl
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · rfl
  · change (fderiv ℂ (L ∘ f) x) v = L ((fderiv ℂ f x) v)
    rw [hDerivative x hf.differentiableAt]
    rfl
  · change (fderiv ℂ (L ∘ f) x) u = L ((fderiv ℂ f x) u)
    rw [hDerivative x hf.differentiableAt]
    rfl
  · change (fderiv ℂ (fun y => fderiv ℂ (L ∘ f) y v) x) u = L ((fderiv ℂ F x) u)
    rw [hLocal.fderiv_eq, (L.hasFDerivAt.comp x hF.differentiableAt.hasFDerivAt).fderiv]
    rfl

/-- A scalar augmentation and its section apply coefficientwise as
algebra homomorphisms on the labelled source algebra. -/
@[expose] def vacuumPlanarSpatial_labelledAlgMap
    {B D : Type*} [Ring B] [Algebra ℂ B] [Ring D] [Algebra ℂ D] (π : B →ₐ[ℂ] D) :
    VacuumPlanarSpatialLabelledJet B →ₐ[ℂ] VacuumPlanarSpatialLabelledJet D where
  toFun := vacuumPlanarSpatial_labelledMap π.toLinearMap
  map_zero' := (vacuumPlanarSpatial_labelledMap π.toLinearMap).map_zero
  map_add' := (vacuumPlanarSpatial_labelledMap π.toLinearMap).map_add
  map_one' := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    · exact map_one π
    · exact map_zero π
    · exact map_zero π
    · exact map_zero π
  map_mul' x y := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    · exact map_mul π _ _
    · change π (x.fst.fst*y.fst.snd + x.fst.snd*y.fst.fst) =
        π x.fst.fst * π y.fst.snd + π x.fst.snd * π y.fst.fst
      simp only [map_add, map_mul]
    · change π (x.fst.fst*y.snd.fst + x.snd.fst*y.fst.fst) =
        π x.fst.fst * π y.snd.fst + π x.snd.fst * π y.fst.fst
      simp only [map_add, map_mul]
    · change π ((x.fst.fst*y.snd.snd + x.fst.snd*y.snd.fst) +
          (x.snd.fst*y.fst.snd + x.snd.snd*y.fst.fst)) =
        (π x.fst.fst * π y.snd.snd + π x.fst.snd * π y.snd.fst) +
          (π x.snd.fst * π y.fst.snd + π x.snd.snd * π y.fst.fst)
      simp only [map_add, map_mul]
  commutes' a := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
    · exact π.commutes a
    · exact map_zero π
    · exact map_zero π
    · exact map_zero π

/-- Central scalar coefficients stay central after adjoining the two
labelled square-zero variables. -/
theorem vacuumPlanarSpatial_labelledAlgMap_central
    {B : Type*} [Ring B] [Algebra ℂ B] (π : B →ₐ[ℂ] B)
    (hπ : ∀ a b, Commute (π a) b) (x y : VacuumPlanarSpatialLabelledJet B) :
    Commute (vacuumPlanarSpatial_labelledAlgMap π x) y := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext
  · exact hπ _ _
  · change π x.fst.fst * y.fst.snd + π x.fst.snd * y.fst.fst =
      y.fst.fst * π x.fst.snd + y.fst.snd * π x.fst.fst
    rw [(hπ x.fst.fst y.fst.snd).eq, (hπ x.fst.snd y.fst.fst).eq, add_comm]
  · change π x.fst.fst * y.snd.fst + π x.snd.fst * y.fst.fst =
      y.fst.fst * π x.snd.fst + y.snd.fst * π x.fst.fst
    rw [(hπ x.fst.fst y.snd.fst).eq, (hπ x.snd.fst y.fst.fst).eq, add_comm]
  · change (π x.fst.fst * y.snd.snd + π x.fst.snd * y.snd.fst) +
        (π x.snd.fst * y.fst.snd + π x.snd.snd * y.fst.fst) =
      (y.fst.fst * π x.snd.snd + y.fst.snd * π x.snd.fst) +
        (y.snd.fst * π x.fst.snd + y.snd.snd * π x.fst.fst)
    rw [(hπ x.fst.fst y.snd.snd).eq, (hπ x.fst.snd y.snd.fst).eq,
      (hπ x.snd.fst y.fst.snd).eq, (hπ x.snd.snd y.fst.fst).eq]
    ac_rfl

end TiltedIsing.Impl.RG.Packet3

