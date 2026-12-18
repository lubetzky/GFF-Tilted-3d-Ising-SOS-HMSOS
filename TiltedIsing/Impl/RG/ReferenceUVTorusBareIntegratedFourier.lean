-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareIntegratedLog
public import TiltedIsing.Impl.RG.ReferenceUVTorusBareFourier
import Mathlib.Tactic

/-! # Identifying the independent bare vertex integrals -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem toSquareTorus_sub (L : ℝ) (x y : ℝ × ℝ) :
    referenceUV_toSquareTorus L (x-y) = referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y :=
  Prod.ext (AddCircle.coe_sub L x.1 y.1) (AddCircle.coe_sub L x.2 y.2)

set_option backward.isDefEq.respectTransparency false in
/-- The finite Fourier density is continuous on the spatial torus. -/
theorem referenceUV_densityOnTorus_continuous (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (ω : Bool) : Continuous (referenceUV_densityOnTorus L hL M ω) := by
  unfold referenceUV_densityOnTorus
  apply continuous_finsetSum
  intro k _
  unfold referenceUV_densityPhase
  exact (((fourier (-k.1)).continuous.comp continuous_fst).mul
    ((fourier (-k.2)).continuous.comp continuous_snd)).smul continuous_const

private theorem positionDensity_eq_densityOnTorus (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    referenceUV_positionDensity L hL M ω x =
      referenceUV_densityOnTorus L hL M ω (referenceUV_toSquareTorus L x) := by
  rw [referenceUV_densityOnTorus_lift_eq_positionProbes]
  simp [referenceUV_positionDensity, referenceUV_colourLinear, Module.Basis.constr_apply_fintype, psiB, psiW, blackVector, whiteVector]

private theorem density_eq_at_lift (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    referenceUV_positionDensity L hL M ω (referenceUV_squareCellLift L z) =
      referenceUV_densityOnTorus L hL M ω z := by
  rw [positionDensity_eq_densityOnTorus, referenceUV_squareCellLift_quotient]

set_option backward.isDefEq.respectTransparency false in
/-- The source vertex integrated on its one-site bare chart is the
same density insertion integrated over the reference torus. -/
theorem referenceUV_bareSpatialVertex_integral_source
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i)) (i : Fin q) :
    let j : Fin (r+q) := finSumFinEquiv (Sum.inr i)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ j x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r q j => m)) =
      ∫ z : ReferenceUVSquareTorus L, φ i (referenceUV_squareCellLift L z) •
        referenceUV_densityOnTorus L hL M (χ i) z := by
  intro j m
  let f (x : ℝ × ℝ) := φ i x • referenceUV_positionDensity L hL M (χ i) x
  have hcell := referenceUV_squareCellLift_preserving L
  have hcell' : (volume : Measure (ReferenceUVSquareTorus L)).map (referenceUV_squareCellLift L) = m :=
    hcell.map_eq
  have hf : StronglyMeasurable f := by
    unfold f
    simp_rw [positionDensity_eq_densityOnTorus]
    exact (hφ i).stronglyMeasurable.smul
      ((referenceUV_densityOnTorus_continuous L hL M (χ i)).stronglyMeasurable.comp_measurable
        (referenceUV_toSquareTorus_measurable L))
  calc
    _ = ∫ z, f z ∂m := by
      unfold j ReferenceUVBareFinVertexSites referenceUV_bareSpatialVertex
      rw [show (finSumFinEquiv (m := r) (n := q)).symm
        (finSumFinEquiv (Sum.inr i)) = Sum.inr i from finSumFinEquiv.symm_apply_apply _]
      change (∫ x : Unit → ℝ × ℝ, f (x ()) ∂(Measure.pi fun _ => m)) = _
      exact (measurePreserving_piUnique (fun _ : Unit => m)).integral_comp' f
    _ = ∫ z : ReferenceUVSquareTorus L, f (referenceUV_squareCellLift L z) := by
      rw [← hcell']
      exact integral_map hcell.measurable.aemeasurable hf.aestronglyMeasurable
    _ = _ := by simp only [f, density_eq_at_lift L hL M (χ i)]

set_option backward.isDefEq.respectTransparency false in
/-- Integrating a coupling vertex on the spatial bare chart inserts
the original Fourier interaction, with the order of its two density
positions reconciled by evenness of the potential. -/
theorem referenceUV_bareSpatialVertex_integral_coupling
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (i : Fin r) :
    let j : Fin (r+q) := finSumFinEquiv (Sum.inl i)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ j x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r q j => m)) =
      referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v) := by
  intro j m
  let X := ℝ × ℝ
  let T := ReferenceUVSquareTorus L
  let lift := referenceUV_squareCellLift L
  let F (x : X × X) := v (referenceUV_toSquareTorus L (x.1-x.2)) •
    (referenceUV_positionDensity L hL M false x.1 * referenceUV_positionDensity L hL M true x.2)
  let G (z : T × T) := v (z.1-z.2) •
    (referenceUV_densityOnTorus L hL M false z.1 * referenceUV_densityOnTorus L hL M true z.2)
  have hρ (ω : Bool) : StronglyMeasurable (referenceUV_positionDensity L hL M ω) := by
    rw [show referenceUV_positionDensity L hL M ω =
      fun x => referenceUV_densityOnTorus L hL M ω (referenceUV_toSquareTorus L x) from
        funext (positionDensity_eq_densityOnTorus L hL M ω)]
    exact (referenceUV_densityOnTorus_continuous L hL M ω).stronglyMeasurable.comp_measurable
      (referenceUV_toSquareTorus_measurable L)
  have hF : StronglyMeasurable F :=
    (hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
      (measurable_fst.sub measurable_snd))).stronglyMeasurable.smul
      (((hρ false).comp_measurable measurable_fst).mul ((hρ true).comp_measurable measurable_snd))
  have hcell := (referenceUV_squareCellLift_preserving L).prod (referenceUV_squareCellLift_preserving L)
  calc
    _ = ∫ z, F z ∂m.prod m := by
      unfold j ReferenceUVBareFinVertexSites referenceUV_bareSpatialVertex
      rw [show (finSumFinEquiv (m := r) (n := q)).symm
        (finSumFinEquiv (Sum.inl i)) = Sum.inl i from finSumFinEquiv.symm_apply_apply _]
      change (∫ x : Fin 2 → X, F (x 0,x 1) ∂(Measure.pi fun _ => m)) = _
      haveI : IsFiniteMeasure m := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
      exact (measurePreserving_finTwoArrow m).integral_comp' F
    _ = ∫ z : T × T, F (lift z.1,lift z.2) := by
      have hmap : (volume : Measure (T × T)).map (fun z => (lift z.1,lift z.2)) = m.prod m :=
        hcell.map_eq
      rw [← hmap]
      exact integral_map hcell.measurable.aemeasurable hF.aestronglyMeasurable
    _ = ∫ z : T × T, G z := by
      apply integral_congr_ae
      filter_upwards [] with z
      unfold F G lift
      rw [toSquareTorus_sub L, referenceUV_squareCellLift_quotient, referenceUV_squareCellLift_quotient,
        density_eq_at_lift, density_eq_at_lift]
    _ = _ := referenceUV_bareInteraction_reversedDensityOrder_eq_fourier_of_even L M v hv hev

end TiltedIsing.Impl.RG
