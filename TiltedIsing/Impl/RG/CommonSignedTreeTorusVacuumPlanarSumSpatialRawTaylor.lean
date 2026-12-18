-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeEvaluation
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # The ordered exterior polynomial preserves the labelled Taylor coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped ContDiff FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarRawTaylorRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarRawTaylorSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

/-- Restricting the raw input to the positions used by the finite
polynomial preserves every summand. -/
theorem vacuumPlanarSpatial_rawPolynomial_restrict
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (U : SourceWord → Raw)
    (w : SourceWord) :
    vacuumPlanarSpatial_rawPolynomial V cut ix (vacuumPlanarSpatialRestrict V U w) =
      vacuumPlanarSpatial_rawPolynomial V cut ix (U w) := by
  unfold vacuumPlanarSpatial_rawPolynomial
  apply Finset.sum_congr rfl
  intro y _
  rw [vacuumPlanarSpatialRestrict, ite_eq_left (fun j => (y.2 j).2.property)]

/-- The original source normalizations commute with the finite ordered
exterior realization. The result includes the empty source word. -/
theorem vacuumPlanarSpatial_rawPolynomial_taylor
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (f : A → Raw) (x₀ : A) (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀)
    (direction : CoefficientRgEdge → A) (w : SourceWord) :
    let F (t : A) := vacuumPlanarSpatial_rawPolynomial V cut ix (f t)
    (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length F x₀ (direction ∘ w.get) =
      vacuumPlanarSpatial_rawPolynomial V cut ix (vacuumPlanarSpatialTaylorInput f direction x₀ w) := by
  intro F
  let Y := VacuumPlanarSpatialJetWord V cut
  let v (y : Y) := ((List.ofFn y.2).map (fun a => ExteriorAlgebra.ι ℂ
    (vacuumPlanarSpatial_jetGenerator ix a))).prod
  let L (y : Y) : ℂ →L[ℂ] Algebra m :=
    (((y.1.val.factorial : ℂ)⁻¹ • LinearMap.id).smulRight (v y)).toContinuousLinearMap
  let t (y : Y) (a : A) := f a y.1.val (fun j => (y.2 j).1) (fun j => (y.2 j).2.val)
  have ht (y : Y) : AnalyticAt ℂ (t y) x₀ := hf _ _ _
  have ha (y : Y) : AnalyticAt ℂ (L y ∘ t y) x₀ := ((L y).analyticAt _).comp (ht y)
  have hF : F = fun a => ∑ y : Y, (L y ∘ t y) a := rfl
  have hd : iteratedFDeriv ℂ w.length (fun a => ∑ y : Y, (L y ∘ t y) a) x₀ =
      ∑ y : Y, iteratedFDeriv ℂ w.length (L y ∘ t y) x₀ :=
    iteratedFDeriv_fun_sum_apply (fun y _ => (ha y).contDiffAt)
  rw [hF, hd, sum_apply, Finset.smul_sum]
  unfold vacuumPlanarSpatial_rawPolynomial
  apply Finset.sum_congr rfl
  intro y _
  have h := (L y).iteratedFDeriv_comp_left (show ContDiffAt ℂ (w.length : ℕ∞ω) (t y) x₀ from
    (ht y).contDiffAt) (i := w.length) le_rfl
  have hdir : (w.map direction) = List.ofFn (direction ∘ w.get) := (List.ofFn_getElem_eq_map w direction).symm
  refine (congrArg ((w.length.factorial : ℂ)⁻¹ • ·)
    (DFunLike.congr_fun h (direction ∘ w.get))).trans ?_
  unfold vacuumPlanarSpatialTaylorInput
  rw [hdir, sourceDirectionalDerivative_ofFn (ht y)]
  change (w.length.factorial : ℂ)⁻¹ • (L y) (iteratedFDeriv ℂ w.length (t y) x₀ (direction ∘ w.get)) = _
  rw [← map_smul]
  rfl

end TiltedIsing.Impl.RG.Packet3

