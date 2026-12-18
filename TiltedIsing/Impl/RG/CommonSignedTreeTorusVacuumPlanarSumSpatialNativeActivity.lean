-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeRows
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Sum native connected orders under the original absolute row mass -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- On a finite section, the labelled native coefficients have an
absolutely convergent series over connected order. The majorant is the
absolute mass over the individual restricted rows. -/
theorem vacuumPlanarSpatial_nativeActivity_hasSum_of_rowMass
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (e : SourceWord) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n a x, AnalyticAt ℂ (fun t => f t n a x) x₀) :
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1,(ix i).2.val) ((ix j).1,(ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    let L (r : ℕ) (t : A) := grassmannScalarPart m (firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries E (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t))) (r+1))
    let F (r : ℕ) := (e.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ e.length (L r) x₀ (direction ∘ e.get)
    let U := vacuumPlanarSpatialTaylorInput f direction x₀
    let UV := vacuumPlanarSpatialRestrict V U
    (∀ w n (a : Fin n → JetLeg) (x : Fin n → Pt), n > 2*cut → UV w n a x = 0) →
    Summable (fun i => ‖bulkVacuumBBFRow g UV e i‖) →
    Summable (fun r => ‖F r‖) ∧ HasSum F (∑' i, bulkVacuumBBFRow g UV e i) := by
  intro C E L F U UV hU habs
  let row := bulkVacuumBBFRow g UV e
  have hfiber (r : ℕ) : F r = ∑' j, row ⟨r,j⟩ :=
    (vacuumPlanarSpatial_nativeOrder_taylor_eq_boundedRows g V cut ix r e f x₀ direction hf).trans
      (vacuumPlanarSpatial_nativeOrder_rows_eq_section g V cut U e hU
        (habs.of_norm.sigma_factor r)).symm
  have hn (r : ℕ) : ‖F r‖ ≤ ∑' j, ‖row ⟨r,j⟩‖ := by
    rw [hfiber r]
    exact norm_tsum_le_tsum_norm (habs.sigma_factor r)
  have hmaj : Summable (fun r => ∑' j, ‖row ⟨r,j⟩‖) :=
    ((summable_sigma_of_nonneg (fun j => norm_nonneg (row j))).mp habs).2
  have hF : Summable (fun r => ‖F r‖) := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hn
  refine ⟨hF, hF.of_norm.hasSum_iff.mpr ?_⟩
  exact (tsum_congr hfiber).trans habs.of_norm.tsum_sigma.symm

end TiltedIsing.Impl.RG.Packet3

