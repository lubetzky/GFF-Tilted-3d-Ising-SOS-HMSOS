-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFiniteMoment
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionDegreeRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses

/-! # The projected exterior polynomial of a canonical native order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Weak51
open scoped ContDiff FirstSourceGaussianBanach

noncomputable local instance fieldNativeOrderTopologicalAdd (n : ℕ) :
    IsTopologicalAddGroup (Algebra n) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _
    (@NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance)

noncomputable local instance fieldNativeOrderSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem fieldPositivePart_map {m n : ℕ}
    (R : GeneratorSpace m →ₗ[ℂ] GeneratorSpace n) (Y : Algebra m) :
    vacuumPlanarSpatial_positivePart n (ExteriorAlgebra.map R Y) =
      ExteriorAlgebra.map R (vacuumPlanarSpatial_positivePart m Y) := by
  simp only [vacuumPlanarSpatial_positivePart, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_sub, grassmannScalarPart_exteriorMap, Algebra.coe_linearMap,
    AlgHom.commutes]

/-- At each native order the projected positive Taylor coefficient is
the Fourier emission of the same raw connected order. The finite section
keeps the original covariance and all angular and derivative labels. -/
theorem vacuumPlanarSpatial_projectedNativeOrderTaylor_eq_raw
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    {m : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (hcut : Fintype.card (JetLeg × V) ≤ 2*cut)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace G.modes)
    (r : ℕ) (w : SourceWord) (f : X → Raw) (x₀ : X) (direction : CoefficientRgEdge → X)
    (hf : ∀ n α x, AnalyticAt ℂ (fun t => f t n α x) x₀) :
    let K := vacuumPlanarSpatialRestrict V (vacuumPlanarSpatialTaylorInput f direction x₀)
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let P := (G.projection (physicalNativeShellChart A) 1).comp emit
    let E := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id P
    let F (t : X) := vacuumPlanarSpatial_positivePart G.modes
      (firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries E.toLinearMap
          (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t))) (r+1))
    (∀ u n (α : Fin n → JetLeg) (x : Fin n → Pt), 2*cut < n → K u n α x = 0) →
    (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length F x₀ (direction ∘ w.get) =
      ExteriorAlgebra.map P (vacuumPlanarSpatial_rawPolynomial V (2*cut) ix
        (vacuumPlanarSpatial_correctionOrderRaw g K w r)) := by
  intro K C P E F hK
  let Pₐ := ExteriorAlgebra.map P
  let L : Algebra m →L[ℂ] Algebra G.modes := Pₐ.toLinearMap.toContinuousLinearMap
  let E₀ := vacuumPlanarSpatial_shellMomentLinear C LinearMap.id LinearMap.id
  let Q (t : X) := vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (f t)
  let F₀ (t : X) := vacuumPlanarSpatial_positivePart m
    (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E₀.toLinearMap (Q t)) (r+1))
  have hMoment (Z : Algebra m) : E Z = Pₐ (E₀ Z) := by
    change finiteVolumeShellMoment C LinearMap.id P Z = _
    exact (congrArg (fun R => finiteVolumeShellMoment C LinearMap.id R Z)
      (LinearMap.comp_id P).symm).trans (field_shellMoment_map_surviving C LinearMap.id P Z)
  have hSeries (Z : Algebra m) :
      PowerSeries.map Pₐ.toRingHom (firstSourceExternalMomentSeries E₀.toLinearMap Z) =
        firstSourceExternalMomentSeries E.toLinearMap Z := by
    rw [firstSourceExternalMomentSeries_map]
    ext j
    simp only [firstSourceExternalMomentSeries,PowerSeries.coeff_mk,ContinuousLinearMap.coe_coe]
    exact congrArg ((j.factorial : ℂ)⁻¹ • ·) (hMoment (Z^j)).symm
  have hForm : F = L ∘ F₀ := by
    funext t
    change vacuumPlanarSpatial_positivePart G.modes
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E.toLinearMap (Q t)) (r+1)) =
      Pₐ (F₀ t)
    rw [← hSeries, ← firstSourceOrdinaryLogCoefficient_map]
    exact fieldPositivePart_map P _
  let M := (vacuumPlanarSpatial_positivePart m).toContinuousLinearMap
  have hQ : AnalyticAt ℂ Q x₀ :=
    vacuumPlanarSpatial_rawPolynomial_analyticAt V (2*cut) ix f x₀ hf
  have hF₀ : AnalyticAt ℂ F₀ x₀ :=
    (M.analyticAt _).comp (vacuumPlanarSpatial_logOrder_analyticAt E₀ hQ (r+1))
  have hDeriv := L.iteratedFDeriv_comp_left
    (show ContDiffAt ℂ (w.length : ℕ∞ω) F₀ x₀ from hF₀.contDiffAt) (i := w.length) le_rfl
  have hCoord := congrArg (fun h : ContinuousMultilinearMap ℂ (fun _ : Fin w.length => X)
      (Algebra G.modes) => h (direction ∘ w.get)) hDeriv
  have hRaw := vacuumPlanarSpatial_orderTaylor_eq_correctionOrderRaw_of_cutoff g V cut ix r hcut
    w f x₀ direction hf hK
  change (w.length.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ w.length F₀ x₀ (direction ∘ w.get) =
    vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (vacuumPlanarSpatial_correctionOrderRaw g K w r) at hRaw
  rw [hForm]
  exact (congrArg (((w.length.factorial : ℂ)⁻¹) • ·) hCoord).trans
    ((map_smul L _ _).symm.trans (congrArg L hRaw))

end TiltedIsing.Impl.RG.Packet3
