-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSectionReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryPlaneUVLocalFibre
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionCoefficient
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialRawDegrees
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # The physical prepared plane quartic on a complete correction section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge

private theorem sectionOuter_alternating
    [LinearOrder FieldOccurrence] {m : ℕ} {p : Fin 2 → ℝ × ℝ}
    (V : Finset Pt) (J : JetKernel p) (sites : ℕ ≃ HexCoord) (orders : Finset ℕ)
    (read : ℕ → SourceWord → Finset (Fin (2 * m)) → ℂ)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let U := vacuumPlanarSpatialRestrict V (physicalT3PlaneOuterRaw J sites orders read) []
    jetKernelOneStepAlternating (U n) a x = U n a x := by
  intro U
  apply vacuumPlanarSpatial_correctionCarry_eq
  intro σ
  have hp : (∀ i, (x ∘ σ) i ∈ V) ↔ (∀ i, x i ∈ V) := by
    constructor
    · intro h i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (σ.symm i)
    · intro h i
      exact h (σ i)
  by_cases hx : ∀ i, x i ∈ V
  · simp only [U, vacuumPlanarSpatialRestrict, ite_eq_left hx, ite_eq_left (hp.mpr hx),
      physicalT3PlaneOuterRaw, sourceRGRawAdd, ite_true,
      physicalT3_planeOuterPrimitive_perm, J.antisymmetric, mul_add]
  · simp only [U, vacuumPlanarSpatialRestrict, ite_eq_right hx, ite_eq_right (mt hp.mp hx),
      mul_zero]

private theorem coord_sectionPolynomial_eq_quartic
    {m d : ℕ} (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V) (K : Raw)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2 * d))) (hI : I.card = 4) (hcut : 4 ≤ cut) :
    (monomialBasis d).coord I
        (ExteriorAlgebra.map emit (vacuumPlanarSpatial_rawPolynomial V cut ix K)) =
      (Nat.factorial 4 : ℂ)⁻¹ * ∑ a : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
        K 4 a (Subtype.val ∘ x) *
          (monomialBasis d).coord I
            (ExteriorAlgebra.ιMulti ℂ 4 (fun j => emit (vacuumPlanarSpatial_jetGenerator ix
              (a j, x j)))) := by
  rw [vacuumPlanarSpatial_rawPolynomial_eq_degreeSum]
  simp only [map_sum]
  let aTerm (n : ℕ) :=
    (n.factorial : ℂ)⁻¹ * ∑ y : Fin n → JetLeg × V,
      K n (fun j => (y j).1) (fun j => (y j).2.val) *
        (monomialBasis d).coord I
          (ExteriorAlgebra.ιMulti ℂ n (fun j => emit (vacuumPlanarSpatial_jetGenerator ix (y j))))
  have hTerm (n : ℕ) :
      (monomialBasis d).coord I (ExteriorAlgebra.map emit (if 2 ≤ n ∧ Even n then
        (n.factorial : ℂ)⁻¹ • ∑ y : Fin n → JetLeg × V,
          K n (fun j => (y j).1) (fun j => (y j).2.val) •
            ExteriorAlgebra.ιMulti ℂ n (fun j => vacuumPlanarSpatial_jetGenerator ix (y j))
        else 0)) = if 2 ≤ n ∧ Even n then aTerm n else 0 := by
    by_cases hn : 2 ≤ n ∧ Even n
    · simp only [ite_eq_left hn, aTerm, map_sum, map_smul, smul_eq_mul,
        ExteriorAlgebra.map_apply_ιMulti, Function.comp_def]
    · simp only [ite_eq_right hn, map_zero]
  simp_rw [hTerm]
  rw [Finset.sum_eq_single 4]
  · rw [ite_eq_left (show 2 ≤ 4 ∧ Even 4 by decide)]
    let e := Equiv.arrowProdEquivProdArrow (Fin 4) (fun _ => JetLeg) (fun _ => ↥V)
    unfold aTerm
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    rfl
  · intro n _ hn
    have hz (y : Fin n → JetLeg × V) :
        (monomialBasis d).coord I
          (ExteriorAlgebra.ιMulti ℂ n (fun j => emit (vacuumPlanarSpatial_jetGenerator ix
            (y j)))) = 0 :=
      Reference.coord_ιMulti_eq_zero_of_card_ne _ (by rwa [hI, ne_comm])
    simp only [aTerm, hz, mul_zero, Finset.sum_const_zero, ite_self]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hcut))).elim

/-- On the complete finite plane section, the physical depth-zero prepared
quartic paired with the emitted wedge is the quartic coordinate of the
finite sum of correction log orders. This uses the original ordered outer
kernel, including the compensator and its Fermi phases. The initial
kinetic subtraction and the zero-depth prescribed row have zero quartic
coefficient. The identity is pointwise in the outer coefficient table,
so it also applies when that table varies with ordinary tags. -/
theorem uvQuarticParent_planeReadback_of_completeSection
    [LinearOrder FieldOccurrence] {b m d : ℕ} {p : Fin 2 → ℝ × ℝ}
    (A : AdaptedInfraredCutoffData) (V₀ : JetKernel A.shell.p)
    (F : PhysicalT3PlanePrefixCutoff) (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (V : Finset Pt) (cut R : ℕ) (hF : F.correction = uvPlaneCorrectionSection V cut R)
    (g : JetKernelOneStepPairingData p) (J : JetKernel p) (sites : ℕ ≃ HexCoord)
    (orders : Finset ℕ) (read : ℕ → SourceWord → Finset (Fin (2 * b)) → ℂ)
    (ix : Fin m ≃ JetLeg × V) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (hcut : Fintype.card (JetLeg × V) ≤ 2 * cut) (hfour : 4 ≤ 2 * cut)
    (I : Finset (Fin (2 * d))) (hI : I.card = 4) :
    let U := physicalT3PlaneOuterRaw J sites orders read
    let H (k : ℕ) := (PhysicalT2BulkHistory.state A V₀ k).1
    let K := physicalT3PlanePrepared (physicalKernelChart A false) F H l g
      (vacuumPlanarSpatialRestrict V U) 0 []
    let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod LinearMap.id)).toLinearMap
    (Nat.factorial 4 : ℂ)⁻¹ * (∑ a : Fin 4 → JetLeg, ∑ x : Fin 4 → V,
      K 4 a (Subtype.val ∘ x) *
        (monomialBasis d).coord I
          (ExteriorAlgebra.ιMulti ℂ 4 (fun j => emit (vacuumPlanarSpatial_jetGenerator ix
            (a j, x j))))) =
      ∑ r ∈ Finset.range (R + 1), (monomialBasis d).coord I (ExteriorAlgebra.map emit
        (vacuumPlanarSpatial_positivePart m
          (firstSourceOrdinaryLogCoefficient
            (firstSourceExternalMomentSeries E
              (vacuumPlanarSpatial_rawPolynomial V (2 * cut) ix (U []))) (r + 1)))) := by
  intro U H K C E
  let Q := (uvPlaneCorrectionSection V cut R).field g (vacuumPlanarSpatialRestrict V U) []
  have hQ (a : Fin 4 → JetLeg) (x : Fin 4 → V) : K 4 a (Subtype.val ∘ x) =
      Q 4 a (Subtype.val ∘ x) := by
    dsimp only [K, H, Q]
    rw [physicalT3_ordinaryPlanePrepared_zero_quartic_eq_outer_add_correction]
    change F.correction.field g (vacuumPlanarSpatialRestrict V U) [] 4 a (Subtype.val ∘ x) = _
    rw [hF]
  simp only [hQ]
  rw [← coord_sectionPolynomial_eq_quartic V (2 * cut) ix Q emit I hI hfour]
  rw [uvPlaneCorrectionSection_polynomial_eq_logOrders_of_alternating V cut R g U ix hcut
    (sectionOuter_alternating V J sites orders read)]
  simp only [map_sum, E, C]

end TiltedIsing.Impl.RG.Packet3
