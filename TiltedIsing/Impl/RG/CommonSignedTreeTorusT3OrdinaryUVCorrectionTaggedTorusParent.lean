-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterChildCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeRows
import Mathlib.Tactic

/-! # Primitive tags on the finite torus UV logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer
open scoped FirstSourceGaussianBanach

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Retag the primitive inputs before the torus Gaussian integration.
The covariance and emission are allowed to be the absorbed ones, with
the same quotient-site input and patch sign. -/
@[expose] noncomputable def physicalT3TorusTaggedLogOrder
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (inputs : Finset (TorusFirstTreesInput T J)) (tag : TorusFirstTreesInput T J → ι)
    {d : ℕ} (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (L : GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace d)
    (k : ℕ) (t : Option ι → ℂ) : Algebra d :=
  let M := ExteriorAlgebra.map (LinearMap.id.prod L)
  let V := ∑ P : inputs, t (some (tag P.val)) •
    M (physicalTorusOuterSiteInput D β ξ hT cut y X P.val)
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries (externalCovarianceFunctional C) V) (k+1)

/-- The ordinary tag polynomial of the original torus histories at a
fixed covariance and emission. In the absorbed case these data retain
their compensator dependence, and every row keeps its patch and native
exterior-coordinate factor. -/
@[expose] noncomputable def physicalT3TorusTaggedOrderPolynomial
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] [DecidableEq ι]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (inputs : Finset (TorusFirstTreesInput T J)) (tag : TorusFirstTreesInput T J → ι)
    {d : ℕ} (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (L : GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace d)
    (k : ℕ) (I : Finset (Fin (2*d))) : MvPolynomial (Option ι) ℂ := by
  classical
  let H := {h : PhysicalTorusOuterHistory J (k+1) d // ∀ i, h.1 i ∈ inputs}
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  exact ∑ h : H, MvPolynomial.monomial (physicalT3ChildTagCount (some ∘ tag ∘ h.val.1))
    (physicalTorusOuterHistoryRow D β ξ hT cut y X C L I h.val)

/-- At each fixed connected order the torus native histories evaluate
to the independently tagged finite logarithm. This identity is valid
at arbitrary covariance and emission, so it applies pointwise to the
compensator-dependent section data. -/
theorem physicalT3_torusTaggedOrderPolynomial_eval
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] [DecidableEq ι]
    (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ)
    (inputs : Finset (TorusFirstTreesInput T J)) (tag : TorusFirstTreesInput T J → ι)
    {d : ℕ} (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    (L : GeneratorSpace (Fintype.card Q[T]) →ₗ[ℂ] GeneratorSpace d)
    (k : ℕ) (I : Finset (Fin (2*d))) (t : Option ι → ℂ) :
    MvPolynomial.eval t (physicalT3TorusTaggedOrderPolynomial D β ξ hT cut y X inputs tag C L k I) =
      (monomialBasis d).coord I (physicalT3TorusTaggedLogOrder D β ξ hT cut y X inputs tag C L k t) := by
  classical
  let H := {h : PhysicalTorusOuterHistory J (k+1) d // ∀ i, h.1 i ∈ inputs}
  let _ : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let term (h : H) := physicalTorusOuterHistoryRow D β ξ hT cut y X C L I h.val *
    ∏ i, t (some (tag (h.val.1 i)))
  simp only [physicalT3TorusTaggedOrderPolynomial, map_sum, childTagMonomial_eval]
  change (∑ h : H, term h) = _
  unfold physicalT3TorusTaggedLogOrder
  rw [← firstSourceGaussianTupleCumulant_log_coefficient (m := k+1) C, map_sum,
    ← (physicalT3OuterInputHistoryEquiv (k := k+1) (n := d) inputs).sum_comp term,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  let p := Subtype.val ∘ P
  simp only [← firstSourceCumulantMultilinear_gaussian, MultilinearMap.map_smul_univ,
    map_smul, smul_eq_mul]
  have hTuple := outerSiteInput_cumulant_coord D β ξ hT cut y X C L I p
  simp only [p, Function.comp_apply] at hTuple
  rw [firstSourceCumulantMultilinear_gaussian, hTuple,
    torusFirstStep_bbfCoordinateSum_eq_tsum, tsum_fintype]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro hist _
  simp only [term, physicalT3OuterInputHistoryEquiv, Equiv.coe_fn_mk,
    physicalTorusOuterHistoryRow, Function.comp_apply]
  ring

end TiltedIsing.Impl.RG.Packet3

