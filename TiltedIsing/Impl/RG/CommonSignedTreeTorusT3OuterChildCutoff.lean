-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterChildReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory

/-! # Primitive input truncation of the native torus UV logarithm -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer

/-- Restrict the primitive input of the site moment before taking
the formal logarithm. The connected order is then read directly
from that logarithm. -/
@[expose] noncomputable def physicalT3OuterLogOrderAtInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    {n : ℕ} (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (k : ℕ) : Algebra n :=
  let A := torusFirstStepProjectSources T E X
  let V := ∑ p : ↥inputs, physicalTorusOuterSiteInput F β ξ hT cut y A p.val
  firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) V) k

/-- Putting the primitive cutoff on every input of the tuple gives
the same addresses as filtering the native histories. The compatible
deletion and emitted Fourier assignment remain in the native fibre. -/
@[expose] noncomputable def physicalT3OuterInputHistoryEquiv
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k n : ℕ}
    (inputs : Finset (TorusFirstTreesInput T J)) :
    (Σ p : Fin k → ↥inputs,
      TorusFirstStepBBFCoordinateIndex (d := n)
        (firstTreeInputWordFamily (physicalTorusOuterWords (Subtype.val ∘ p)))
        (fun j => (firstTreeInputSlotLabel (physicalTorusOuterWords (Subtype.val ∘ p)) j).2 != 0)) ≃
      {h : PhysicalTorusOuterHistory J k n // ∀ v, h.1 v ∈ inputs} where
  toFun h := ⟨⟨Subtype.val ∘ h.1, h.2⟩, fun v => (h.1 v).property⟩
  invFun h := ⟨fun v => ⟨h.val.1 v, h.property v⟩, h.val.2⟩
  left_inv := by rintro ⟨p, h⟩; rfl
  right_inv := by rintro ⟨⟨p, h⟩, hp⟩; rfl

private theorem outerInputTuple_coord_eq_sum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (A : RGTorusEdgeOrbit T → ℂ) {k n : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (I : Finset (Fin (2 * n))) (p : Fin (k + 1) → TorusFirstTreesInput T J) :
    let word := physicalTorusOuterWords p
    let label := firstTreeInputSlotLabel word
    (monomialBasis n).coord I
        ((((k + 1).factorial : ℂ)⁻¹) • gaussianCovarianceJointCumulant C (fun i =>
          ExteriorAlgebra.map (LinearMap.id.prod L) (physicalTorusOuterSiteInput F β ξ hT cut y A (p i)))) =
      ∑ h : TorusFirstStepBBFCoordinateIndex (d := n)
          (firstTreeInputWordFamily word) (fun j => (label j).2 != 0),
        physicalTorusOuterHistoryRow F β ξ hT cut y A C L I ⟨p, h⟩ := by
  intro word label
  rw [map_smul, smul_eq_mul, outerSiteInput_cumulant_coord F β ξ hT cut y A C L I p,
    torusFirstStep_bbfCoordinateSum_eq_tsum]
  simp only [tsum_fintype, ← mul_assoc]
  exact Finset.mul_sum _ _ _

/-- At a primitive cutoff and a positive formal connected order, this
is the finite UV sum over native histories and all labelled source
allocations, with an arbitrary exterior coordinate. -/
theorem physicalT3OuterLogOrderAtInputs_eq_allocatedSum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {m n : ℕ} (w : Fin m → E)
    (inputs : Finset (TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))))
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace n)
    (k : ℕ) (I : Finset (Fin (2 * n))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k + 1) n // ∀ v, h.1 v ∈ inputs}
    letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    physicalT3PreparedInteractionReadout
        (fun X => physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1)) w I =
      ∑ i : H, ∑ owner : Fin m → Fin (k + 1),
        physicalTorusFieldAllocatedCutoffRow F β ξ hT cut y C w L I i.val owner := by
  intro J H
  let _ : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let row (i : H) (X : CoefficientRgFiniteSource E) :=
    physicalTorusOuterHistoryRow F β ξ hT cut y (torusFirstStepProjectSources T E X) C L I i.val
  have hsum : (fun X => (monomialBasis n).coord I
      (physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1))) =
      (fun X => ∑ i : H, row i X) := by
    funext X
    let A := torusFirstStepProjectSources T E X
    let M := ExteriorAlgebra.map (LinearMap.id.prod L)
    let Y (p : ↥inputs) := physicalTorusOuterSiteInput F β ξ hT cut y A p.val
    let V := ∑ p, Y p
    have hseries : firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, M (Y p)) =
        firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) V := by
      rw [← map_sum M Y Finset.univ]
      ext j
      simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, map_pow, V]
    have hlog : physicalT3OuterLogOrderAtInputs F β ξ hT cut y X inputs C L (k + 1) =
        ∑ p : Fin (k + 1) → ↥inputs, (((k + 1).factorial : ℂ)⁻¹) •
          gaussianCovarianceJointCumulant C (fun i => M (Y (p i))) := by
      rw [firstSourceGaussianTupleCumulant_log_coefficient (m := k+1) C (fun p => M (Y p)), hseries]
      rfl
    rw [hlog, map_sum, ← (physicalT3OuterInputHistoryEquiv (k := k+1) (n := n) inputs).sum_comp
      (fun i : H => row i X), Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    exact outerInputTuple_coord_eq_sum F β ξ hT cut y A C L I (Subtype.val ∘ p)
  have ha (i : H) : ContDiffAt ℂ m (row i) 0 :=
    (physicalTorusOuterHistoryRow_analyticAt F β ξ hT cut y C L I i.val 0).contDiffAt
  rw [physicalT3PreparedInteractionReadout, coefficientRgSourceTaylorReadout, hsum,
    iteratedFDeriv_fun_sum_apply (fun i _ => ha i)]
  simp only [sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact physicalT3_outerHistoryRow_eq_allocatedSum F β ξ hT cut y w C L I i.val

end TiltedIsing.Impl.RG.Packet3

