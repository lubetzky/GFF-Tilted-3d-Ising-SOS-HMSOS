-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterSitePolynomial
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldImageOrder
import TiltedIsing.Impl.RG.DiracParityExchangeConnected

/-! # Native connected log with a freely chosen exterior test map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The zero-source positive connected order before choosing the
exterior test map. The integration uses the physical site covariance. -/
@[expose] noncomputable def uvFieldNativeTestLog
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {m : ℕ} (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m) (k : ℕ) : Algebra m :=
  firstSourceOrdinaryLogCoefficient
    (firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp
      (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap)
      (physicalTorusUVBareSiteInsertion F β ξ hT cut y ∅ 0)) k

private theorem uvFieldNativeTestLog_eq_assignedHistorySum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {m : ℕ} (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (k : ℕ) :
    let J := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := PhysicalTorusOuterHistory J (k+1) m
    let : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    uvFieldNativeTestLog F β ξ hT cut y C L (k+1) =
      ∑ h : H, physicalT3OuterEmissionAmplitude F β ξ hT cut y
        (torusFirstStepProjectSources T ∅ 0) C L h • physicalT3OuterEmittedWord h := by
  intro J H
  let : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let : Nonempty (Fin (k+1)) := ⟨0⟩
  let M := ExteriorAlgebra.map (LinearMap.id.prod L)
  let a := torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0
  let Y (p : TorusFirstTreesInput T J) := physicalTorusOuterSiteInput F β ξ hT cut y a p
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut y J a
  have ha : a = 0 := by funext e; simp [a, torusFirstStepProjectSources]
  have hV : (∑ p, M (Y p)) = M V := (map_sum M Y Finset.univ).symm
  have hseries :
      firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, M (Y p)) =
        firstSourceExternalMomentSeries ((externalCovarianceFunctional C).comp M.toLinearMap) V := by
    rw [hV]
    ext j
    simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_pow]
  let term (h : PhysicalTorusOuterHistory J (k+1) m) :=
    physicalT3OuterEmissionAmplitude F β ξ hT cut y a C L h • physicalT3OuterEmittedWord h
  apply (monomialBasis m).ext_elem
  intro U
  change (monomialBasis m).coord U _ = (monomialBasis m).coord U _
  have hlog : uvFieldNativeTestLog F β ξ hT cut y C L (k+1) =
      ∑ p : Fin (k+1) → TorusFirstTreesInput T J, (((k+1).factorial : ℂ)⁻¹) •
        gaussianCovarianceJointCumulant C (fun i => M (Y (p i))) := by
    rw [firstSourceGaussianTupleCumulant_log_coefficient (m := k+1) C (fun p => M (Y p)), hseries]
    unfold uvFieldNativeTestLog
    simp only [V, ha, J, Finset.image_empty, M]
  change (monomialBasis m).coord U _ = (monomialBasis m).coord U (∑ h, term h)
  rw [hlog, map_sum, map_sum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  rw [map_smul, smul_eq_mul, outerSiteInput_cumulant_coord,
    torusFirstStep_bbfCoordinateSum_eq_tsum, tsum_fintype, ← mul_assoc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun h _ => outerHistoryRow_coord F β ξ hT cut y a C L U ⟨p,h⟩

/-- The test-map log is the sum over the original allocated history
factors and their retained words. A fixed dummy mode assignment
indexes the histories before the outgoing word is applied. -/
theorem uvFieldNativeTestLog_eq_histories
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {m : ℕ} (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (slot : Fin (2*m)) (k : ℕ) :
    let J := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let H := {h : PhysicalTorusOuterHistory J (k+1) 1 // h.2.2.2.2 = fun _ => 0}
    let : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
    uvFieldNativeTestLog F β ξ hT cut y C L (k+1) =
      ∑ h : H, physicalT3OuterAllocatedBBFFactor F β ξ hT cut y C
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0 •
          ExteriorAlgebra.ιMulti ℂ (physicalT3OuterEmittedDegree h.val)
            (fun i => L (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val i))) := by
  intro J H
  let : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let a := torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0
  let term (h : PhysicalTorusOuterHistory J (k+1) m) :=
    physicalT3OuterEmissionAmplitude F β ξ hT cut y a C L h • physicalT3OuterEmittedWord h
  have hsum : uvFieldNativeTestLog F β ξ hT cut y C L (k+1) = ∑ h, term h :=
    uvFieldNativeTestLog_eq_assignedHistorySum F β ξ hT cut y C L k
  refine hsum.trans ((uvFieldHistory_sum_assignment (J := J) (k := k+1) (m := m) term).trans ?_)
  apply Finset.sum_congr rfl
  intro h _
  exact uvFieldHistory_sum_fourier_empty F β ξ hT cut y h.val C L slot

/-- A change of the test map obtained by translating the original
site slots preserves the tested log. Both the bare insertion and the
Gaussian functional are compared on the original site space. -/
theorem uvFieldNativeTestLog_eq_of_transport
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {m : ℕ} (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    (L L' : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace m)
    (M : GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] GeneratorSpace (Fintype.card X[T]))
    (hL : L'.comp M = L)
    (hC : ∀ Z, gaussianCovarianceFunctional C (ExteriorAlgebra.map M Z) =
      gaussianCovarianceFunctional C Z)
    (hV : ExteriorAlgebra.map M (physicalTorusUVBareSiteInsertion F β ξ hT cut y ∅ 0) =
      physicalTorusUVBareSiteInsertion F β ξ hT cut y ∅ 0) (k : ℕ) :
    uvFieldNativeTestLog F β ξ hT cut y C L' k =
      uvFieldNativeTestLog F β ξ hT cut y C L k := by
  unfold uvFieldNativeTestLog
  congr 1
  apply PowerSeries.ext
  intro j
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply]
  congr 1
  let V := physicalTorusUVBareSiteInsertion F β ξ hT cut y ∅ 0
  have hComm : (M.prodMap (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)).comp
      (LinearMap.id.prod L) = (LinearMap.id.prod L').comp M := by
    apply LinearMap.ext
    intro v
    exact Prod.ext rfl (LinearMap.congr_fun hL.symm v)
  change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod L') (V^j)) =
    externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod L) (V^j))
  have h := externalCovarianceFunctional_naturality_of_invariant C M
    (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m) hC
    (ExteriorAlgebra.map (LinearMap.id.prod L) (V^j))
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, hComm, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply, map_pow, hV] at h
  exact h

end TiltedIsing.Impl.RG.Packet3
