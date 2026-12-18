-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionOrderTaylor
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarPrimitiveCumulant
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionBranching
import Mathlib.Tactic

/-! # Signed finite canonical rows at every primitive and connected order -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann PowerSeries Transfer

private theorem nativeUVPlanarPrimitive_cumulant_comp
    {A A' B : Type*} [Ring A] [Algebra ℂ A] [Ring A'] [Algebra ℂ A']
    [Ring B] [Algebra ℂ B] (E : A' →ₗ[ℂ] B) (M : A →ₐ[ℂ] A')
    {r : ℕ} (P : Fin r → A) :
    firstSourceCumulantMultilinear (E.comp M.toLinearMap) P =
      firstSourceCumulantMultilinear E (fun i => M (P i)) := by
  classical
  unfold firstSourceCumulantMultilinear
  simp only [sum_apply, smul_apply]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Surjective f
  · simp only [hf, ite_true, firstSourceBlockMomentMultilinear_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_list_prod, List.map_map, Function.comp_def]
  · simp only [hf, ite_false, zero_apply]

private theorem nativeUVPlanarPrimitive_cumulant_eq_canonical
    {r m d : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (K : Fin (r+1) → Raw) :
    let C₀ : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let E := (externalCovarianceFunctional C₀).comp
      (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod emit)).toLinearMap
    let v := emit ∘ vacuumPlanarSpatial_jetGenerator ix
    vacuumPlanarSpatial_positivePart d
        (firstSourceCumulantMultilinear E
          (fun i => vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K i))) =
      ∑ i : VacuumPlanarSpatialBoundedColorIndex r cut,
        let a := vacuumPlanarSpatial_boundedColorDatum i
        (a.external.factorial : ℂ)⁻¹ •
          (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
            sourceRGRawColorContraction g (r+1) a
              (fun j => vacuumPlanarSpatialRestrict V (fun _ => K j) [])
              a.external α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  classical
  intro C₀ E v
  let J := VacuumPlanarSpatialJetWord V (2*cut)
  let word (a : J) := List.ofFn a.2
  let c (i : Fin (r+1)) (a : J) :=
    ((a.1.val.factorial : ℂ)⁻¹ * K i a.1.val (fun j => (a.2 j).1) (fun j => (a.2 j).2.val))
  let B (a : J) := ((word a).map (fun x => ExteriorAlgebra.ι ℂ
    (vacuumPlanarSpatial_jetGenerator ix x))).prod
  let M := ExteriorAlgebra.map
    ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod emit)
  have hInput (i : Fin (r+1)) :
      vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K i) = ∑ a : J, c i a • B a := rfl
  simp only [hInput]
  rw [(firstSourceCumulantMultilinear E).map_sum (fun i a => c i a • B a)]
  have hRow (t : Fin (r+1) → J) :
      firstSourceCumulantMultilinear E (fun i => B (t i)) =
        let words := word ∘ t
        let label := firstTreeInputSlotLabel words
        finiteVolumeBBFWordPolynomial C₀ (firstTreeInputWordFamily words)
          ((fun a : JetLeg × V => decide (a.1.1.val % 2 = 0)) ∘ label)
          (ix.symm ∘ label) (ix.symm ∘ label) (v ∘ label) := by
    change firstSourceCumulantMultilinear ((externalCovarianceFunctional C₀).comp M.toLinearMap)
      (fun i => B (t i)) = _
    rw [nativeUVPlanarPrimitive_cumulant_comp, firstSourceCumulantMultilinear_gaussian]
    dsimp only
    let words := word ∘ t
    let label := firstTreeInputSlotLabel words
    let black (a : JetLeg × V) := decide (a.1.1.val % 2 = 0)
    have heven (i : Fin (r+1)) : Even (words i).length := by
      simpa [words, word] using (Finset.mem_filter.mp (t i).1.property).2.2
    rw [finiteVolumeBBFWordPolynomial_eq_cumulant C₀ (firstTreeInputWordFamily words)
      (firstTreeInputWordFamily_even words heven)]
    congr 1
    funext i
    have hVec : firstTreeOriginalFastVectors (black ∘ label) (ix.symm ∘ label) (ix.symm ∘ label) +
          (fun j => (0, ((v) ∘ label) j)) =
        (((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod emit) ∘
          vacuumPlanarSpatial_jetGenerator ix) ∘ label := by
      funext j
      simp [firstTreeOriginalFastVectors, v, black, vacuumPlanarSpatial_jetGenerator, Function.comp_def]
    change M (B (t i)) = (firstTreeInputWordFamily words).insertion
      (firstTreeOriginalFastVectors (black ∘ label) (ix.symm ∘ label) (ix.symm ∘ label) +
        (fun j => (0, (v ∘ label) j))) i
    rw [hVec, firstTreeInputWordFamily_insertion]
    simp only [M, B, words, Function.comp_def, map_list_prod, List.map_map,
      ExteriorAlgebra.map_apply_ι]
  simp only [MultilinearMap.map_smul_univ, hRow]
  let e := vacuumPlanarSpatial_correctionTupleEquiv (r := r) V cut
  rw [← e.symm.sum_comp, Fintype.sum_sigma, map_sum]
  simp only [VacuumPlanarSpatialBoundedColorIndex, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro F _
  let f := fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).val
  exact vacuumPlanarSpatial_completeDegree_positive_eq_canonical g V ix f
    (fun i => (hmsosSampledShell_completeDegreeEquiv cut (F i)).property.1) K v

/-- On a fixed planar section the positive correction logarithm at
each primitive order is precisely the signed canonical colour sum.
The arity factorial appears once. All primitive allocations use the
same covariance and the same retained generators. -/
theorem physicalT3_nativeUVPlanarPrimitiveLog_eq_canonicalRows
    {m d : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (ix : Fin m ≃ JetLeg × V)
    (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d) (K : ℕ → Raw) (r k : ℕ) :
    let C₀ : Matrix (Fin m) (Fin m) ℂ := fun i j =>
      g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
    let v := emit ∘ vacuumPlanarSpatial_jetGenerator ix
    let P := PowerSeries.mk (fun j => vacuumPlanarSpatial_rawPolynomial V (2*cut) ix (K j))
    let F := PowerSeries.mk (fun n => PowerSeries.mk (fun j =>
      ((n.factorial : ℂ)⁻¹) • finiteVolumeShellMoment C₀ LinearMap.id emit (coeff j (P^n))))
    vacuumPlanarSpatial_positivePart d (coeff k (firstSourceOrdinaryLogCoefficient F (r+1))) =
      (((r+1).factorial : ℂ)⁻¹) •
        ∑ z ∈ Finset.univ.filter (fun z : Fin (r+1) → Fin (k+1) => ∑ i, (z i).val = k),
          ∑ i : VacuumPlanarSpatialBoundedColorIndex r cut,
            let a := vacuumPlanarSpatial_boundedColorDatum i
            (a.external.factorial : ℂ)⁻¹ •
              (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
                sourceRGRawColorContraction g (r+1) a
                  (fun j => vacuumPlanarSpatialRestrict V (fun _ => K (z j).val) [])
                  a.external α (Subtype.val ∘ x) •
                ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j))) := by
  classical
  intro C₀ v P F
  rw [physicalT3_nativeUVPlanarPrimitiveLog_eq_assignedCumulants C₀ emit P (r+1) k,
    map_smul, map_sum]
  simp only [P, coeff_mk]
  exact congrArg (fun Z : Algebra d => (((r+1).factorial : ℂ)⁻¹) • Z)
    (Finset.sum_congr rfl fun z _ =>
      nativeUVPlanarPrimitive_cumulant_eq_canonical g V cut ix emit (fun j => K (z j).val))

end TiltedIsing.Impl.RG.Packet3
