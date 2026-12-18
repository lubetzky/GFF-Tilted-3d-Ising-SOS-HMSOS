-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowTupleMass
import TiltedIsing.Impl.RG.FirstTreesInputWindowRoot
import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import TiltedIsing.Impl.RG.ReferenceDensityScalarCumulantComparison
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import Mathlib.Tactic

/-! # The unnormalized planar finite-window partition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

/-- The original paired insertion in a finite site algebra. The
amplitudes use the black-first physical pair order. The reversed colour
in the Gaussian vectors agrees with the covariance convention of the
original bare cutoff rows. -/
@[expose] noncomputable def vacuumPlanarWindowInput {n : ℕ}
    (loc : HexVertex → Fin n) (amp : TorusFirstTreesPlanarInput → ℂ)
    (P : TorusFirstTreesPlanarInput) : Algebra n :=
  amp P • (((vacuumBarePlanarWords (fun _ : Fin 1 => P) 0).map fun x =>
    ExteriorAlgebra.ι ℂ (if x.2 then whiteVector (loc x) else blackVector (loc x))).prod)

private theorem vacuumPlanarWindowInput_eq_pairWord {n : ℕ}
    (loc : HexVertex → Fin n) (amp : TorusFirstTreesPlanarInput → ℂ)
    (P : TorusFirstTreesPlanarInput) :
    vacuumPlanarWindowInput loc amp P =
      amp P • ((P.edges.toList.flatMap (fun a => [a.1, a.2])).map (fun x =>
        ExteriorAlgebra.ι ℂ (if x.2 then whiteVector (loc x) else blackVector (loc x)))).prod :=
  rfl

private theorem vacuumPlanar_word_even {k : ℕ}
    (P : Fin k → TorusFirstTreesPlanarInput) (v : Fin k) : Even (vacuumBarePlanarWords P v).length := by
  have heven (l : List (HexVertex × HexVertex)) : (l.flatMap (fun e => [e.1,e.2])).length =
      l.length + l.length := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  exact ⟨_, heven (P v).edges.toList⟩

/-- At a finite collection of original planar endpoints, the logarithm
of the scalar moment series uses the signed scalar cumulants of these
same endpoints, divided by the connected factorial. -/
theorem vacuumPlanarWindow_logOrder_eq_cumulants
    {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (amp : TorusFirstTreesPlanarInput → ℂ) (A : Finset TorusFirstTreesPlanarInput) :
    let X := ∑ P ∈ A, vacuumPlanarWindowInput loc amp P
    let U (P : Fin k → A) := fun v => vacuumPlanarWindowInput loc amp (P v).val
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X) k =
      ∑ P : Fin k → A, (k.factorial : ℂ)⁻¹ *
        firstSourceCumulantMultilinear (gaussianCovarianceFunctional C) (U P) := by
  classical
  intro X U
  let J := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace 0))
  let E := externalCovarianceFunctional (d := 0) C
  let b : Algebra 0 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have ha (Y : Algebra 0) : b Y = (monomialBasis 0).coord ∅ Y := by
    exact (LinearMap.congr_fun (grassmannScalarPart_eq_augmentation 0) Y).symm
  have hEval (Y : Algebra n) : b (E (J Y)) = gaussianCovarianceFunctional C Y := by
    have h := externalCovarianceFunctional_separated C Y (1 : Algebra 0)
    simp only [map_one, mul_one] at h
    change E (J Y) = _ at h
    rw [h, map_smul, map_one, smul_eq_mul, mul_one]
  have hX : (∑ P : A, J (vacuumPlanarWindowInput loc amp P.val)) = J X := by
    rw [show X = _ from rfl, map_sum, ← Finset.attach_eq_univ]
    exact Finset.sum_attach A (fun P => J (vacuumPlanarWindowInput loc amp P))
  have heq :
      (firstSourceExternalMomentSeries E (J X)).map b.toRingHom =
        firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) X := by
    ext l
    simp only [PowerSeries.coeff_map, firstSourceExternalMomentSeries, PowerSeries.coeff_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, ← map_pow, hEval]
  rw [← heq, ← firstSourceOrdinaryLogCoefficient_map]
  have hcoeff := firstSourceGaussianTupleCumulant_log_coefficient (m := k)
    C (fun P : A => J (vacuumPlanarWindowInput loc amp P.val))
  rw [hX] at hcoeff
  rw [← hcoeff, map_sum]
  apply Finset.sum_congr rfl
  intro P _
  rw [map_smul, smul_eq_mul, ha]
  congr 1
  exact referenceDensityCumulant_coord_empty_eq_scalar C (U P)

/-- Reuse the original BBF contraction histories for the site-window
cumulant. Repeated lattice labels are allowed in the tuple. -/
theorem vacuumPlanarWindow_cumulant_eq_histories
    {n k : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (loc : HexVertex → Fin n)
    (amp : TorusFirstTreesPlanarInput → ℂ) (P : Fin (k+1) → TorusFirstTreesPlanarInput) :
    let word := vacuumBarePlanarWords P
    let label := firstTreeInputSlotLabel word
    let M := C.submatrix (loc ∘ label) (loc ∘ label)
    firstSourceCumulantMultilinear (gaussianCovarianceFunctional C)
        (fun v => vacuumPlanarWindowInput loc amp (P v)) =
      (∏ v, amp (P v)) * ∑' h : VacuumBarePlanarHistory P,
        torusFirstStepBBFCoordinateEntry M (firstTreeInputWordFamily word)
          (fun l => !(label l).2) id id (fun _ => 0) ∅ h := by
  classical
  intro word label M
  let J := ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace 0))
  let q := firstTreeInputWordFamily word
  let colour i := !(label i).2
  let vec := firstTreeOriginalFastVectors (d := 0) colour (loc ∘ label) (loc ∘ label)
  let v (x : HexVertex) : GeneratorSpace n × GeneratorSpace 0 :=
    (if x.2 then whiteVector (loc x) else blackVector (loc x), 0)
  have hv : vec = v ∘ label := by
    funext i
    unfold vec firstTreeOriginalFastVectors colour v
    cases h : (label i).2 <;> simp [Function.comp_def, h]
  have hvec (i : Fin (k+1)) :
      J (vacuumPlanarWindowInput loc amp (P i)) = amp (P i) • q.insertion vec i := by
    rw [vacuumPlanarWindowInput_eq_pairWord, map_smul, map_list_prod, List.map_map, hv,
      show q.insertion (v ∘ label) i = _ from firstTreeInputWordFamily_insertion word v i]
    apply congrArg (amp (P i) • ·)
    apply congrArg List.prod
    apply List.map_congr_left
    intro x _
    exact ExteriorAlgebra.map_apply_ι _ _
  rw [← referenceDensityCumulant_coord_empty_eq_scalar (d := 0) C
    (fun v => vacuumPlanarWindowInput loc amp (P v))]
  change (monomialBasis 0).coord ∅ (gaussianCovarianceJointCumulant C
    (fun i => J (vacuumPlanarWindowInput loc amp (P i)))) = _
  simp_rw [hvec]
  have h := torusFirstStep_cumulantCoordinate_eq_bbfSum C q colour (loc ∘ label) (loc ∘ label)
    (fun _ : Fin (Fintype.card (FirstTreeInputSlot word)) => (0 : GeneratorSpace 0))
    (∅ : Finset (Fin (2*0))) (fun i => amp (P i))
    (firstTreeInputWordFamily_even word (vacuumPlanar_word_even P))
  have hzero : (fun _ : Fin (Fintype.card (FirstTreeInputSlot word)) =>
      ((0, 0) : GeneratorSpace n × GeneratorSpace 0)) = 0 := rfl
  change (monomialBasis 0).coord ∅ (gaussianCovarianceJointCumulant C
      (fun i => amp (P i) • q.insertion (vec + (fun _ => (0, 0))) i)) = _ at h
  rw [hzero, add_zero] at h
  rw [h, torusFirstStep_bbfCoordinateSum_eq_tsum]
  rfl

end TiltedIsing.Impl.RG.Packet3

