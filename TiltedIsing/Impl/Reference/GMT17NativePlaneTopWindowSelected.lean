-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopShuffleSign
import TiltedIsing.Impl.RG.ReferenceUVGaussianProbeNaturality
import TiltedIsing.Impl.RG.FirstTreesCumulantChoices
import TiltedIsing.Impl.Grassmann.Berezin
import Mathlib.Tactic

/-! # A selected plane coefficient on arbitrary lifted charged labels -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG

private theorem duplicateMajorana_map_single {p q : ℕ} (u : Fin p → Fin q) (i : Fin p) :
    firstStepGaussianLinearGeneratorMap (fun j => Pi.single (u j) 1)
      (fun j => Pi.single (u j) 1) (duplicateMajorana p (Pi.single i 1)) =
    duplicateMajorana q (Pi.single (u i) 1) := by
  classical
  simp only [duplicateMajorana_single, map_add, firstStepGaussianLinearGeneratorMap_black,
    firstStepGaussianLinearGeneratorMap_white, Pi.single_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, one_smul]

/-- A fixed output selection can be read on any charged label space
carrying the physical fast legs. Its ordered coordinate is the signed
connected Pfaffian times the determinant of the retained evaluations. -/
theorem planeSelectedChargedTopCoefficient_eq {s m q : ℕ}
    (D : PlaneWickDatum (s + 1) m) (w : Fin (2 * (m + 1)) → Leg)
    (a : Fin q → Leg) (j : PlaneSlot D.degree → Fin q)
    (hj : ∀ b, a (j b) = planeDatumLeg D w b)
    (e : Fin (2 * (m + 1)) → GeneratorSpace (m + 1))
    (C : Leg → Leg → ℂ) (hC : ∀ a b, C a b = - C b a) :
    let V (b : PlaneSlot D.degree) : GeneratorSpace q × GeneratorSpace (m + 1) :=
      if h : b ∈ Set.range D.external then (0, e (Classical.choose h)) else
        (duplicateMajorana q (Pi.single (j b) 1), 0)
    topCoefficient (m + 1) (gaussianCovarianceJointCumulant
      (Matrix.of fun i k => C (a i) (a k) / 2) (fun i : Fin (s + 1) =>
        ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1)) (fun k => V ⟨i, k⟩))) =
      planeExternalSign D * planeConnectedPfaffian C D w * (Matrix.of e).det := by
  classical
  intro V
  let p := Fintype.card (PlaneSlot D.degree)
  let E : PlaneSlot D.degree ≃ Fin p := Fintype.equivFin _
  let u := j ∘ E.symm
  let B (i : Fin p) : Fin q → ℂ := Pi.single (u i) (1 : ℂ)
  let A : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i k => C (a i) (a k) / 2
  let F := firstStepGaussianLinearGeneratorMap B B
  let X (i : Fin (s + 1)) := ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1))
    (fun k => planeSelectionVector D E e ⟨i, k⟩)
  have hV (b : PlaneSlot D.degree) :
      (F.prodMap (LinearMap.id : GeneratorSpace (m + 1) →ₗ[ℂ] GeneratorSpace (m + 1)))
        (planeSelectionVector D E e b) = V b := by
    by_cases h : b ∈ Set.range D.external
    · simp only [planeSelectionVector, V, dite_eq_left h, LinearMap.prodMap_apply, map_zero, LinearMap.id_apply]
    · simp only [planeSelectionVector, V, dite_eq_right h, LinearMap.prodMap_apply, LinearMap.id_apply]
      rw [show F (duplicateMajorana p (Pi.single (E b) 1)) =
        duplicateMajorana q (Pi.single (u (E b)) 1) from duplicateMajorana_map_single u _]
      simp only [u, Function.comp_apply, E.symm_apply_apply]
  have hX (i : Fin (s + 1)) :
      ExteriorAlgebra.ιMulti ℂ (2 * (D.degree i + 1)) (fun k => V ⟨i,k⟩) =
      ExteriorAlgebra.map (F.prodMap (LinearMap.id : GeneratorSpace (m + 1) →ₗ[ℂ]
        GeneratorSpace (m + 1))) (X i) := by
    dsimp only [X]
    rw [ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    funext k
    exact (hV ⟨i,k⟩).symm
  have hA : (Matrix.of fun i k => ∑ l, ∑ t, B i l * A l t * B k t) =
      planeSelectionCovariance D w E C := by
    ext i k
    simp only [Matrix.of_apply, B, Pi.single_apply, ite_mul, zero_mul, one_mul, mul_ite, mul_zero,
      mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true, A, u, Function.comp_apply, hj,
      planeSelectionCovariance]
  simp_rw [hX]
  rw [referenceUV_covarianceCumulant_linear A B B X, hA,
    planeConnectedPfaffian_eq_signedSelectedCumulant D w E e C hC, map_smul, smul_eq_mul]
  have hword : exteriorWord (List.ofFn e) = ExteriorAlgebra.ιMulti ℂ (2 * (m + 1)) e := by
    rw [ExteriorAlgebra.ιMulti_apply, exteriorWord, List.map_ofFn]
    rfl
  rw [hword, topCoefficient_ιMulti]
  rfl

private def planeTopOccurrenceFamily {s N : ℕ} (degree : Fin s → ℕ)
    (E : PlaneSlot degree ≃ Fin N) : GaussianOccurrenceFamily (Fin s) N where
  words i := List.ofFn fun j => E ⟨i, j⟩
  owner x := (E.symm x).1
  support i a h := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    rw [E.symm_apply_apply]
  partition := by
    rw [Fin.sort_univ]
    have he : ((List.finRange s).map (fun i => List.ofFn fun j => E ⟨i, j⟩)).flatten =
        (planeSlots degree).map E := by
      simp only [planeSlots, List.flatMap, List.map_flatten, List.finRange,
        List.map_ofFn, Function.comp_def]
    rw [he]
    refine (List.perm_ext_iff_of_nodup ((planeSlots_nodup degree).map E.injective)
      (List.nodup_finRange N)).mpr ?_
    intro x
    obtain ⟨y, rfl⟩ := E.surjective x
    simp

private theorem planeTopOccurrenceFamily_insertion {s N : ℕ} {degree : Fin s → ℕ}
    (E : PlaneSlot degree ≃ Fin N) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (u : Fin N → M) (i : Fin s) :
    (planeTopOccurrenceFamily degree E).insertion u i =
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => u (E ⟨i, j⟩)) := by
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [GaussianOccurrenceFamily.insertion, planeTopOccurrenceFamily, List.map_ofFn,
    Function.comp_def]

/-- Expand all occurrence vectors independently in the actual charged
cumulant. This includes both the fast/slow choice and a finite Majorana
color choice, with no additional multiplicity. -/
theorem planeTopCumulant_sum_slotChoices {s q m : ℕ} (degree : Fin s → ℕ)
    {A : Type*} [Fintype A] (C : Matrix (Fin q) (Fin q) ℂ)
    (u : PlaneSlot degree → A → GeneratorSpace q × GeneratorSpace m) :
    gaussianCovarianceJointCumulant C (fun i : Fin s =>
      ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => ∑ c, u ⟨i,j⟩ c)) =
      ∑ f : PlaneSlot degree → A,
        gaussianCovarianceJointCumulant C (fun i : Fin s =>
          ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => u ⟨i,j⟩ (f ⟨i,j⟩))) := by
  classical
  let E := Fintype.equivFin (PlaneSlot degree)
  let M := firstTreeCumulantMultilinear (d := m) C (planeTopOccurrenceFamily degree E)
  have he (f : PlaneSlot degree → GeneratorSpace q × GeneratorSpace m) :
      M (f ∘ E.symm) = gaussianCovarianceJointCumulant C (fun i : Fin s =>
        ExteriorAlgebra.ιMulti ℂ (2 * (degree i + 1)) (fun j => f ⟨i,j⟩)) := by
    rw [show M (f ∘ E.symm) = gaussianCovarianceJointCumulant C
      ((planeTopOccurrenceFamily degree E).insertion (f ∘ E.symm)) from
        firstTreeCumulantMultilinear_apply C _ _]
    congr 1
    funext i
    rw [planeTopOccurrenceFamily_insertion]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [← he (fun b => ∑ c, u b c)]
  have hx : ((fun b => ∑ c, u b c) ∘ E.symm) = fun k => ∑ c, u (E.symm k) c := rfl
  rw [hx, M.map_sum]
  let e := E.arrowCongr (Equiv.refl A)
  refine Fintype.sum_equiv e.symm _ _ ?_
  intro f
  have hy : (fun k => u (E.symm k) (f k)) = (fun b => u b (e.symm f b)) ∘ E.symm := by
    funext k
    simp [e]
  rw [hy, he]

end TiltedIsing.Impl.Reference.GMT17Native
