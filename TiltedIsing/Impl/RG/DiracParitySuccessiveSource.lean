-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParitySuccessiveMoments
import Mathlib.Tactic

/-! # Successive integrations of the source reference interaction

The initial interaction is the actual
local quartic sum. Later integrations act on the actual generating series;
they do not replace the generated interaction by a fresh bare quartic.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The source's bare quartic vertex, in the prescribed field order. -/
@[expose] noncomputable def diracBareQuartic {n : ℕ} (i j : Fin n) : Algebra n :=
  pair i i * pair j j

/-- The bare interaction without its formal scalar coupling. -/
@[expose] noncomputable def diracBareInteraction {Site : Type*} [Fintype Site] {n : ℕ}
    (E : (Site × Fin 2) ≃ Fin n) : Algebra n :=
  ∑ x, diracBareQuartic (E (x, 0)) (E (x, 1))

theorem diracBareQuartic_shift {n : ℕ} (i j : Fin n) :
    ExteriorAlgebra.map (diracFieldDiagonal n) (diracBareQuartic i j) =
      diracShiftedQuartic i j := by
  change ExteriorAlgebra.map _
    ((ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) *
      (ExteriorAlgebra.ι ℂ (blackVector j) * ExteriorAlgebra.ι ℂ (whiteVector j))) = _
  simp only [map_mul, ExteriorAlgebra.map_apply_ι, diracFieldDiagonal,
    LinearMap.prod_apply, LinearMap.id_apply]
  simp only [diracShiftedQuartic, diracShiftedBlack, diracShiftedWhite, mul_assoc]
  rfl

theorem diracBareInteraction_shift {Site : Type*} [Fintype Site] {n : ℕ}
    (E : (Site × Fin 2) ≃ Fin n) :
    ExteriorAlgebra.map (diracFieldDiagonal n) (diracBareInteraction E) =
      diracShiftedInteraction (fun x flavor => E (x, flavor)) := by
  simp only [diracBareInteraction, map_sum, diracBareQuartic_shift, diracShiftedInteraction]

/-- One actual step agrees with the Berezin logarithm. -/
theorem diracSuccessiveConnectedCoefficient_singleton {Site : Type*} [Fintype Site] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (E : (Site × Fin 2) ≃ Fin n) (order : ℕ) :
    diracSuccessiveConnectedCoefficient [C] (diracBareInteraction E) order =
      diracConnectedCoefficient C (diracShiftedInteraction (fun x flavor => E (x, flavor))) order := by
  have hm (k : ℕ) : diracSuccessiveMoment [C] (diracBareInteraction E) k =
      externalCovarianceFunctional C
        (diracShiftedInteraction (fun x flavor => E (x, flavor)) ^ k) := by
    simp only [diracSuccessiveMoment, diracGaussianIntegration,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_pow, diracBareInteraction_shift]
  simp only [diracSuccessiveConnectedCoefficient, diracLogMomentCoefficient,
    diracConnectedCoefficient, hm]

theorem diracBareQuartic_exchange {n : ℕ} (P : Fin n → Prop)
    (i j : Fin n) (hi : P i) (hj : ¬P j) :
    ExteriorAlgebra.map (diracSelectiveExchange P (fun _ => 1)) (diracBareQuartic i j) =
      -diracBareQuartic i j := by
  change ExteriorAlgebra.map _
    ((ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) *
      (ExteriorAlgebra.ι ℂ (blackVector j) * ExteriorAlgebra.ι ℂ (whiteVector j))) = _
  simp only [map_mul, ExteriorAlgebra.map_apply_ι, diracSelectiveExchange_black,
    diracSelectiveExchange_white, one_smul, hi, hj, ite_true, ite_false]
  rw [generator_anticommute n (whiteVector i) (blackVector i), neg_mul]
  rfl

theorem diracBareInteraction_exchange {Site : Type*} [Fintype Site] {n : ℕ}
    (E : (Site × Fin 2) ≃ Fin n) :
    ExteriorAlgebra.map (diracSelectiveExchange (fun i => (E.symm i).2 = 0) (fun _ => 1))
      (diracBareInteraction E) = (-1 : ℂ) • diracBareInteraction E := by
  simp only [diracBareInteraction, map_sum, neg_one_smul, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact diracBareQuartic_exchange _ _ _ (by simp) (by simp)

theorem diracBareQuartic_reflection {n : ℕ} (r : Fin n → Fin n) (i j : Fin n) :
    ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r) (diracBareQuartic i j) =
      diracBareQuartic (r i) (r j) := by
  change ExteriorAlgebra.map _
    ((ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) *
      (ExteriorAlgebra.ι ℂ (blackVector j) * ExteriorAlgebra.ι ℂ (whiteVector j))) = _
  simp only [map_mul, ExteriorAlgebra.map_apply_ι, diracScalarGeneratorMap,
    LinearMap.smul_apply, gaussianGeneratorMap_black, gaussianGeneratorMap_white,
    map_smul, smul_mul_smul_comm]
  have hc : Complex.I * Complex.I * (Complex.I * Complex.I) = 1 := by norm_num
  rw [hc, one_smul]
  rfl

theorem diracBareInteraction_reflection {Site : Type*} [Fintype Site] {n : ℕ}
    (E : (Site × Fin 2) ≃ Fin n) (reflect : Equiv.Perm Site) :
    ExteriorAlgebra.map
      (diracScalarGeneratorMap Complex.I (diracFiniteReferenceReflection E reflect)
        (diracFiniteReferenceReflection E reflect)) (diracBareInteraction E) =
          (1 : ℂ) • diracBareInteraction E := by
  simp only [one_smul, diracBareInteraction, map_sum, diracBareQuartic_reflection,
    diracFiniteReferenceReflection, E.symm_apply_apply]
  exact Equiv.sum_comp reflect (fun x => diracBareQuartic (E (x, 0)) (E (x, 1)))

/-- Source reflection symmetry and coupling oddness survive an arbitrary
finite list of actual integrations with the source covariances. -/
theorem diracReferenceSuccessive_symmetries
    {Site : Type*} [Fintype Site] {n : ℕ} (D : InfraredShellData)
    (Js : List (Fin 2 → Finset ℕ)) (position : Site → ℤ × ℤ) (E : (Site × Fin 2) ≃ Fin n)
    (reflect : Equiv.Perm Site) (hposition : ∀ x, position (reflect x) = -position x)
    (order : ℕ) :
    let Cs := Js.map (fun J => diracFiniteReferenceCovariance D J position E)
    let W := diracSuccessiveConnectedCoefficient Cs (diracBareInteraction E) order
    let r := diracFiniteReferenceReflection E reflect
    ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r) W = W ∧
    ExteriorAlgebra.map (diracSelectiveExchange (fun i => (E.symm i).2 = 0) (fun _ => 1)) W =
      (-1 : ℂ) ^ order • W ∧
    (Even order → diracLocalQuarticCoordinate (fun i => (E.symm i).2) W = 0) := by
  intro Cs W r
  have hR := diracSuccessiveConnectedCoefficient_symmetry Cs
    (diracScalarGeneratorMap Complex.I r r) (fun C hC F => by
      obtain ⟨J, _, rfl⟩ := List.mem_map.mp hC
      exact (diracReferenceFinite_reflection D J position E reflect hposition).1 F)
    (diracBareInteraction E) 1 (diracBareInteraction_reflection E reflect) order
  have hT := diracSuccessiveConnectedCoefficient_symmetry Cs
    (diracSelectiveExchange (fun i => (E.symm i).2 = 0) (fun _ => 1)) (fun C hC F => by
      obtain ⟨J, _, rfl⟩ := List.mem_map.mp hC
      exact diracFiniteReference_exchange D J position E F)
    (diracBareInteraction E) (-1) (diracBareInteraction_exchange E) order
  refine ⟨by simpa using hR, hT, ?_⟩
  intro heven
  have h := congrArg (diracLocalQuarticCoordinate (fun i => (E.symm i).2)) hT
  rw [diracLocalQuarticCoordinate_exchange, heven.neg_one_pow, one_smul] at h
  linear_combination -h / 2

end TiltedIsing.Impl.RG
