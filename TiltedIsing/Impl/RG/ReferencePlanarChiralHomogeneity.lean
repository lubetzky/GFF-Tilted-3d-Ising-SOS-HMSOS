-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBandHomogeneity
import Mathlib.Tactic

/-! # Row-dependent homogeneity of the selected Gaussian density -/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

private theorem rowScale_physical {k t d : ℕ} (c : Fin k → ℂ)
    (e : Fin t → GeneratorSpace d) (j : Fin (k + k + t)) :
    ((firstStepGaussianLinearGeneratorMap (fun i a => if i = a then c i else 0)
        (fun i b => if i = b then (1 : ℂ) else 0)).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d))
      (gaussianPhysicalSourceVectors id id e j) =
      (Fin.append (Fin.append c (fun _ : Fin k => (1 : ℂ))) (fun _ : Fin t => (1 : ℂ)) j) •
        gaussianPhysicalSourceVectors id id e j := by
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) j₁
    · simp [gaussianPhysicalSourceVectors, Fin.append_left]
    · simp only [gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right, one_smul]
      simp
  · simp [gaussianPhysicalSourceVectors, Fin.append_right]

private theorem insertion_scale {V : Type*} [Fintype V] [LinearOrder V] {N : ℕ}
    (occ : GaussianOccurrenceFamily V N) {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a : Fin N → ℂ) (w : Fin N → M) (i : V) :
    occ.insertion (fun j => a j • w j) i = ((occ.words i).map a).prod • occ.insertion w i := by
  rw [occ.insertion_eq, occ.insertion_eq]
  have h : (fun j => a j • w j) ∘ (occ.words i).get =
      fun p => a ((occ.words i).get p) • w ((occ.words i).get p) := rfl
  rw [h, AlternatingMap.map_smul_univ]
  congr 1
  exact Fin.prod_univ_fun_getElem (occ.words i) a

private theorem insertion_rowProduct {V : Type*} [Fintype V] [LinearOrder V] {k t : ℕ}
    (occ : GaussianOccurrenceFamily V (k + k + t)) (c : Fin k → ℂ) :
    ∏ i, ((occ.words i).map (Fin.append (Fin.append c (fun _ : Fin k => (1 : ℂ))) (fun _ : Fin t => (1 : ℂ)))).prod =
      ∏ i, c i := by
  set a : Fin (k + k + t) → ℂ := Fin.append (Fin.append c (fun _ : Fin k => (1 : ℂ))) (fun _ : Fin t => (1 : ℂ))
  have h₁ : ∏ i, ((occ.words i).map a).prod =
      (((Finset.univ.sort (· ≤ ·)).map occ.words).flatten.map a).prod := by
    have hp := (Finset.sort_perm_toList (Finset.univ : Finset V) (fun a b : V => a ≤ b)).map
      (fun i => ((occ.words i).map a).prod)
    rw [List.map_flatten, List.prod_flatten, List.map_map, List.map_map,
      ← Finset.prod_map_toList, ← hp.prod_eq]
    rfl
  rw [h₁, (occ.partition.map a).prod_eq, ← Fin.prod_univ_def, Fin.prod_univ_add,
    Fin.prod_univ_add]
  have heq : ∀ i : Fin k, i.addNat k = Fin.natAdd k i := fun i => Fin.ext (by simp [Nat.add_comm])
  have hw : ∀ i : Fin k, Fin.append c (fun _ : Fin k => (1 : ℂ)) (i.addNat k) = 1 := by
    intro i
    rw [heq i, Fin.append_right]
  simp only [a, Fin.append_left, Fin.append_right, hw, Finset.prod_const_one, mul_one]

/-- Scaling each black covariance row scales the selected cumulant by the
product of the row factors, independently of the retained external probes. -/
theorem referencePlanar_gaussianCumulant_rowScale {V : Type*} [Fintype V] [LinearOrder V]
    {k t d : ℕ} (occ : GaussianOccurrenceFamily V (k + k + t)) (e : Fin t → GeneratorSpace d)
    (C : Matrix (Fin k) (Fin k) ℂ) (c : Fin k → ℂ) :
    gaussianCovarianceJointCumulant (Matrix.of fun i j => c i * C i j)
        (occ.insertion (gaussianPhysicalSourceVectors id id e)) =
      (∏ i, c i) • gaussianCovarianceJointCumulant C
        (occ.insertion (gaussianPhysicalSourceVectors id id e)) := by
  let B : Fin k → Fin k → ℂ := fun i a => if i = a then c i else 0
  let W : Fin k → Fin k → ℂ := fun i b => if i = b then (1 : ℂ) else 0
  let a : Fin (k + k + t) → ℂ := Fin.append (Fin.append c (fun _ : Fin k => (1 : ℂ))) (fun _ : Fin t => (1 : ℂ))
  let X := occ.insertion (gaussianPhysicalSourceVectors id id e)
  have hm : (Matrix.of fun i j => ∑ p, ∑ q, B i p * C p q * W j q) =
      Matrix.of (fun i j => c i * C i j) := by
    ext i j
    simp [B, W]
  have hlin := referenceUV_covarianceCumulant_linear C B W X
  rw [hm] at hlin
  rw [← hlin]
  have hX : (fun i => ExteriorAlgebra.map ((firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) (X i)) =
      fun i => ((occ.words i).map a).prod • X i := by
    funext i
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    have hv : ((firstStepGaussianLinearGeneratorMap B W).prodMap
        (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)) ∘
          gaussianPhysicalSourceVectors id id e =
        fun j => a j • gaussianPhysicalSourceVectors id id e j := by
      funext j
      exact rowScale_physical c e j
    rw [hv, insertion_scale]
  rw [hX]
  unfold gaussianCovarianceJointCumulant
  simp only [map_smul]
  rw [← gaussianJointCumulantVertexMultilinear_apply,
    ← gaussianJointCumulantVertexMultilinear_apply,
    MultilinearMap.map_smul_univ, insertion_rowProduct occ c]

/-- A chiral multiplier contributes one factor for each contracted black slot
of the selected density. -/
theorem ReferenceUVSelectedCoefficient.bandLogDensity_chiral_mul {X G I V : Type*}
    [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (a : ReferenceUVSelectedCoefficient X G I V) (K : Bool → ℝ × ℝ → ℂ)
    (c : Bool → ℂ) (x : X) :
    a.bandLogDensity (fun ω z => c ω * K ω z) x =
      (∏ i, c (a.blackChirality i)) * a.bandLogDensity K x := by
  unfold ReferenceUVSelectedCoefficient.bandLogDensity
  rw [referencePlanar_bandOccurrenceCovariance_chiral_mul]
  simp only [referenceUV_gaussianPartitionSeries_log_coeff]
  rw [referencePlanar_gaussianCumulant_rowScale, map_smul, smul_eq_mul]

/-- The chirality factors pass through the density measure and its output map,
including when the density is not integrable. -/
theorem ReferenceUVSelectedCoefficient.chiral_scaled_measure {X G I V Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Fintype V] [LinearOrder V]
    (a : ReferenceUVSelectedCoefficient X G I V) (μ : MeasureTheory.Measure X)
    (P : X → ℂ) (K : Bool → ℝ × ℝ → ℂ) (c : Bool → ℂ) (out : X → Y) :
    (μ.withDensityᵥ (fun x => P x * a.bandLogDensity (fun ω z => c ω * K ω z) x)).map out =
      (∏ i, c (a.blackChirality i)) •
        (μ.withDensityᵥ (fun x => P x * a.bandLogDensity K x)).map out := by
  have h : (fun x => P x * a.bandLogDensity (fun ω z => c ω * K ω z) x) =
      (∏ i, c (a.blackChirality i)) • (fun x => P x * a.bandLogDensity K x) := by
    funext x
    rw [a.bandLogDensity_chiral_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, MeasureTheory.withDensityᵥ_smul, MeasureTheory.VectorMeasure.map_smul]

end TiltedIsing.Impl.RG
