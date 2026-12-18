-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
public import TiltedIsing.Impl.RG.TorusFirstTreesLocalGauge
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates
import Mathlib.Tactic

/-! # Exact diagonal transport of a connected torus coefficient -/

public section
open Classical
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Fast diagonal gauge in the white-row and black-column convention. -/
@[expose] noncomputable def torusFirstTreesFastDiagonalGauge {n : ℕ}
    (b w : Fin n → ℂ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  firstStepGaussianLinearGeneratorMap
    (fun i j => if j = i then b i else 0) (fun i j => if j = i then w i else 0)

@[simp] theorem torusFirstTrees_fastDiagonalGauge_black {n : ℕ}
    (b w : Fin n → ℂ) (i : Fin n) :
    torusFirstTreesFastDiagonalGauge b w (blackVector i) = b i • blackVector i := by
  simp [torusFirstTreesFastDiagonalGauge, ite_smul]

@[simp] theorem torusFirstTrees_fastDiagonalGauge_white {n : ℕ}
    (b w : Fin n → ℂ) (i : Fin n) :
    torusFirstTreesFastDiagonalGauge b w (whiteVector i) = w i • whiteVector i := by
  simp [torusFirstTreesFastDiagonalGauge, ite_smul]

/-- Diagonal gauge factors on integrated fields become row and column
factors of the actual covariance in every connected coefficient. -/
theorem torusFirstTrees_fastDiagonalGauge_cumulant {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (b w : Fin n → ℂ) (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun v => ExteriorAlgebra.map ((torusFirstTreesFastDiagonalGauge b w).prodMap LinearMap.id) (X v)) =
      gaussianCovarianceJointCumulant (Matrix.of fun i j => b i * C i j * w j) X := by
  unfold torusFirstTreesFastDiagonalGauge
  rw [torusFirstStep_fastColourCumulant_naturality]
  congr 1
  apply Matrix.ext
  intro i j
  change (∑ a : Fin n, ∑ z : Fin n,
    (if a = i then b i else 0) * C a z * (if z = j then w j else 0)) =
      b i * C i j * w j
  rw [Finset.sum_eq_single i]
  · simp only [ite_true, mul_ite, mul_zero, Fintype.sum_ite_eq']
  · intro a _ ha
    simp [ha]
  · simp

/-- After exact matching of the complete vertex words, a diagonal local
gauge leaves only the product of its factors on the original output
generators. It never changes the coefficient through a normalization
by a Gaussian determinant (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_gaugeCumulant_coordinate {n d : ℕ} {V : Type*}
    [Fintype V] [LinearOrder V] (C : Matrix (Fin n) (Fin n) ℂ)
    (b w : Fin n → ℂ) (a : Fin (2*d) → ℂ)
    (X Y : V → GaussianExternalAlgebra n d)
    (h : ∀ v, ExteriorAlgebra.map ((torusFirstTreesFastDiagonalGauge b w).prodMap LinearMap.id) (X v) =
      ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap
        (gaussianDiagonalScale a)) (Y v)) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (Matrix.of fun i j => b i * C i j * w j) X) =
      (∏ j ∈ U, a j) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C Y) := by
  rw [← torusFirstTrees_fastDiagonalGauge_cumulant C b w X]
  simp_rw [h]
  rw [torusFirstStep_fastCumulant_naturality_of_external, initialEndpoint_diagonal_coordinate]

private theorem mappedPairedWordList {n d : ℕ} {E : Type*}
    (L M : GeneratorSpace n × GeneratorSpace d →ₗ[ℂ] GeneratorSpace n × GeneratorSpace d)
    (b w B W : E → GeneratorSpace n × GeneratorSpace d) (s t k k' : E → ℂ)
    (es : List E)
    (hb : ∀ e ∈ es, L (b e) = s e • M (B e))
    (hw : ∀ e ∈ es, L (w e) = t e • M (W e))
    (hk : ∀ e ∈ es, k e * (s e * t e) = k' e) :
    ExteriorAlgebra.map L
      ((es.map fun e => k e • (ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e))).prod) =
    ExteriorAlgebra.map M
      ((es.map fun e => k' e • (ExteriorAlgebra.ι ℂ (B e) * ExteriorAlgebra.ι ℂ (W e))).prod) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    rw [ih (fun j hj => hb j (List.mem_cons_of_mem _ hj))
      (fun j hj => hw j (List.mem_cons_of_mem _ hj))
      (fun j hj => hk j (List.mem_cons_of_mem _ hj))]
    congr 1
    simp only [map_smul, map_mul, ExteriorAlgebra.map_apply_ι, hb e List.mem_cons_self,
      hw e List.mem_cons_self, smul_mul_smul_comm, smul_smul, hk e List.mem_cons_self]

/-- At the level of complete original paired insertions, the local edge
phase cancels the product of its integrated endpoint gauges. The
remaining gauge acts only on the external polynomial. -/
theorem torusFirstTrees_localPairedCumulant_of_fieldGauges
    {n d : ℕ} {V E : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin n) (Fin n) ℂ)
    (gB gW : Fin n → ℂ) (outGauge : Fin (2*d) → ℂ)
    (edges : V → List E) (coef : V → ℂ)
    (b w B W : E → GeneratorSpace n × GeneratorSpace d)
    (s t k k' : E → ℂ) (U : Finset (Fin (2*d))) :
    let L := (torusFirstTreesFastDiagonalGauge gB gW).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let M := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prodMap (gaussianDiagonalScale outGauge)
    (∀ v e, e ∈ edges v → L (b e) = s e • M (B e)) →
    (∀ v e, e ∈ edges v → L (w e) = t e • M (W e)) →
    (∀ v e, e ∈ edges v → k e * (s e * t e) = k' e) →
    let X v : GaussianExternalAlgebra n d := coef v • ((edges v).map fun e =>
      k e • (ExteriorAlgebra.ι ℂ (b e) * ExteriorAlgebra.ι ℂ (w e))).prod
    let Y v : GaussianExternalAlgebra n d := coef v • ((edges v).map fun e =>
      k' e • (ExteriorAlgebra.ι ℂ (B e) * ExteriorAlgebra.ι ℂ (W e))).prod
    (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (Matrix.of fun i j => gB i * C i j * gW j) X) =
      (∏ j ∈ U, outGauge j) * (monomialBasis d).coord U (gaussianCovarianceJointCumulant C Y) := by
  intro L M hb hw hk X Y
  apply torusFirstTrees_gaugeCumulant_coordinate C gB gW outGauge X Y _ U
  intro v
  change ExteriorAlgebra.map L (X v) = ExteriorAlgebra.map M (Y v)
  dsimp only [X, Y]
  simp only [map_smul]
  rw [mappedPairedWordList L M b w B W s t k k' (edges v) (hb v) (hw v) (hk v)]

end TiltedIsing.Impl.RG
