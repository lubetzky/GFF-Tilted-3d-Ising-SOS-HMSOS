-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityCovarianceChange
import Mathlib.Tactic

/-! # The full shifted-quartic bulk coefficients

Each insertion below is the full
`Q(ψ+ξ)`, not a selected integrated/external occurrence monomial.
Vertex and flavor labels enumerate the actual generator carrier; external
coordinates are taken in its actual exterior monomial basis.
-/

public section
open Classical Filter
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The four full shifted generators in the source's prescribed order.
-/
@[expose] noncomputable def diracFullQuarticVectors {n : ℕ} (i j : Fin n) :
    Fin 4 → (GeneratorSpace n × GeneratorSpace n) :=
  ![(blackVector i, blackVector i), (whiteVector i, whiteVector i),
    (blackVector j, blackVector j), (whiteVector j, whiteVector j)]

theorem diracFullQuarticVectors_word {n : ℕ} (i j : Fin n) :
    ExteriorAlgebra.ιMulti ℂ 4 (diracFullQuarticVectors i j) =
      diracShiftedQuartic i j := by
  simp [diracFullQuarticVectors, ExteriorAlgebra.ιMulti_succ_apply,
    diracShiftedQuartic, diracShiftedBlack, diracShiftedWhite, mul_assoc]

private theorem black_supported {n : ℕ} (S : Set (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ExteriorAlgebra.ι ℂ (blackVector i) ∈
      Submodule.span ℂ (gaussianColourWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWordsOn S)
    ⟨1, 0, (fun _ => i), Fin.elim0, (fun _ => hi), (fun j => j.elim0), rfl⟩
  simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply, Function.comp_def] using h

private theorem white_supported {n : ℕ} (S : Set (Fin n)) (i : Fin n) (hi : i ∈ S) :
    ExteriorAlgebra.ι ℂ (whiteVector i) ∈
      Submodule.span ℂ (gaussianColourWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianColourWordsOn S)
    ⟨0, 1, Fin.elim0, (fun _ => i), (fun j => j.elim0), (fun _ => hi), rfl⟩
  simpa [gaussianColourWord, ExteriorAlgebra.ιMulti_succ_apply, Function.comp_def] using h

/-- The full shifted source vertex has its actual integrated support.
External fields do not require an integrated-support restriction.
-/
theorem diracFullQuartic_supported {V : Type*} {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (v : V) :
    ExteriorAlgebra.ιMulti ℂ 4
      (diracFullQuarticVectors (E (v, 0)) (E (v, 1))) ∈
      Submodule.span ℂ (gaussianExternalWordsOn {j | (E.symm j).1 = v}) := by
  apply gaussianExternalWordsOn_monomial
  intro j
  fin_cases j
  · exact black_supported _ _ (by simp)
  · exact white_supported _ _ (by simp)
  · exact black_supported _ _ (by simp)
  · exact white_supported _ _ (by simp)

/-- Actual connected full-quartic coefficient before the spatial sum.
It is a coordinate of the actual Berezin cumulant, with the Taylor
factor `1/|V|!` converting labeled vertices to the coupling coefficient.
-/
@[expose] noncomputable def diracFullQuarticCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (g : Fin 2 → ℤ × ℤ → ℂ)
    (S : Finset (Fin (2 * n))) (x : V → ℤ × ℤ) : ℂ :=
  (Nat.factorial (Fintype.card V) : ℂ)⁻¹ * (monomialBasis n).coord S
    (gaussianCovarianceJointCumulant
      (diracSlotCovariance (fun j => (E.symm j).1) (fun j => (E.symm j).2) g x)
      (fun v => diracShiftedQuartic (E (v, 0)) (E (v, 1))))

/-- Absolute summability for the full shifted vertex cumulant. In
particular no unbalanced integrated choices were discarded in its definition.
-/
theorem diracFullQuarticCoefficient_summable
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {n : ℕ}
    (root : V) (E : (V × Fin 2) ≃ Fin n)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hg : ∀ flavor, Summable (fun z => ‖g flavor z‖))
    (S : Finset (Fin (2 * n))) :
    Summable (fun x : DiracOccurrencePositions root =>
      ‖diracFullQuarticCoefficient E g S x.val‖) := by
  have h := diracSupportedCumulant_summable root
    (fun j => (E.symm j).1) (fun j => (E.symm j).2) g hg (fun _ => 4)
    (fun v => diracFullQuarticVectors (E (v, 0)) (E (v, 1)))
    (fun _ => ⟨2, rfl⟩) (diracFullQuartic_supported E) S
  simp_rw [diracFullQuarticVectors_word] at h
  exact (h.of_norm.mul_left (Nat.factorial (Fintype.card V) : ℂ)⁻¹).norm

/-- Spatial reflection changes the actual full covariance to its negative.
-/
theorem diracSlotCovariance_neg_positions {V : Type*} {n : ℕ}
    (owner : Fin n → V) (χ : Fin n → Fin 2)
    (g : Fin 2 → ℤ × ℤ → ℂ) (hodd : ∀ flavor z, g flavor (-z) = -g flavor z)
    (x : V → ℤ × ℤ) :
    diracSlotCovariance owner χ g (-x) = -diracSlotCovariance owner χ g x := by
  ext i j
  simp only [diracSlotCovariance, Pi.neg_apply, Matrix.neg_apply]
  split_ifs
  · rw [show -x (owner i) - -x (owner j) = -(x (owner i) - x (owner j)) by abel,
      hodd]
  · simp

private theorem gaussianGeneratorMap_id (n : ℕ) :
    gaussianGeneratorMap (id : Fin n → Fin n) id = LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  rw [gaussianGeneratorMap, Module.Basis.constr_basis]
  by_cases hi : i.val < n
  · simp only [hi, dite_true, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
    rfl
  · simp only [hi, dite_false, id_eq, LinearMap.id_apply, Pi.basisFun_apply]
    have he : (⟨n + (i.val - n), by omega⟩ : Fin (2 * n)) = i := by
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    simpa only [whiteVector, he]

/-- Each coordinate of the full shifted vertex cumulant has the required
external-field parity under spatial reflection. No pure-term restriction
or graph-count premise is needed.
-/
theorem diracFullQuarticCoefficient_reflection
    {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (E : (V × Fin 2) ≃ Fin n) (g : Fin 2 → ℤ × ℤ → ℂ)
    (hodd : ∀ flavor z, g flavor (-z) = -g flavor z)
    (m : ℕ) (S : Finset (Fin (2 * n))) (hS : S.card = 2 * m)
    (x : V → ℤ × ℤ) :
    diracFullQuarticCoefficient E g S (-x) =
      (-1 : ℂ) ^ m * diracFullQuarticCoefficient E g S x := by
  let C := diracSlotCovariance (fun j => (E.symm j).1) (fun j => (E.symm j).2) g x
  have hC : Complex.I ^ 2 • (-C) = C := by
    ext i j
    simp [Complex.I_sq]
  have h := gaussianCovarianceJointCumulant_scalar_change C (-C) Complex.I hC
    (fun v => diracShiftedQuartic (E (v, 0)) (E (v, 1)))
  simp_rw [diracShiftedQuartic_reflection] at h
  have hm : diracScalarGeneratorMap (n := n) Complex.I id id =
      Complex.I • LinearMap.id := by rw [diracScalarGeneratorMap, gaussianGeneratorMap_id]
  have hc := congrArg (fun F : Algebra n => (monomialBasis n).repr F S) h
  rw [hm, diracScalarMap_coordinate] at hc
  have hp : Complex.I ^ S.card = (-1 : ℂ) ^ m := by rw [hS, pow_mul, Complex.I_sq]
  rw [hp] at hc
  change (monomialBasis n).coord S (gaussianCovarianceJointCumulant (-C)
    (fun v => diracShiftedQuartic (E (v, 0)) (E (v, 1)))) =
    (-1 : ℂ) ^ m * (monomialBasis n).coord S (gaussianCovarianceJointCumulant C
    (fun v => diracShiftedQuartic (E (v, 0)) (E (v, 1)))) at hc
  unfold diracFullQuarticCoefficient
  rw [diracSlotCovariance_neg_positions _ _ _ hodd, hc]
  ring

end TiltedIsing.Impl.RG
