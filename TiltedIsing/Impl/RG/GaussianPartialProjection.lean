-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationCovarianceFunctional
public import TiltedIsing.Impl.RG.TruncatedExpectationColourSpan
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardNormalization
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalBlocks
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoupling
import Mathlib.Tactic

/-! # Projecting a Gaussian functional onto the generators that carry its covariance

Route X, obligation (O1c) of the partition half of (U). A Gaussian functional
whose covariance vanishes off a set of field labels only sees the generators with those labels:
`gaussianCovarianceFunctional C = gaussianCovarianceFunctional D ∘ map p` where `p` keeps the
generators in the support (relabelled by a partial map `f`) and kills the others. This is the
finite-dimensional statement behind the integral "over the remaining finite slow field space" in the proof of `lem:reference-density-gaussian`, so the infrared integration acts on a fixed algebra independent of the
ultraviolet cutoff.

Also: the covariance scaling of a `d`-pair element, `gCF (c • C) x = cᵈ gCF C x`, and the
external functional with no surviving probes.
-/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A Gaussian functional on a product of `d` field pairs scales like the `d`-th power of the
covariance; singular covariances are allowed. -/
theorem gaussianCovarianceFunctional_smul_of_mem_pairHomogeneous {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) {x : Algebra n} (hx : x ∈ pairHomogeneous n d) :
    gaussianCovarianceFunctional (c • C) x = c ^ d * gaussianCovarianceFunctional C x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, w, rfl⟩ := hx
    rw [gaussianCovarianceFunctional_pairWord, gaussianCovarianceFunctional_pairWord]
    rw [show (c • C).submatrix b w = c • C.submatrix b w by ext i j; simp, Matrix.det_smul,
      Fintype.card_fin]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul a x _ hx => rw [map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul]; ring

/-- In particular the sign of the covariance is invisible on an even number of pairs. -/
theorem gaussianCovarianceFunctional_neg_of_mem_pairHomogeneous {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) {x : Algebra n} (hx : x ∈ pairHomogeneous n (2 * d)) :
    gaussianCovarianceFunctional (-C) x = gaussianCovarianceFunctional C x := by
  rw [show -C = (-1 : ℂ) • C by simp, gaussianCovarianceFunctional_smul_of_mem_pairHomogeneous C _ hx,
    pow_mul]
  norm_num

/-- A colour-preserving map of generator spaces given by a PARTIAL relabelling: the
generators of colour `c` and label `i` go to those of label `f i` when `f i` is defined and
to zero otherwise. -/
@[expose] noncomputable def partialGeneratorMap {n m : ℕ} (f : Fin n → Option (Fin m)) :
    GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ (fun j =>
    if h : j.val < n then (f ⟨j.val, h⟩).elim 0 blackVector
    else (f ⟨j.val - n, by omega⟩).elim 0 whiteVector)

@[simp] theorem partialGeneratorMap_black {n m : ℕ} (f : Fin n → Option (Fin m)) (i : Fin n) :
    partialGeneratorMap f (blackVector i) = (f i).elim 0 blackVector := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [he, partialGeneratorMap, Module.Basis.constr_basis]
  simp only [Fin.val_castLE, Fin.is_lt, dite_true]

@[simp] theorem partialGeneratorMap_white {n m : ℕ} (f : Fin n → Option (Fin m)) (i : Fin n) :
    partialGeneratorMap f (whiteVector i) = (f i).elim 0 whiteVector := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]
    rfl
  have hi : ¬n + i.val < n := by omega
  rw [he, partialGeneratorMap, Module.Basis.constr_basis]
  simp only [hi, dite_false, Nat.add_sub_cancel_left]

/-- **Projection onto the support of the covariance.** If `C` vanishes on every row and
column whose label is not kept by `f`, and agrees with `D` on the kept labels, then the
Gaussian functional of `C` factors through the partial generator map. -/
theorem gaussianCovarianceFunctional_eq_comp_partialGeneratorMap {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (D : Matrix (Fin m) (Fin m) ℂ) (f : Fin n → Option (Fin m))
    (hD : ∀ i j a b, f i = some a → f j = some b → C i j = D a b)
    (hrow : ∀ i j, f i = none → C i j = 0) (hcol : ∀ i j, f j = none → C i j = 0) :
    gaussianCovarianceFunctional C =
      (gaussianCovarianceFunctional D).comp
        (ExteriorAlgebra.map (partialGeneratorMap f)).toLinearMap := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r, s, u, v⟩, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  have hmap : ExteriorAlgebra.map (partialGeneratorMap f) (gaussianColourWord u v) =
      ExteriorAlgebra.ιMulti ℂ r (fun a => (f (u a)).elim 0 blackVector) *
        ExteriorAlgebra.ιMulti ℂ s (fun a => (f (v a)).elim 0 whiteVector) := by
    simp only [gaussianColourWord, map_mul, ExteriorAlgebra.map_apply_ιMulti]
    congr 1 <;> congr 1 <;> funext a <;> simp
  rw [hmap]
  by_cases hu : ∃ a, f (u a) = none
  · obtain ⟨a, ha⟩ := hu
    have h0 : ExteriorAlgebra.ιMulti ℂ r (fun a => (f (u a)).elim 0 blackVector) = 0 :=
      (ExteriorAlgebra.ιMulti ℂ r).map_coord_zero a (by simp [ha])
    rw [h0, zero_mul, map_zero]
    by_cases hrs : r = s
    · subst hrs
      rw [gaussianCovarianceFunctional_colourWord,
        Matrix.det_eq_zero_of_row_eq_zero a (fun b => by simp [hrow _ _ ha]), mul_zero]
    · exact gaussianCovarianceFunctional_unbalanced _ _ _ hrs
  by_cases hv : ∃ a, f (v a) = none
  · obtain ⟨a, ha⟩ := hv
    have h0 : ExteriorAlgebra.ιMulti ℂ s (fun a => (f (v a)).elim 0 whiteVector) = 0 :=
      (ExteriorAlgebra.ιMulti ℂ s).map_coord_zero a (by simp [ha])
    rw [h0, mul_zero, map_zero]
    by_cases hrs : r = s
    · subst hrs
      rw [gaussianCovarianceFunctional_colourWord,
        Matrix.det_eq_zero_of_column_eq_zero a (fun b => by simp [hcol _ _ ha]), mul_zero]
    · exact gaussianCovarianceFunctional_unbalanced _ _ _ hrs
  simp only [not_exists] at hu hv
  have hu' : ∀ a, ∃ i, f (u a) = some i := fun a => Option.ne_none_iff_exists'.mp (hu a)
  have hv' : ∀ a, ∃ i, f (v a) = some i := fun a => Option.ne_none_iff_exists'.mp (hv a)
  choose u' hu' using hu'
  choose v' hv' using hv'
  have e1 : (fun a => (f (u a)).elim 0 blackVector) = blackVector ∘ u' := by
    funext a
    simp [hu' a]
  have e2 : (fun a => (f (v a)).elim 0 whiteVector) = whiteVector ∘ v' := by
    funext a
    simp [hv' a]
  rw [e1, e2]
  change _ = gaussianCovarianceFunctional D (gaussianColourWord u' v')
  by_cases hrs : r = s
  · subst hrs
    rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord]
    congr 2
    ext a b
    simp only [Matrix.submatrix_apply]
    exact hD _ _ _ _ (hu' a) (hv' b)
  · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,
      gaussianCovarianceFunctional_unbalanced _ _ _ hrs]

/-- An exterior-algebra map of generator spaces preserves even parity. -/
theorem grassmannEven_exteriorMap {n m : ℕ} (φ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    {x : Algebra n} (hx : GrassmannEven x) : GrassmannEven (ExteriorAlgebra.map φ x) := by
  rw [grassmannEven_iff_parityMap] at hx ⊢
  have h : (parityMap _).comp (ExteriorAlgebra.map φ) =
      (ExteriorAlgebra.map φ).comp (parityMap (GeneratorSpace n)) := by
    simp only [parityMap, ExteriorAlgebra.map_comp_map, LinearMap.neg_comp, LinearMap.comp_neg,
      LinearMap.id_comp, LinearMap.comp_id]
  have := congrArg (fun F => F x) h
  simp only [AlgHom.comp_apply] at this
  rw [this, hx]

/-- The restriction of an exterior-algebra map to the commutative even subalgebras. -/
@[expose] noncomputable def evenExteriorMap {n m : ℕ}
    (φ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) : Algebra.even n →ₐ[ℂ] Algebra.even m :=
  ((ExteriorAlgebra.map φ).comp (Algebra.even n).val).codRestrict (Algebra.even m)
    (fun x => grassmannEven_exteriorMap φ x.property)

@[simp] theorem evenExteriorMap_coe {n m : ℕ} (φ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (x : Algebra.even n) :
    ((evenExteriorMap φ x : Algebra.even m) : Algebra m) = ExteriorAlgebra.map φ (x : Algebra n) :=
  rfl

/-- With no surviving probes (`d = 0`) the external functional is the Gaussian functional times
the unit. -/
theorem externalCovarianceFunctional_substitution_zero {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (F : Algebra n) :
    externalCovarianceFunctional C
        (referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0) F) =
      gaussianCovarianceFunctional C F • (1 : Algebra 0) := by
  have h : referenceUV_externalSubstitution (0 : GeneratorSpace n →ₗ[ℂ] GeneratorSpace 0) F =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace 0)) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace 0)) 1 := by
    rw [map_one, mul_one, referenceUV_externalSubstitution, LinearMap.comp_zero, add_zero]
  rw [h, externalCovarianceFunctional_separated]

/-- The scalar `c • 1` of the probe-free algebra determines `c`. -/
theorem smul_one_algebraZero_injective {c c' : ℂ}
    (h : c • (1 : Algebra 0) = c' • (1 : Algebra 0)) : c = c' := by
  have := congrArg (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := GeneratorSpace 0)) h
  simpa [Algebra.smul_def] using this

end TiltedIsing.Impl.RG
