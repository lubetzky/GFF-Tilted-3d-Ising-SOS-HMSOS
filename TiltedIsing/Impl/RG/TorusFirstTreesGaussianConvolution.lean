-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepBerezinFubini
public import TiltedIsing.Impl.Dimers.PatternAlgebraCovariance
public import TiltedIsing.Impl.RG.FirstTreesLinearCovariance
import Mathlib.Tactic

/-! # Finite Gaussian convolution on split Grassmann generators

This module defines the normalized partial Gaussian expectation for an arbitrary (possibly
singular) fast covariance and a retained slow exterior algebra. The fast variables use the
black/white preserving split from `TorusFirstStepBerezinFubini`; every slow generator remains
in the output polynomial. This is the finite algebraic carrier needed for the all-mode torus
covariance `(1-χ)/μ` (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Dimers

/-- A colour-preserving linear change which sends each black and white field to an arbitrary
finite linear combination of fields. It is the algebra map for the substitution
`ψᵢ = ∑ⱼ Bᵢⱼ ψᶠⱼ` and `\bar ψᵢ = ∑ⱼ Wᵢⱼ \bar ψᶠⱼ`. -/
@[expose] noncomputable def firstStepGaussianLinearGeneratorMap {n m : ℕ}
    (B W : Fin n → Fin m → ℂ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ fun j =>
    if h : j.val < n then
      ∑ k, B ⟨j.val, h⟩ k • blackVector k
    else
      ∑ k, W ⟨j.val - n, by omega⟩ k • whiteVector k

@[simp] theorem firstStepGaussianLinearGeneratorMap_black {n m : ℕ}
    (B W : Fin n → Fin m → ℂ) (i : Fin n) :
    firstStepGaussianLinearGeneratorMap B W (blackVector i) =
      ∑ k, B i k • blackVector k := by
  have he : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [he, firstStepGaussianLinearGeneratorMap, Module.Basis.constr_basis]
  simp

@[simp] theorem firstStepGaussianLinearGeneratorMap_white {n m : ℕ}
    (B W : Fin n → Fin m → ℂ) (i : Fin n) :
    firstStepGaussianLinearGeneratorMap B W (whiteVector i) =
      ∑ k, W i k • whiteVector k := by
  have he : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]
    rfl
  rw [he, firstStepGaussianLinearGeneratorMap, Module.Basis.constr_basis]
  simp only [show ¬n + i.val < n by omega, dite_false, Nat.add_sub_cancel_left]

private theorem firstStepGaussianBlackWedge_expansion {r n m : ℕ}
    (B : Fin n → Fin m → ℂ) (u : Fin r → Fin n) :
    ExteriorAlgebra.ιMulti ℂ r (fun i => ∑ k, B (u i) k • blackVector k) =
      ∑ f : Fin r → Fin m, (∏ i, B (u i) (f i)) •
        ExteriorAlgebra.ιMulti ℂ r (blackVector ∘ f) := by
  change (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro f hf
  exact (ExteriorAlgebra.ιMulti ℂ r).toMultilinearMap.map_smul_univ _ _

private theorem firstStepGaussianWhiteWedge_expansion {s n m : ℕ}
    (W : Fin n → Fin m → ℂ) (v : Fin s → Fin n) :
    ExteriorAlgebra.ιMulti ℂ s (fun i => ∑ k, W (v i) k • whiteVector k) =
      ∑ g : Fin s → Fin m, (∏ i, W (v i) (g i)) •
        ExteriorAlgebra.ιMulti ℂ s (whiteVector ∘ g) := by
  change (ExteriorAlgebra.ιMulti ℂ s).toMultilinearMap _ = _
  rw [MultilinearMap.map_sum]
  apply Finset.sum_congr rfl
  intro g hg
  exact (ExteriorAlgebra.ιMulti ℂ s).toMultilinearMap.map_smul_univ _ _

/-- Applying a colour-linear field change to a black-white word expands independently over
its black and white occurrence labels. -/
theorem firstStepGaussianLinearGeneratorMap_colourWord {r s n m : ℕ}
    (B W : Fin n → Fin m → ℂ) (u : Fin r → Fin n) (v : Fin s → Fin n) :
    ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)
        (gaussianColourWord u v) =
      ∑ f : Fin r → Fin m, ∑ g : Fin s → Fin m,
        ((∏ i, B (u i) (f i)) * (∏ j, W (v j) (g j))) •
          gaussianColourWord f g := by
  simp only [gaussianColourWord, map_mul, ExteriorAlgebra.map_apply_ιMulti,
    Function.comp_def, firstStepGaussianLinearGeneratorMap_black,
    firstStepGaussianLinearGeneratorMap_white,
    firstStepGaussianBlackWedge_expansion,
    firstStepGaussianWhiteWedge_expansion]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul]
  have hsmul (c : ℂ) (F : (Fin r → Fin m) → Algebra m) :
      c • ∑ f, F f = ∑ f, c • F f := by
    classical
    simpa using (Finset.smul_sum (s := Finset.univ) (f := F))
  calc
    _ = ∑ g : Fin s → Fin m, ∑ f : Fin r → Fin m,
          (∏ j, W (v j) (g j)) •
            ((∏ i, B (u i) (f i)) • gaussianColourWord f g) := by
          apply Finset.sum_congr rfl
          intro g hg
          exact hsmul _ _
    _ = ∑ f : Fin r → Fin m, ∑ g : Fin s → Fin m,
          ((∏ i, B (u i) (f i)) * (∏ j, W (v j) (g j))) •
            gaussianColourWord f g := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro f hf
          apply Finset.sum_congr rfl
          intro g hg
          rw [smul_smul]
          congr 1
          ring

/-- Determinant expansion under independent black-row and white-column field combinations. -/
theorem firstStepGaussianLinearDeterminant_expansion {q m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin q → Fin m → ℂ) :
    (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b).det =
      ∑ f : Fin q → Fin m, ∑ g : Fin q → Fin m,
        (∏ i, B i (f i)) * (∏ j, W j (g j)) *
          (C.submatrix f g).det := by
  let C' : Matrix (Fin q) (Fin m) ℂ := Matrix.of fun i b =>
    ∑ a, B i a * C a b
  have hcol := firstTreeDeterminant_column_sums C' W
  have hrow (g : Fin q → Fin m) :
      (Matrix.of fun i j => C' i (g j)).det =
        ∑ f : Fin q → Fin m, (∏ i, B i (f i)) * (C.submatrix f g).det := by
    rw [← Matrix.det_transpose]
    have hmat : (Matrix.of fun i j => C' i (g j)).transpose =
        Matrix.of fun j i => ∑ a, B i a * C a (g j) := by
      ext j i
      simp [C', Matrix.transpose_apply, Matrix.of_apply]
    rw [hmat]
    have hcol' := firstTreeDeterminant_column_sums
      (Matrix.of fun j a => C a (g j)) B
    have hdet : (Matrix.of fun j i =>
        ∑ a, B i a * C a (g j)).det =
        ∑ f : Fin q → Fin m, (∏ i, B i (f i)) * (C.submatrix f g).det := by
      have htransdet (f : Fin q → Fin m) :
          (Matrix.of fun i j => C (f j) (g i)).det = (C.submatrix f g).det := by
        have hm : Matrix.of (fun i j => C (f j) (g i)) = (C.submatrix f g).transpose := by
          ext i j
          rfl
        rw [hm, Matrix.det_transpose]
      calc
        (Matrix.of fun j i => ∑ a, B i a * C a (g j)).det =
            ∑ f : Fin q → Fin m, (∏ i, B i (f i)) *
              (Matrix.of fun i j => C (f j) (g i)).det := by
                exact hcol'
        _ = _ := by
          apply Finset.sum_congr rfl
          intro f hf
          rw [htransdet f]
    exact hdet
  calc
    _ = ∑ g : Fin q → Fin m, (∏ j, W j (g j)) *
          (Matrix.of fun i j => C' i (g j)).det := by
        have hmat : (Matrix.of fun i j => ∑ a, ∑ b,
            B i a * C a b * W j b) =
            Matrix.of fun i j => ∑ b, W j b * C' i b := by
          ext i j
          simp only [Matrix.of_apply, C']
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b hb
          rw [← Finset.sum_mul]
          ring
        rw [hmat]
        exact hcol
    _ = ∑ f : Fin q → Fin m, ∑ g : Fin q → Fin m,
          (∏ i, B i (f i)) * (∏ j, W j (g j)) * (C.submatrix f g).det := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro f hf
        simp only [hrow]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g hg
        ring

/-- The doubled-kernel Gaussian functional transforms under arbitrary colour-linear field
changes by the corresponding two-sided covariance pullback. This works for singular covariance
matrices because the functional uses the nonsingular doubled kernel. -/
theorem firstStepGaussianLinearFunctional_naturality {n m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ) :
    (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W)).toLinearMap =
    gaussianCovarianceFunctional (Matrix.of fun i j =>
      ∑ a, ∑ b, B i a * C a b * W j b) := by
  apply LinearMap.ext_on (gaussianColourWords_span n)
  rintro _ ⟨⟨r, s, u, v⟩, rfl⟩
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    firstStepGaussianLinearGeneratorMap_colourWord]
  by_cases hrs : r = s
  · subst s
    simp only [map_sum, map_smul]
    simp_rw [gaussianCovarianceFunctional_colourWord]
    let B' : Fin r → Fin m → ℂ := fun i a => B (u i) a
    let W' : Fin r → Fin m → ℂ := fun j b => W (v j) b
    have hdet := firstStepGaussianLinearDeterminant_expansion C B' W'
    have hdet' :
        (Matrix.of fun i j => ∑ a, ∑ b, B (u i) a * C a b * W (v j) b).det =
          ∑ f : Fin r → Fin m, ∑ g : Fin r → Fin m,
            (∏ i, B (u i) (f i)) * (∏ j, W (v j) (g j)) *
              (C.submatrix f g).det := by
      simpa [B', W'] using hdet
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      ∑ a, ∑ b, B i a * C a b * W j b
    have hdetpull : (M.submatrix u v).det =
        ∑ f : Fin r → Fin m, ∑ g : Fin r → Fin m,
          (∏ i, B (u i) (f i)) * (∏ j, W (v j) (g j)) *
            (C.submatrix f g).det := by
      change (Matrix.of fun i j => ∑ a, ∑ b,
        B (u i) a * C a b * W (v j) b).det = _
      exact hdet'
    rw [hdetpull]
    rw [Finset.mul_sum]
    simp only [smul_eq_mul]
    apply Finset.sum_congr rfl
    intro f hf
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    ring
  · simp [gaussianCovarianceFunctional_unbalanced, hrs]

private theorem firstStepWindowGaussianExpectation_one {m : ℕ}
    (G : Matrix (Fin m) (Fin m) ℂ) : windowGaussianExpectation G 1 = 1 := by
  unfold windowGaussianExpectation
  exact gaussianExpectation_one (windowGaussianKernel G)
    (windowGaussianKernel_det_ne_zero G)

/-- Fast generator coordinates present in a joint monomial. -/
@[expose] noncomputable def firstStepGaussianFastCoordinates
    (m k : ℕ) (s : Finset (Fin (2 * (m + k)))) : Finset (Fin (2 * m)) :=
  Finset.univ.filter fun i => firstStepFastGeneratorEmbedding m k i ∈ s

/-- Slow generator coordinates present in a joint monomial. -/
@[expose] noncomputable def firstStepGaussianSlowCoordinates
    (m k : ℕ) (s : Finset (Fin (2 * (m + k)))) : Finset (Fin (2 * k)) :=
  Finset.univ.filter fun i => firstStepSlowGeneratorEmbedding m k i ∈ s

/-- The sign for regrouping a black-then-white monomial as fast black/white followed by slow
black/white. Only fast white generators cross slow black generators. -/
@[expose] noncomputable def firstStepGaussianReorderingSign
    (m k : ℕ) (s : Finset (Fin (2 * (m + k)))) : ℂ :=
  (-1 : ℂ) ^
    ((firstStepGaussianFastCoordinates m k s |>.filter fun i => m ≤ i.val).card *
      (firstStepGaussianSlowCoordinates m k s |>.filter fun i => i.val < k).card)

/-- The fast-only monomial in the doubled exterior algebra used to realize an arbitrary
covariance by the normalized Berezin expectation. -/
@[expose] noncomputable def firstStepGaussianFastMonomial
    {m k : ℕ} (s : Finset (Fin (2 * (m + k)))) :
    Algebra (m + m) :=
  monomialBasis (m + m)
    ((firstStepGaussianFastCoordinates m k s).map
      (firstStepFastGeneratorEmbedding m m))

/-- A normalized partial Gaussian expectation with arbitrary covariance `G`. It contracts the
fast coordinates using `windowGaussianExpectation G` and preserves the selected slow monomial.
No inverse or determinant of `G` is needed. -/
@[expose] noncomputable def firstStepGaussianConvolutionPartial
    (m k : ℕ) (G : Matrix (Fin m) (Fin m) ℂ) :
    Algebra (m + k) →ₗ[ℂ] Algebra k :=
  (monomialBasis (m + k)).constr ℂ fun s =>
    (firstStepGaussianReorderingSign m k s *
      windowGaussianExpectation G (firstStepGaussianFastMonomial (m := m) (k := k) s)) •
      monomialBasis k (firstStepGaussianSlowCoordinates m k s)

/-- On a joint ordered basis monomial the convolution is the actual fast Gaussian expectation
times the retained slow monomial, with the exterior reordering sign. -/
theorem firstStepGaussianConvolutionPartial_basis
    {m k : ℕ} (G : Matrix (Fin m) (Fin m) ℂ)
    (s : Finset (Fin (2 * (m + k)))) :
    firstStepGaussianConvolutionPartial m k G (monomialBasis (m + k) s) =
      (firstStepGaussianReorderingSign m k s *
        windowGaussianExpectation G
          (firstStepGaussianFastMonomial (m := m) (k := k) s)) •
        monomialBasis k (firstStepGaussianSlowCoordinates m k s) := by
  simp [firstStepGaussianConvolutionPartial]

/-- The partial Gaussian expectation is normalized on the unit. This remains true for every
fast covariance, including singular and zero matrices. -/
theorem firstStepGaussianConvolutionPartial_one
    {m k : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) :
    firstStepGaussianConvolutionPartial m k G 1 = 1 := by
  rw [← monomialBasis_empty (m + k)]
  rw [firstStepGaussianConvolutionPartial_basis]
  simp [firstStepGaussianReorderingSign, firstStepGaussianFastMonomial,
    firstStepGaussianFastCoordinates, firstStepGaussianSlowCoordinates,
    firstStepWindowGaussianExpectation_one, monomialBasis_empty]

/-! ## Finite partial Gaussian convolution

Lean statement, verbatim:

```lean
theorem firstStepGaussianConvolutionPartial
    (m k : ℕ) (G : Matrix (Fin m) (Fin m) ℂ) :
    Algebra (m + k) →ₗ[ℂ] Algebra k
```

- Fast covariance: `G` is arbitrary, so the definition is valid at every degenerate cutoff and
  at zero quadratic symbols.
- Joint insertion: the domain is the full exterior algebra on `m` fast pairs and `k` retained
  slow pairs; mixed monomials are handled by the basis theorem.
- Slow variables: the output is the retained `Algebra k`, with no Berezin integration over it.
- Normalization: `firstStepGaussianConvolutionPartial_one` states that the fast expectation of
  the unit is one for every `G`.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`]; the black-white pair order is fixed.
-/

end TiltedIsing.Impl.RG

end
