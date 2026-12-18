-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MultiscaleRecursionTorus

import Mathlib.Tactic

/-!
# Finite-torus RG steps with prescribed bulk coefficients

The finite-volume convention is to insert the bulk running local
coefficients and bulk field normalizations in the torus integration
(Lemma 5.36 [`lem:finite-size-source-kernels`]). The local relevant and marginal monomials are the
quadratic constants, the quadratic first jets, and the local quartic
(§5.4.1 [`sec:infrared-scales`]). This file records the mass and quartic local polynomial,
the scalar normalization of the finite shell covariance, and the exact
one-shell localized GN identity. No finite-torus Taylor jet is extracted.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-! ## Prescribed histories and their finite local polynomial -/

/-- A prescribed reference history through finite torus scales. The
recursion for `z` and `Z` is the causal normalization convention of
§5.4.1 [`sec:infrared-scales`]. `fieldScale` is the scalar change of each Grassmann field
between consecutive normalized scales. -/
structure FiniteTorusPrescribedHistory where
  nu : ℕ → Fin 2 → ℂ
  z : ℕ → ℂ
  lambda : ℕ → ℂ
  Z : ℕ → ℂ
  fieldScale : ℕ → ℂ
  Z_zero : Z 0 = 1
  Z_ne_zero : ∀ j, Z j ≠ 0
  z_recursion : ∀ j, Z (j + 1) = Z j * (1 + z (j + 1))
  fieldScale_sq : ∀ j, fieldScale j ^ 2 * Z (j + 1) = Z j

/-- The finite torus local quadratic constant with the two Fermi labels,
written in the source black-white order (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def finiteTorusLocalQuadraticConstant
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ) (nu : Fin 2 → ℂ) : Algebra M.n :=
  ∑ x : (ℤ × ℤ) ⧸ Γ, ∑ ω : Fin 2,
    nu ω • (ExteriorAlgebra.ι ℂ (blackVector (M.index (x, ω))) *
      ExteriorAlgebra.ι ℂ (whiteVector (M.index (x, ω))))

/-- The prescribed quadratic constant is invariant under torus translation.
The site sum is reindexed by the translation permutation, exactly as for
the source quartic (§5.4.1 [`sec:infrared-scales`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteTorusLocalQuadraticConstant_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ) (nu : Fin 2 → ℂ)
    (a : (ℤ × ℤ) ⧸ Γ) :
    ExteriorAlgebra.map
      (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
      (finiteTorusLocalQuadraticConstant M nu) =
      finiteTorusLocalQuadraticConstant M nu := by
  simp only [finiteTorusLocalQuadraticConstant, map_sum, map_smul, map_mul,
    ExteriorAlgebra.map_apply_ι, gaussianGeneratorMap_black,
    gaussianGeneratorMap_white, ConcreteFiniteTorusReferenceModel.generatorTranslation]
  have hidx (x : (ℤ × ℤ) ⧸ Γ) (omega : Fin 2) :
      M.translateIndex a (M.index (x, omega)) = M.index (a + x, omega) := by
    simp [ConcreteFiniteTorusReferenceModel.translateIndex]
  simp_rw [hidx]
  exact Equiv.sum_comp (Equiv.addLeft a)
    (fun x => ∑ omega : Fin 2,
      nu omega • (ExteriorAlgebra.ι ℂ (blackVector (M.index (x, omega))) *
        ExteriorAlgebra.ι ℂ (whiteVector (M.index (x, omega)))))

/-- The prescribed local relevant and marginal polynomial at scale `j`.
The scalar linear quadratic jet is absorbed into the Gaussian normalization;
the remaining explicit local terms are the quadratic constant and quartic
value (§5.4.1 [`sec:infrared-scales`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def finiteTorusPrescribedLocalPart
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (H : FiniteTorusPrescribedHistory) (j : ℕ) : Algebra M.n :=
  finiteTorusLocalQuadraticConstant M (H.nu j) + H.lambda j • M.interaction

/-- The complete prescribed local polynomial is translation invariant on
the finite torus (§5.4.1 [`sec:infrared-scales`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteTorusPrescribedLocalPart_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (H : FiniteTorusPrescribedHistory) (j : ℕ)
    (a : (ℤ × ℤ) ⧸ Γ) :
    ExteriorAlgebra.map
      (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
      (finiteTorusPrescribedLocalPart M H j) =
      finiteTorusPrescribedLocalPart M H j := by
  simp only [finiteTorusPrescribedLocalPart, map_add, map_smul]
  rw [finiteTorusLocalQuadraticConstant_translate,
    M.interaction_translate]

/-- The shell covariance in the prescribed bulk field normalization
`Z_j` (§5.4.1 [`sec:infrared-scales`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def finiteTorusPrescribedNormalizedCovariance
    (H : FiniteTorusPrescribedHistory) (j : ℕ)
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => (H.Z j)⁻¹ * C i k

/-- Translation invariance of the actual finite Grassmann Gaussian
functional follows from translation invariance of its covariance matrix.
This is stated for any finite covariance, including the normalized shell
matrices used below. -/
theorem finiteTorus_gaussianCovarianceFunctional_translate
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (shift : Fin n → Fin n)
    (hC : ∀ i k, C (shift i) (shift k) = C i k)
    (F : Algebra n) :
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (gaussianGeneratorMap shift shift) F) =
      gaussianCovarianceFunctional C F := by
  have hmap :
      (gaussianCovarianceFunctional C).comp
          (ExteriorAlgebra.map (gaussianGeneratorMap shift shift)).toLinearMap =
        gaussianCovarianceFunctional C := by
    apply LinearMap.ext_on (gaussianColourWords_span n)
    rintro _ ⟨⟨r, s, b, w⟩, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      gaussianGeneratorMap_colourWord]
    by_cases hrs : r = s
    · subst s
      rw [gaussianCovarianceFunctional_colourWord,
        gaussianCovarianceFunctional_colourWord]
      have hmat :
          C.submatrix (shift ∘ b) (shift ∘ w) = C.submatrix b w := by
        ext i k
        exact hC (b i) (w k)
      rw [hmat]
    · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,
        gaussianCovarianceFunctional_unbalanced _ _ _ hrs]
  exact LinearMap.congr_fun hmap F

/-- A scalar field rescaling commutes with every colour-preserving field
relabeling, in particular with torus translations. -/
private theorem finiteTorus_scalarMap_commutes
    {n : ℕ} (rho : ℂ) (shift : Fin n → Fin n) :
    (gaussianGeneratorMap shift shift).comp
        (diracScalarGeneratorMap rho id id) =
      (diracScalarGeneratorMap rho id id).comp
        (gaussianGeneratorMap shift shift) := by
  have hid : gaussianGeneratorMap (id : Fin n → Fin n) id = LinearMap.id := by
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
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, diracScalarGeneratorMap,
    LinearMap.smul_apply, hid, LinearMap.id_apply]
  exact map_smul (gaussianGeneratorMap shift shift) rho x

/-- The induced exterior-algebra maps commute whenever their generator maps
commute. -/
private theorem finiteTorus_exteriorMaps_commute
    {n : ℕ} (f g : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    (hfg : f.comp g = g.comp f) (F : Algebra n) :
    ExteriorAlgebra.map f (ExteriorAlgebra.map g F) =
      ExteriorAlgebra.map g (ExteriorAlgebra.map f F) := by
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  rw [hfg]

/-- Recover the finite moment coefficients from a connected-action
coefficient sequence by the finite exponential (the ordered partition
formula for `exp`; Theorem 5.17 [`thm:conditional-renormalized-trees`]). For each perturbative
order this is a finite sum. -/
@[expose] noncomputable def finiteTorusMomentOfConnectedSeries
    {n : ℕ} (W : ℕ → Algebra n) (order : ℕ) : Algebra n :=
  ∑ r ∈ Finset.range (order + 1),
    (Nat.factorial r : ℂ)⁻¹ •
      ∑ f : Fin order → Fin r, if Function.Surjective f then
        (List.ofFn fun j : Fin r =>
          (Nat.factorial (Finset.univ.filter fun i => f i = j).card : ℂ) •
            W (Finset.univ.filter fun i => f i = j).card).prod
        else 0

/-- The finite exponential from connected coefficients preserves any
coefficientwise linear symmetry. -/
theorem finiteTorusMomentOfConnectedSeries_translate
    {n : ℕ} (W : ℕ → Algebra n) (shift : Fin n → Fin n)
    (hW : ∀ k, ExteriorAlgebra.map (gaussianGeneratorMap shift shift) (W k) = W k)
    (order : ℕ) :
    ExteriorAlgebra.map (gaussianGeneratorMap shift shift)
        (finiteTorusMomentOfConnectedSeries W order) =
      finiteTorusMomentOfConnectedSeries W order := by
  unfold finiteTorusMomentOfConnectedSeries
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r hr
  congr 1
  apply Finset.sum_congr rfl
  intro f hf
  split_ifs with hsurj
  · rw [map_list_prod]
    simp only [List.map_ofFn, Function.comp_def, map_smul, hW]
  · simp

/-- One exact finite-volume RG step on the connected-action coefficient
sequence. Exponentiate the incoming connected coefficients by the finite
ordered-partition formula, integrate the normalized shell covariance,
take the connected logarithm, subtract the prescribed local polynomial at
first perturbative order, and rescale each field (Theorem 5.17 [`thm:conditional-renormalized-trees`]; Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def finiteTorusPrescribedOneStep
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (H : FiniteTorusPrescribedHistory) (j : ℕ)
    (C : Matrix (Fin M.n) (Fin M.n) ℂ) (W : ℕ → Algebra M.n) :
    ℕ → Algebra M.n :=
  fun order =>
    ExteriorAlgebra.map (diracScalarGeneratorMap (H.fieldScale j) id id)
      (diracLogMomentCoefficient
        (fun k => diracGaussianIntegration
          (finiteTorusPrescribedNormalizedCovariance H j C)
          (finiteTorusMomentOfConnectedSeries W k)) order -
        (if order = 1 then finiteTorusPrescribedLocalPart M H j else 0))

/-- Iterate the exact finite-torus prescribed-history RG step over a finite
ordered list of shell covariances. The list is written in outer-to-inner
order, so its tail is integrated first, as in the source successive shell
recursion (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
@[expose] noncomputable def finiteTorusPrescribedRGIterate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (H : FiniteTorusPrescribedHistory) :
    List (ℕ × Matrix (Fin M.n) (Fin M.n) ℂ) →
      (ℕ → Algebra M.n) → ℕ → Algebra M.n
  | [], W => W
  | (j, C) :: scales, W =>
      finiteTorusPrescribedOneStep M H j C
        (finiteTorusPrescribedRGIterate M H scales W)

/-- The finite prescribed recursion exposes one localized scale exactly
as its tail iterate followed by one RG map. -/
theorem finiteTorusPrescribedRGIterate_cons
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (H : FiniteTorusPrescribedHistory)
    (j : ℕ) (C : Matrix (Fin M.n) (Fin M.n) ℂ)
    (scales : List (ℕ × Matrix (Fin M.n) (Fin M.n) ℂ))
    (W : ℕ → Algebra M.n) :
    finiteTorusPrescribedRGIterate M H ((j, C) :: scales) W =
      finiteTorusPrescribedOneStep M H j C
        (finiteTorusPrescribedRGIterate M H scales W) := rfl

/-- A normalized one-shell step preserves torus translation invariance of
every coefficient of the connected interaction, provided the shell
covariance is translation invariant. -/
theorem finiteTorusPrescribedOneStep_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (H : FiniteTorusPrescribedHistory) (j : ℕ)
    (C : Matrix (Fin M.n) (Fin M.n) ℂ) (W : ℕ → Algebra M.n)
    (a : (ℤ × ℤ) ⧸ Γ)
    (hC : ∀ i k, C (M.translateIndex a i) (M.translateIndex a k) = C i k)
    (hW : ∀ order, ExteriorAlgebra.map
      (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
      (W order) = W order) :
    ∀ order, ExteriorAlgebra.map
        (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
        (finiteTorusPrescribedOneStep M H j C W order) =
      finiteTorusPrescribedOneStep M H j C W order := by
  let shift := M.generatorTranslation a
  let T := gaussianGeneratorMap shift shift
  let Cnorm := finiteTorusPrescribedNormalizedCovariance H j C
  have hCnorm : ∀ i k, Cnorm (shift i) (shift k) = Cnorm i k := by
    intro i k
    change (H.Z j)⁻¹ * C (M.translateIndex a i) (M.translateIndex a k) =
      (H.Z j)⁻¹ * C i k
    rw [hC i k]
  have hfunctional (F : Algebra M.n) :
      gaussianCovarianceFunctional Cnorm (ExteriorAlgebra.map T F) =
        gaussianCovarianceFunctional Cnorm F :=
    finiteTorus_gaussianCovarianceFunctional_translate Cnorm shift hCnorm F
  have hscale :
      T.comp (diracScalarGeneratorMap (H.fieldScale j) id id) =
        (diracScalarGeneratorMap (H.fieldScale j) id id).comp T := by
    exact finiteTorus_scalarMap_commutes (H.fieldScale j) shift
  intro order
  unfold finiteTorusPrescribedOneStep
  let moment := fun k : ℕ =>
    diracGaussianIntegration Cnorm (finiteTorusMomentOfConnectedSeries W k)
  have hmoment (k : ℕ) : ExteriorAlgebra.map T (moment k) = moment k := by
    dsimp [moment]
    calc
      _ = diracGaussianIntegration Cnorm
          (ExteriorAlgebra.map T (finiteTorusMomentOfConnectedSeries W k)) :=
        (diracGaussianIntegration_commutes Cnorm T hfunctional _).symm
      _ = diracGaussianIntegration Cnorm
          (finiteTorusMomentOfConnectedSeries W k) := by
        rw [finiteTorusMomentOfConnectedSeries_translate W shift hW k]
  have hlog : ExteriorAlgebra.map T (diracLogMomentCoefficient moment order) =
      diracLogMomentCoefficient moment order := by
    have hmom' (k : ℕ) : ExteriorAlgebra.map T (moment k) =
        (1 : ℂ) ^ k • moment k := by simpa using hmoment k
    simpa using diracLogMomentCoefficient_symmetry moment T 1 hmom' order
  have hlogExplicit :
      ExteriorAlgebra.map T
          (diracLogMomentCoefficient
            (fun k => diracGaussianIntegration Cnorm
              (finiteTorusMomentOfConnectedSeries W k)) order) =
        diracLogMomentCoefficient
          (fun k => diracGaussianIntegration Cnorm
            (finiteTorusMomentOfConnectedSeries W k)) order := by
    simpa only [moment] using hlog
  have hlocal := finiteTorusPrescribedLocalPart_translate M H j a
  have hcomm (F : Algebra M.n) :
      ExteriorAlgebra.map T
          (ExteriorAlgebra.map (diracScalarGeneratorMap (H.fieldScale j) id id) F) =
        ExteriorAlgebra.map (diracScalarGeneratorMap (H.fieldScale j) id id)
          (ExteriorAlgebra.map T F) :=
    finiteTorus_exteriorMaps_commute T
      (diracScalarGeneratorMap (H.fieldScale j) id id) hscale F
  rw [hcomm]
  simp only [map_sub]
  rw [hlogExplicit]
  split_ifs with h
  · rw [hlocal]
  · simp [Cnorm]

/-- Translation invariance persists through the finite multiscale iterate
with prescribed histories and scalewise translation-invariant covariances. -/
theorem finiteTorusPrescribedRGIterate_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (H : FiniteTorusPrescribedHistory)
    (scales : List (ℕ × Matrix (Fin M.n) (Fin M.n) ℂ))
    (W : ℕ → Algebra M.n) (a : (ℤ × ℤ) ⧸ Γ)
    (hC : ∀ j C, (j, C) ∈ scales → ∀ i k,
      C (M.translateIndex a i) (M.translateIndex a k) = C i k)
    (hW : ∀ order, ExteriorAlgebra.map
      (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
      (W order) = W order) :
    ∀ order, ExteriorAlgebra.map
        (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
        (finiteTorusPrescribedRGIterate M H scales W order) =
      finiteTorusPrescribedRGIterate M H scales W order := by
  induction scales with
  | nil => exact hW
  | cons step tail ih =>
      obtain ⟨j, C⟩ := step
      intro order
      rw [finiteTorusPrescribedRGIterate_cons]
      apply finiteTorusPrescribedOneStep_translate M H j C
        (finiteTorusPrescribedRGIterate M H tail W) a (hC j C (by simp))
      intro k
      exact ih (fun j C hj => hC j C (by simp [hj])) k

/-! ## One-shell GN identity after prescribed subtraction -/

/-- The prescribed local subtraction and field rescaling applied to an
external coefficient of a one-shell connected kernel. The scalar
`fieldScale ^ card` is the action on the selected exterior monomial. -/
@[expose] noncomputable def finiteTorusPrescribedOneShellCoefficient
    {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]
    {m q d t : ℕ} (rho : ℂ) (counterterm : Algebra d)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (externalMonomial : Finset (Fin (2 * d))) : ℂ :=
  rho ^ externalMonomial.card *
    (finiteScaleConnectedExternalCoefficient C a b w e externalMonomial -
      (monomialBasis d).coord externalMonomial counterterm)

/-- The corresponding finite GN sum with the same prescribed local
subtraction and normalization at the root scale. -/
@[expose] noncomputable def finiteTorusPrescribedOneShellTreeSum
    {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]
    {m q d t : ℕ} (rho : ℂ) (counterterm : Algebra d)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (externalMonomial : Finset (Fin (2 * d))) : ℂ :=
  rho ^ externalMonomial.card *
    (finiteScaleGNTreeAmplitudeSum C a b w e externalMonomial -
      (monomialBasis d).coord externalMonomial counterterm)

/-- Integrating one finite shell and then applying the prescribed local
subtraction and field normalization is exactly the finite GN tree sum with
the same prescribed data. The unlocalized tree identity is the finite one-shell forest formula (Theorem 5.10 [`thm:truncated_expectation_bound`]; Theorem 5.17 [`thm:conditional-renormalized-trees`]); the finite
volume uses the bulk local coefficients (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteTorusPrescribedOneShellCoefficient_eq_treeSum
    {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V]
    {m q d t : ℕ} (rho : ℂ) (counterterm : Algebra d)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length)
    (externalMonomial : Finset (Fin (2 * d))) :
    finiteTorusPrescribedOneShellCoefficient rho counterterm C a b w e externalMonomial =
      finiteTorusPrescribedOneShellTreeSum rho counterterm C a b w e externalMonomial := by
  unfold finiteTorusPrescribedOneShellCoefficient finiteTorusPrescribedOneShellTreeSum
  rw [finiteScaleConnectedExternalCoefficient_eq_GNTreeSum
    C a b w e heven externalMonomial]

end TiltedIsing.Impl.RG
