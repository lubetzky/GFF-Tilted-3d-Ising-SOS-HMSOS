-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MultiscaleRecursion
public import TiltedIsing.Impl.RG.InfraredTorusPeriodization

import Mathlib.Tactic

/-!
# Finite torus kernels of the reference recursion

The final infrared modes may be retained in a finite torus polynomial
integral (§5.4.1 [`sec:infrared-scales`]). The reference model integrates the adapted
linear shells against the local quartic interaction. This file gives that finite torus carrier using the actual
periodized adapted shell covariance. It proves translation invariance of
each finite connected polynomial, coefficientwise in the interaction
order; no bulk-limit assertion is made.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG
open Grassmann

/-- The actual untwisted torus image sum of one adapted linear shell. The
source stops the shell integration on a torus and retains remaining modes
in a finite polynomial (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def finiteTorusAdaptedShellCovariance
    (Γ : AddSubgroup (ℤ × ℤ))
    (D : AdaptedInfraredCutoffData) (j : ℕ) (flavor : Fin 2)
    (x : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  infraredTwistedPeriodization Γ (fun _ => 1)
    (adaptedLinearInfraredShellCovariance D j flavor) x

/-- Concrete finite torus reference data. The site carrier is the actual
finite-index quotient, the covariance is the periodization of the
manuscript's adapted linear shell, and the interaction is the actual local
quartic (§5.4.1 [`sec:infrared-scales`]). -/
structure ConcreteFiniteTorusReferenceModel
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] where
  n : ℕ
  index : (((ℤ × ℤ) ⧸ Γ) × Fin 2) ≃ Fin n
  cutoff : AdaptedInfraredCutoffData
  shellSelections : List (Fin 2 → Finset ℕ)

/-- Periodize and sum the selected adapted shell covariances at a relative
torus displacement (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def ConcreteFiniteTorusReferenceModel.siteCovariance
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (shells : Fin 2 → Finset ℕ) (flavor : Fin 2)
    (x : (ℤ × ℤ) ⧸ Γ) : ℂ :=
  ∑ j ∈ shells flavor,
    finiteTorusAdaptedShellCovariance Γ M.cutoff j flavor x

/-- The actual finite torus Gaussian covariance matrix. It is diagonal in
the two Fermi flavors and depends on sites only through their quotient
displacement (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] noncomputable def ConcreteFiniteTorusReferenceModel.covariance
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (shells : Fin 2 → Finset ℕ) : Matrix (Fin M.n) (Fin M.n) ℂ :=
  fun i j =>
    let xi := M.index.symm i
    let xj := M.index.symm j
    if xi.2 = xj.2 then M.siteCovariance shells xi.2 (xi.1 - xj.1) else 0

/-- The ordered list of actual torus shell covariance matrices. -/
@[expose] noncomputable def ConcreteFiniteTorusReferenceModel.covarianceSequence
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ) : List (Matrix (Fin M.n) (Fin M.n) ℂ) :=
  M.shellSelections.map M.covariance

/-- The actual local quartic interaction on the torus. -/
@[expose] noncomputable def ConcreteFiniteTorusReferenceModel.interaction
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ) : Algebra M.n :=
  diracBareInteraction M.index

/-- The actual order-`r` connected coefficient after the first `j` torus
shells have been integrated, before any convergence or cutoff-removal
limit. -/
@[expose] noncomputable def ConcreteFiniteTorusReferenceModel.connectedKernel
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ) (j order : ℕ) : Algebra M.n :=
  diracSuccessiveConnectedCoefficient (M.covarianceSequence.take j) M.interaction order

/-- One actual exterior-monomial coefficient of the finite torus connected
polynomial. -/
@[expose] noncomputable def ConcreteFiniteTorusReferenceModel.polynomialCoordinate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ) (j order : ℕ)
    (s : Finset (Fin (2 * M.n))) : ℂ :=
  (monomialBasis M.n).coord s (M.connectedKernel j order)

/-- The complete finite torus connected polynomial is exactly the sum of
its actual exterior-monomial coordinates. Together with
`connectedKernel_translate`, this gives the coefficientwise finite torus
identification (§5.4.1 [`sec:infrared-scales`]). -/
theorem ConcreteFiniteTorusReferenceModel.connectedKernel_eq_sum_polynomialCoordinates
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ) (j order : ℕ) :
    M.connectedKernel j order =
      ∑ s : Finset (Fin (2 * M.n)),
        M.polynomialCoordinate j order s • monomialBasis M.n s := by
  exact ((monomialBasis M.n).sum_repr (M.connectedKernel j order)).symm

/-- Translation of the finite torus site carrier. -/
@[expose] def ConcreteFiniteTorusReferenceModel.translateIndex
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (a : (ℤ × ℤ) ⧸ Γ) : Fin M.n ≃ Fin M.n :=
  M.index.symm.trans
    ((Equiv.prodCongr (Equiv.addLeft a) (Equiv.refl (Fin 2))).trans M.index)

/-- Decoding a translated field index adds the same torus displacement to
its site and keeps its flavor. -/
theorem ConcreteFiniteTorusReferenceModel.index_symm_translateIndex
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (a : (ℤ × ℤ) ⧸ Γ) (i : Fin M.n) :
    M.index.symm (M.translateIndex a i) =
      (a + (M.index.symm i).1, (M.index.symm i).2) := by
  simp only [ConcreteFiniteTorusReferenceModel.translateIndex,
    Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
  rfl

/-- Every actual torus covariance matrix is translation invariant in both
site indices (§5.4.1 [`sec:infrared-scales`]). -/
theorem ConcreteFiniteTorusReferenceModel.covariance_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (shells : Fin 2 → Finset ℕ) (a : (ℤ × ℤ) ⧸ Γ)
    (i j : Fin M.n) :
    M.covariance shells (M.translateIndex a i) (M.translateIndex a j) =
      M.covariance shells i j := by
  change
    (if (M.index.symm (M.translateIndex a i)).2 =
        (M.index.symm (M.translateIndex a j)).2 then
      M.siteCovariance shells (M.index.symm (M.translateIndex a i)).2
        ((M.index.symm (M.translateIndex a i)).1 -
          (M.index.symm (M.translateIndex a j)).1)
    else 0) =
    (if (M.index.symm i).2 = (M.index.symm j).2 then
      M.siteCovariance shells (M.index.symm i).2
        ((M.index.symm i).1 - (M.index.symm j).1)
    else 0)
  rw [M.index_symm_translateIndex, M.index_symm_translateIndex]
  by_cases h : (M.index.symm i).2 = (M.index.symm j).2
  · simp only [h, if_pos]
    have hdiff :
        (a + (M.index.symm i).1) - (a + (M.index.symm j).1) =
          (M.index.symm i).1 - (M.index.symm j).1 := by abel
    rw [hdiff]
  · simp [h]

/-- The induced finite permutation on the Grassmann generator indices. -/
@[expose] def ConcreteFiniteTorusReferenceModel.generatorTranslation
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (a : (ℤ × ℤ) ⧸ Γ) : Fin M.n → Fin M.n :=
  M.translateIndex a

/-- The actual covariance functional is invariant under torus translation.
The proof checks the coefficient-valued Gaussian integral on every ordered
black/white word (§5.4.1 [`sec:infrared-scales`]). -/
theorem ConcreteFiniteTorusReferenceModel.gaussianFunctional_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (shells : Fin 2 → Finset ℕ) (a : (ℤ × ℤ) ⧸ Γ)
    (F : Algebra M.n) :
    gaussianCovarianceFunctional (M.covariance shells)
      (ExteriorAlgebra.map
        (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a)) F) =
      gaussianCovarianceFunctional (M.covariance shells) F := by
  have hmap :
      (gaussianCovarianceFunctional (M.covariance shells)).comp
          (ExteriorAlgebra.map (gaussianGeneratorMap
            (M.generatorTranslation a) (M.generatorTranslation a))).toLinearMap =
        gaussianCovarianceFunctional (M.covariance shells) := by
    apply LinearMap.ext_on (gaussianColourWords_span M.n)
    rintro _ ⟨⟨r, s, b, w⟩, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      gaussianGeneratorMap_colourWord]
    by_cases hrs : r = s
    · subst s
      rw [gaussianCovarianceFunctional_colourWord,
        gaussianCovarianceFunctional_colourWord]
      have hmat :
          (M.covariance shells).submatrix
              (M.generatorTranslation a ∘ b) (M.generatorTranslation a ∘ w) =
            (M.covariance shells).submatrix b w := by
        ext i j
        exact M.covariance_translate shells a (b i) (w j)
      rw [hmat]
    · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,
        gaussianCovarianceFunctional_unbalanced _ _ _ hrs]
  exact LinearMap.congr_fun hmap F

/-- Translation carries each source quartic vertex to the translated
vertex, preserving the prescribed field order. -/
private theorem gaussianGeneratorMap_bareQuartic_translate
    {n : ℕ} (r : Fin n → Fin n) (i j : Fin n) :
    ExteriorAlgebra.map (gaussianGeneratorMap r r) (diracBareQuartic i j) =
      diracBareQuartic (r i) (r j) := by
  change ExteriorAlgebra.map (gaussianGeneratorMap r r)
    ((ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i)) *
      (ExteriorAlgebra.ι ℂ (blackVector j) * ExteriorAlgebra.ι ℂ (whiteVector j))) = _
  simp only [map_mul, ExteriorAlgebra.map_apply_ι,
    gaussianGeneratorMap_black, gaussianGeneratorMap_white]
  rfl

/-- The actual torus quartic interaction is invariant under site
translations. -/
theorem ConcreteFiniteTorusReferenceModel.interaction_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (a : (ℤ × ℤ) ⧸ Γ) :
    ExteriorAlgebra.map
      (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
      M.interaction = M.interaction := by
  simp only [ConcreteFiniteTorusReferenceModel.interaction,
    diracBareInteraction, map_sum, gaussianGeneratorMap_bareQuartic_translate,
    ConcreteFiniteTorusReferenceModel.generatorTranslation]
  have hidx (x : (ℤ × ℤ) ⧸ Γ) (flavor : Fin 2) :
      M.translateIndex a (M.index (x, flavor)) = M.index (a + x, flavor) := by
    simp [ConcreteFiniteTorusReferenceModel.translateIndex]
  simp_rw [hidx]
  exact Equiv.sum_comp (Equiv.addLeft a)
    (fun x => diracBareQuartic (M.index (x, 0)) (M.index (x, 1)) )

/-- All finite torus connected kernels are invariant under the induced
translation of their external Grassmann fields, at every shell cutoff and
every formal order (Theorem 5.17 [`thm:conditional-renormalized-trees`]). This is the exact torus
identification of the finite polynomial kernel; no infinite-volume limit
is used. -/
theorem ConcreteFiniteTorusReferenceModel.connectedKernel_translate
    {Γ : AddSubgroup (ℤ × ℤ)} [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (M : ConcreteFiniteTorusReferenceModel Γ)
    (a : (ℤ × ℤ) ⧸ Γ) (j order : ℕ) :
    ExteriorAlgebra.map
      (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
      (M.connectedKernel j order) = M.connectedKernel j order := by
  unfold ConcreteFiniteTorusReferenceModel.connectedKernel
  simpa using diracSuccessiveConnectedCoefficient_symmetry
    (M.covarianceSequence.take j)
    (gaussianGeneratorMap (M.generatorTranslation a) (M.generatorTranslation a))
    (fun C hC F => by
      obtain ⟨shells, _, rfl⟩ := List.mem_map.mp
        (List.mem_of_mem_take hC)
      exact M.gaussianFunctional_translate shells a F)
    M.interaction 1 (by simpa using M.interaction_translate a) order

end TiltedIsing.Impl.RG
