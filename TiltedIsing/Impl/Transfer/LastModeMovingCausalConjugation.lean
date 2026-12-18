-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeExteriorConjugation
import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.Tactic

/-! # Conjugation of the physical shell moment and its field coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped ComplexConjugate Classical

/-- Componentwise conjugation in the ordered field coordinates. -/
@[expose] def lastModeGeneratorConjugation (d : ℕ) :
    GeneratorSpace d →ₛₗ[starRingEnd ℂ] GeneratorSpace d where
  toFun x i := conj (x i)
  map_add' x y := funext fun i => map_add _ (x i) (y i)
  map_smul' z x := funext fun i => map_mul _ z (x i)

private theorem fieldConjugation_single {d : ℕ} (i : Fin (2 * d)) :
    lastModeGeneratorConjugation d (Pi.single i 1) = Pi.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [lastModeGeneratorConjugation]
  · simp [lastModeGeneratorConjugation, h]

private theorem fieldConjugation_black {d : ℕ} (i : Fin d) :
    lastModeGeneratorConjugation d (blackVector i) = blackVector i :=
  fieldConjugation_single _

private theorem fieldConjugation_white {d : ℕ} (i : Fin d) :
    lastModeGeneratorConjugation d (whiteVector i) = whiteVector i :=
  fieldConjugation_single _

/-- The exterior ring map is conjugation in each ordered monomial
coordinate, with the same order on the reflected grid. -/
theorem lastModeExteriorConjugation_coord {d : ℕ} (X : Algebra d)
    (U : Finset (Fin (2 * d))) :
    (monomialBasis d).coord U (lastModeExteriorConjugation (lastModeGeneratorConjugation d) X) =
      conj ((monomialBasis d).coord U X) := by
  let b := monomialBasis d
  let c := lastModeExteriorConjugation (lastModeGeneratorConjugation d)
  have hb (V : Finset (Fin (2 * d))) : c (b V) = b V := by
    change c ((Pi.basisFun ℂ (Fin (2 * d))).ExteriorAlgebra V) = _
    rw [ExteriorAlgebra.basis_apply_ofCard _ (rfl : V.card = V.card), ExteriorAlgebra.ιMulti_family]
    dsimp only [c, b, monomialBasis]
    rw [ExteriorAlgebra.basis_apply_ofCard _ (rfl : V.card = V.card), ExteriorAlgebra.ιMulti_family,
      lastModeExteriorConjugation_word]
    congr 1
    funext j
    simp only [Function.comp_apply, Pi.basisFun_apply, fieldConjugation_single]
  rw [← b.sum_repr X]
  change b.coord U (c (∑ V, b.coord V X • b V)) = conj (b.coord U (∑ V, b.coord V X • b V))
  have hsmul (z : ℂ) (Y : Algebra d) : c (z • Y) = conj z • c Y :=
    lastModeExteriorConjugation_smul _ _ _
  simp only [map_sum, hsmul, hb, map_smul, smul_eq_mul, map_mul,
    Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  exact Finset.sum_congr rfl (fun V _ => by split_ifs <;> simp)

private def jointConjugation (d m : ℕ) :
    GeneratorSpace d × GeneratorSpace m →ₛₗ[starRingEnd ℂ] GeneratorSpace d × GeneratorSpace m where
  toFun x := (lastModeGeneratorConjugation d x.1, lastModeGeneratorConjugation m x.2)
  map_add' x y := by simp
  map_smul' z x := by simp [map_smulₛₗ]

private theorem colourWordMoment_conj {d r s : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (b : Fin r → Fin d) (w : Fin s → Fin d) :
    gaussianCovarianceFunctional (C.map conj) (gaussianColourWord b w) =
      conj (gaussianCovarianceFunctional C (gaussianColourWord b w)) := by
  by_cases hrs : r = s
  · subst s
    rw [gaussianCovarianceFunctional_colourWord, gaussianCovarianceFunctional_colourWord, map_mul]
    congr 1
    · simp [pairNormalization]
    · simp only [Matrix.det_apply, map_sum, Units.smul_def, map_zsmul, map_prod,
        Matrix.submatrix_apply, Matrix.map_apply]
  · rw [gaussianCovarianceFunctional_unbalanced _ _ _ hrs,
      gaussianCovarianceFunctional_unbalanced _ _ _ hrs, map_zero]

/-- Reflection of a finite Gaussian functional keeps the order of its
external generators and conjugates its covariance, including for a
singular covariance. -/
private theorem lastModeExternalMoment_conj {d m : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (X : GaussianExternalAlgebra d m) :
    let c := lastModeGeneratorConjugation d
    let h := lastModeGeneratorConjugation m
    externalCovarianceFunctional (C.map conj) (lastModeExteriorConjugation (jointConjugation d m) X) =
      lastModeExteriorConjugation h (externalCovarianceFunctional C X) := by
  intro c h
  let p := lastModeExteriorConjugation (jointConjugation d m)
  let q := lastModeExteriorConjugation h
  have hX : X ∈ Submodule.span ℂ (gaussianExternalWordsOn (d := m) (Set.univ : Set (Fin d))) := by
    rw [gaussianExternalWordsOn_univ_span]
    trivial
  change externalCovarianceFunctional (C.map conj) (p X) = q (externalCovarianceFunctional C X)
  induction hX using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨r, s, t, b, w, e, _, _, rfl⟩ := hY
    have hword : p (gaussianExternalWord b w e) = gaussianExternalWord b w (h ∘ e) := by
      unfold gaussianExternalWord
      dsimp only [p]
      rw [map_mul, lastModeExteriorConjugation_map c (jointConjugation d m) _
        (LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace m))
        (fun x => by simp [jointConjugation, c]),
        lastModeExteriorConjugation_map h (jointConjugation d m) _
          (LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace m))
          (fun x => by simp [jointConjugation, h]), lastModeExteriorConjugation_word]
      congr 2
      simp only [gaussianColourWord, map_mul, lastModeExteriorConjugation_word, c,
        Function.comp_def, fieldConjugation_black, fieldConjugation_white]
    rw [hword, externalCovarianceFunctional_word, externalCovarianceFunctional_word]
    dsimp only [q]
    rw [lastModeExteriorConjugation_smul, lastModeExteriorConjugation_word, colourWordMoment_conj]
  | zero => simp
  | add A B _ _ hA hB => simp only [map_add, hA, hB]
  | smul z A _ hA =>
    dsimp only [p, q] at hA ⊢
    simp only [lastModeExteriorConjugation_smul, map_smul, hA]

/-- The selected and integrated substitutions both conjugate with the
covariance on a reflected finite shell. -/
theorem lastModeShellMoment_conj {d m : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (f f' : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m)
    (hf : ∀ x, lastModeGeneratorConjugation m (f x) = f' (lastModeGeneratorConjugation d x))
    (X : Algebra d) :
    finiteVolumeShellMoment (C.map conj) LinearMap.id f'
        (lastModeExteriorConjugation (lastModeGeneratorConjugation d) X) =
      lastModeExteriorConjugation (lastModeGeneratorConjugation m)
        (finiteVolumeShellMoment C LinearMap.id f X) := by
  let c := lastModeGeneratorConjugation d
  let h := lastModeGeneratorConjugation m
  have he : ∀ x, (jointConjugation d m) (LinearMap.id.prod f x) =
      LinearMap.id.prod f' (c x) := fun x => Prod.ext rfl (hf x)
  unfold finiteVolumeShellMoment
  rw [← lastModeExteriorConjugation_map c (jointConjugation d m) _ _ he]
  exact lastModeExternalMoment_conj C _

end TiltedIsing.Impl.Transfer
