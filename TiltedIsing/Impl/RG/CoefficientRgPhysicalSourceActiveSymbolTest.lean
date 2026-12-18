-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteSymbolTest
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import Mathlib.Tactic

/-! # Active finite-volume classes and their ordered symbol tests -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped BigOperators

/-- A coordinate supported on surviving generators is unchanged by
the physical active-mode projection (§5.4.1 [`sec:infrared-scales`]). -/
theorem finiteVolumeActiveModeProjection_preserves_coord
    {d : ℕ} (T : Finset (Fin d)) (S : Finset (Fin (2 * d)))
    (hS : ∀ i ∈ S, finiteVolumeActiveModeProjection T (Pi.basisFun ℂ (Fin (2 * d)) i) =
      Pi.basisFun ℂ (Fin (2 * d)) i)
    (Z : Algebra d) :
    (monomialBasis d).coord S (ExteriorAlgebra.map (finiteVolumeActiveModeProjection T) Z) =
      (monomialBasis d).coord S Z := by
  classical
  let b := Pi.basisFun ℂ (Fin (2 * d))
  let P := finiteVolumeActiveModeProjection T
  let c := (monomialBasis d).coord S
  have hb (i : Fin (2 * d)) : P (b i) = b i ∨ P (b i) = 0 := by
    by_cases hi : i.val < d
    · let j : Fin d := ⟨i.val, hi⟩
      have he : b i = blackVector j := by
        change (Pi.basisFun ℂ (Fin (2 * d))) i = blackVector j
        rw [Pi.basisFun_apply]
        rfl
      rw [he]
      by_cases hj : j ∈ T <;> simp [P, hj]
    · let j : Fin d := ⟨i.val - d, by omega⟩
      have he : (⟨d + j.val, by omega⟩ : Fin (2 * d)) = i := by
        apply Fin.ext
        change d + (i.val - d) = i.val
        omega
      change P ((Pi.basisFun ℂ (Fin (2 * d))) i) = (Pi.basisFun ℂ (Fin (2 * d))) i ∨
        P ((Pi.basisFun ℂ (Fin (2 * d))) i) = 0
      rw [Pi.basisFun_apply, ← he]
      change P (whiteVector j) = whiteVector j ∨ P (whiteVector j) = 0
      by_cases hj : j ∈ T <;> simp [P, hj]
  have hmon (U : Finset (Fin (2 * d))) :
      ExteriorAlgebra.map P (monomialBasis d U) = monomialBasis d U ∨
        (U ≠ S ∧ ExteriorAlgebra.map P (monomialBasis d U) = 0) := by
    let f := U.orderEmbOfFin (rfl : U.card = U.card)
    have hmem (i : Fin U.card) : f i ∈ U := Finset.orderEmbOfFin_mem _ _ _
    have hword : monomialBasis d U = ExteriorAlgebra.ιMulti ℂ U.card (b ∘ f) := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ rfl, ExteriorAlgebra.ιMulti_family,
        Set.powersetCard.ofFinEmbEquiv_symm_apply]
      rfl
    by_cases hfix : ∀ i ∈ U, P (b i) = b i
    · left
      rw [hword, ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext i
      exact hfix (f i) (hmem i)
    · push Not at hfix
      obtain ⟨i, hi, hnot⟩ := hfix
      right
      refine ⟨fun h => hnot (hS i (h ▸ hi)), ?_⟩
      obtain ⟨k, hk⟩ : ∃ k, f k = i := by
        have hh : i ∈ Set.range f := by
          rw [Finset.range_orderEmbOfFin]
          exact hi
        exact hh
      rw [hword, ExteriorAlgebra.map_apply_ιMulti]
      exact (ExteriorAlgebra.ιMulti ℂ U.card).map_coord_zero k
        (show P (b (f k)) = 0 by rw [hk]; exact (hb i).resolve_left hnot)
  have hlin : c.comp (ExteriorAlgebra.map P).toLinearMap = c := by
    apply (monomialBasis d).ext
    intro U
    change c (ExteriorAlgebra.map P (monomialBasis d U)) = c (monomialBasis d U)
    rcases hmon U with h | ⟨hne, h⟩
    · rw [h]
    · rw [h, map_zero]
      simp [c, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  exact LinearMap.congr_fun hlin Z

/-- Two finite normalized actions in the same active-mode class give
the same ordered symbol at an active reciprocal word. The test uses
only that word's exterior coordinate (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem jetFiniteModePolynomial_symbol_eq_of_activeClass_eq
    {d n : ℕ} {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (T : Finset (Fin d))
    (α : Fin (2 * d) → Fin 4) (q : Fin (2 * d) → ℝ × ℝ) (weight : ℕ → ℂ)
    (f : Fin (n + 2) → Fin (2 * d)) (hf : Function.Injective f)
    (hn : n < 2 * d) (hw : weight n ≠ 0)
    (hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta p (α ∘ f) (q ∘ f) i))
    (hactive : ∀ i, finiteVolumeActiveModeProjection T (Pi.basisFun ℂ (Fin (2 * d)) (f i)) =
      Pi.basisFun ℂ (Fin (2 * d)) (f i))
    (h : let b := Pi.basisFun ℂ (Fin (2 * d))
         let P := finiteVolumeActiveModeProjection T
         (Quotient.mk _ (jetFiniteModePolynomial α q b weight K) : FiniteVolumeModeClass P) =
           Quotient.mk _ (jetFiniteModePolynomial α q b weight L)) :
    K.symbol (n + 1) (α ∘ f) (q ∘ f) = L.symbol (n + 1) (α ∘ f) (q ∘ f) := by
  classical
  let b := Pi.basisFun ℂ (Fin (2 * d))
  let P := finiteVolumeActiveModeProjection T
  let S := Finset.univ.image f
  have hS : ∀ i ∈ S, P (b i) = b i := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
    exact hactive k
  have hc : ExteriorAlgebra.map P (jetFiniteModePolynomial α q b weight K) =
      ExteriorAlgebra.map P (jetFiniteModePolynomial α q b weight L) := Quotient.exact h
  apply jetFiniteModePolynomial_symbol_eq_of_coord_eq α q weight f hf hn hw hrec
  change (monomialBasis d).coord S (jetFiniteModePolynomial α q b weight K) = _
  rw [← finiteVolumeActiveModeProjection_preserves_coord T S hS
    (jetFiniteModePolynomial α q b weight K),
    ← finiteVolumeActiveModeProjection_preserves_coord T S hS
      (jetFiniteModePolynomial α q b weight L), hc]

end TiltedIsing.Impl.RG
