-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridMarkedOrder
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridOrder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Signed quotient BBF terms of the marked grid logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- A finite site-word presentation of the ordinary and marked input gives
the exact singleton-marked signed BBF polynomial at each physical shell
order, with the same covariance, retained field map, and factorial as the
zero-source logarithm. The word list may be the union of the two input
presentations, with zero coefficients in the unused positions. Empty
output is included (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_shellGridLogOrder_hasDerivAt_markedBBF
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {n d : ℕ} {X I : Type*} [Fintype I]
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (leg : Fin n → FiniteVolumeBBFGridLeg Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (word : I → List X) (c m : I → ℂ) (black : X → Bool) (b w : X → Fin n)
    (heven : ∀ i, Even (word i).length) (r : ℕ) :
    let F := firstStepGaussianLinearGeneratorMap
      (fun i j => finiteVolumeBBFGridBlack Γ τ (leg i) (grid j))
      (fun i j => finiteVolumeBBFGridWhite Γ τ (leg i) (grid j))
    let C := Matrix.diagonal (fun j => g (grid j).1 (finiteVolumeBBFGridMomentum Γ τ (grid j)))
    let Cq := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (leg i) (leg j)
    let v x := if black x then blackVector (b x) else whiteVector (w x)
    let node i := ((word i).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    let V := ExteriorAlgebra.map F (∑ i, c i • node i)
    let Q := ExteriorAlgebra.map F (∑ i, m i • node i)
    let K (u : Fin (r + 1) → I) :=
      let words := word ∘ u
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial Cq (firstTreeInputWordFamily words)
        (black ∘ label) (b ∘ label) (w ∘ label) (((P.comp F) ∘ v) ∘ label)
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ u : Fin (r + 1) → I, ∑ j : Fin (r + 1),
        (∏ i, if i = j then m (u i) else c (u i)) • K u) 0 := by
  classical
  intro F C Cq v node V Q K
  let U (t : ℂ) := ∑ i, (c i + t * m i) • node i
  let weight (t : ℂ) (i : I) := c i + t * m i
  have hcoeff (t : ℂ) :
      finiteVolumeBBFGridLogCoefficient C P (V + t • Q) (r + 1) =
        (((r + 1).factorial : ℂ)⁻¹) • ∑ u : Fin (r + 1) → I,
          (∏ i, weight t (u i)) • K u := by
    have hU : V + t • Q = ExteriorAlgebra.map F (U t) := by
      simp only [V, Q, U, add_smul, mul_smul, Finset.sum_add_distrib, map_add]
      rw [← Finset.smul_sum, map_smul]
    let G := (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod P
    have hG : G.comp F = F.prod (P.comp F) := by
      ext x <;> simp [G]
    have hmoment : firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map G).toLinearMap)
        (ExteriorAlgebra.map F (U t)) =
        firstSourceExternalMomentSeries
          ((externalCovarianceFunctional C).comp
            (ExteriorAlgebra.map (F.prod (P.comp F))).toLinearMap) (U t) := by
      ext j
      simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply]
      rw [← map_pow, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hG]
    rw [hU, finiteVolumeBBFGridLogCoefficient]
    change firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map G).toLinearMap)
        (ExteriorAlgebra.map F (U t))) (r + 1) = _
    rw [hmoment, ← finiteVolumeBBFOrderPolynomial_eq_logCoefficient_of_gridWords Γ τ hτ g grid leg
      (P.comp F) (U t) word (weight t) black b w heven rfl r]
    rw [finiteVolumeBBFOrderPolynomial, Finset.smul_sum]
  simp_rw [hcoeff]
  suffices h : HasDerivAt (fun t : ℂ => ∑ u : Fin (r + 1) → I,
      (∏ i, weight t (u i)) • K u)
      (∑ u : Fin (r + 1) → I, ∑ j : Fin (r + 1),
        (∏ i, if i = j then m (u i) else c (u i)) • K u) 0 by
    exact h.const_smul (((r + 1).factorial : ℂ)⁻¹)
  apply HasDerivAt.fun_sum
  intro u _
  have hf (i : Fin (r + 1)) : HasDerivAt (fun t => weight t (u i)) (m (u i)) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0 : ℂ)).mul_const (m (u i))).const_add (c (u i)))
  have hprod := (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hf i).smul_const (K u)
  refine hprod.congr_deriv ?_
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp only [weight, zero_mul, add_zero, smul_eq_mul]
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j), ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun i hi => (ite_eq_right (Finset.ne_of_mem_erase hi)).symm

end TiltedIsing.Impl.Transfer
