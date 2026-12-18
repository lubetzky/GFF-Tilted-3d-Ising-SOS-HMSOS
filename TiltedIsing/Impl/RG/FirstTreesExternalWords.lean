-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCumulant
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Tactic

/-! # Absolute external-word coefficients on their actual supports

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Expanding each external vector in the coordinate
basis retains its actual output support. The coefficient of a word
of coordinate generators has norm at most one and vanishes away
from its range; repetitions vanish by alternation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- A word of coordinate generators has at most one nonzero exterior
basis coefficient, of norm one. Repeated generators yield zero. -/
theorem firstTreeExternalBasisWord_coord_norm {d t : ℕ}
    (f : Fin t → Fin (2*d)) (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin (2*d))) ∘ f))‖ ≤
      if U = Finset.univ.image f then 1 else 0 := by
  classical
  by_cases hf : Function.Injective f
  · have hcard : (Finset.univ.image f).card = t := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    let σ : Equiv.Perm (Fin t) :=
      (Finset.orderIsoOfFin (Finset.univ.image f) hcard).toEquiv.trans
        ((Set.equivOfEq Fintype.coe_image_univ).trans (Equiv.ofInjective f hf).symm)
    have hs : ExteriorAlgebra.ιMulti ℂ t
        (((Pi.basisFun ℂ (Fin (2*d))) ∘ f) ∘ σ) =
          monomialBasis d (Finset.univ.image f) := by
      rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ (Fin (2*d))) hcard,
        ExteriorAlgebra.ιMulti_family, Function.comp_assoc]
      apply congrArg (fun v : Fin t → GeneratorSpace d => ExteriorAlgebra.ιMulti ℂ t v)
      funext i
      apply congrArg ((Pi.basisFun ℂ (Fin (2*d))) : Fin (2*d) → GeneratorSpace d)
      simp [σ, Equiv.apply_ofInjective_symm]
      try rfl
    rw [AlternatingMap.map_perm] at hs
    have hs' : (σ.sign : ℂ) •
        ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin (2*d))) ∘ f) =
          monomialBasis d (Finset.univ.image f) := by
      simpa only [Units.smul_def, Int.cast_smul_eq_zsmul] using hs
    have hn := congrArg (fun z => ‖(monomialBasis d).coord U z‖) hs'
    simp only [map_smul, norm_smul, firstTree_unitSign_norm, one_mul] at hn
    rw [hn]
    by_cases hU : U = Finset.univ.image f
    · subst U; simp
    · simp [hU, Ne.symm hU]
  · have hz : ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin (2*d))) ∘ f) = 0 :=
      AlternatingMap.map_eq_zero_of_not_injective _ _ (fun h => hf (Function.Injective.of_comp h))
    rw [hz, map_zero, norm_zero]
    split_ifs <;> positivity

/-- Expanding the external vectors into coordinate assignments gives
an absolute coefficient bound that remembers their actual output set. -/
theorem firstTreeExternalWord_coord_bound {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (U : Finset (Fin (2*d))) :
    ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ ≤
      ∑ f : Fin t → Fin (2*d), (∏ i, ‖e i (f i)‖) *
        (if U = Finset.univ.image f then 1 else 0) := by
  have he : e = fun i => ∑ j : Fin (2*d), e i j • (Pi.basisFun ℂ (Fin (2*d))) j := by
    funext i
    exact ((Pi.basisFun ℂ (Fin (2*d))).sum_repr (e i)).symm
  have hexpand : ExteriorAlgebra.ιMulti ℂ t e =
      ∑ f : Fin t → Fin (2*d), (∏ i, e i (f i)) •
        ExteriorAlgebra.ιMulti ℂ t ((Pi.basisFun ℂ (Fin (2*d))) ∘ f) := by
    conv_lhs => rw [he]
    change (ExteriorAlgebra.ιMulti ℂ t).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro f hf
    exact (ExteriorAlgebra.ιMulti ℂ t (M := GeneratorSpace d)).toMultilinearMap.map_smul_univ
      (fun i => e i (f i)) (fun i => (Pi.basisFun ℂ (Fin (2*d))) (f i))
  rw [hexpand, map_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro f hf
  simp only [map_smul, norm_smul, norm_prod]
  exact mul_le_mul_of_nonneg_left (firstTreeExternalBasisWord_coord_norm f U)
    (Finset.prod_nonneg (fun i hi => norm_nonneg _))

/-- Any nonnegative weight on the actual output support can be kept
through the absolute external-word expansion. This includes the
anchored positive spatial weight of the source norm. -/
theorem firstTreeExternalWord_weighted_bound {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (W : Finset (Fin (2*d)) → ℝ)
    (hW : ∀ U, 0 ≤ W U) :
    (∑ U, ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ * W U) ≤
      ∑ f : Fin t → Fin (2*d), (∏ i, ‖e i (f i)‖) * W (Finset.univ.image f) := by
  calc
    _ ≤ ∑ U, (∑ f : Fin t → Fin (2*d), (∏ i, ‖e i (f i)‖) *
        (if U = Finset.univ.image f then 1 else 0)) * W U :=
      Finset.sum_le_sum (fun U hU => mul_le_mul_of_nonneg_right
        (firstTreeExternalWord_coord_bound e U) (hW U))
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f hf
      simp

/-- Slotwise weighted convolution norms control the entire external
word. A spatial covering estimate can supply `hcover` for each output
assignment, keeping the positive output-support weight until this step. -/
theorem firstTreeExternalWord_product_bound {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (W : Finset (Fin (2*d)) → ℝ)
    (hW : ∀ U, 0 ≤ W U) (h : Fin t → Fin (2*d) → ℝ) (B : ℝ)
    (hcover : ∀ f : Fin t → Fin (2*d), W (Finset.univ.image f) ≤ B*∏ i, h i (f i)) :
    (∑ U, ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ * W U) ≤
      B * ∏ i : Fin t, ∑ j : Fin (2*d), ‖e i j‖*h i j := by
  apply (firstTreeExternalWord_weighted_bound e W hW).trans
  calc
    _ ≤ ∑ f : Fin t → Fin (2*d), (∏ i, ‖e i (f i)‖) * (B*∏ i, h i (f i)) :=
      Finset.sum_le_sum (fun f hf => mul_le_mul_of_nonneg_left (hcover f)
        (Finset.prod_nonneg (fun i hi => norm_nonneg _)))
    _ = B * ∑ f : Fin t → Fin (2*d), ∏ i, (‖e i (f i)‖*h i (f i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by rw [Fintype.prod_sum]

end TiltedIsing.Impl.RG
