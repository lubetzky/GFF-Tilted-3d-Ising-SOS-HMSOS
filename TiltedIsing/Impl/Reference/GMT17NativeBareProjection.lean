-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareReadout
import Mathlib.Tactic

/-! # Constant-field projection of the regulated bare potential

The finite-volume probe collapses sites while retaining the four ordered
Majorana labels. The four antiperiodic seam signs of a plaquette cancel,
including at the corners of the cell. The higher contours have no fourth
degree component after projection. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- Color index of an external generator, tested by the zero-momentum probe. -/
def indexColor {n : ℕ} (i : Fin (4 * pairCount n)) : Fin 4 :=
  ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

theorem indexColor_fieldIndex {n : ℕ} (x : Site n) (γ : Fin 4) :
    indexColor (n := n) (fieldIndex x γ) = γ := by
  apply Fin.ext
  have hγ := γ.isLt
  have hval : (fieldIndex x γ).val = 4 * (siteIndex x).val + γ.val := by
    by_cases h : γ.val % 2 = 1 <;>
      simp [fieldIndex, TwoBlock.phiIdx, fieldPairIndex, h] <;> omega
  simp only [indexColor, hval]
  omega

/-- Color-preserving linear map from finite site fields to the four constant fields. -/
noncomputable def constantFieldMap (n : ℕ) : Gen (pairCount n) →ₗ[ℂ] Gen 1 :=
  (Pi.basisFun ℂ (Fin (4 * pairCount n))).constr ℂ
    (fun i => Pi.single (indexColor (n := n) i) 1)

/-- Coefficient of (psi_1psi_2psi_3psi_4) after the constant-field substitution. -/
noncomputable def constantQuarticProbe (n : ℕ) : Alg (pairCount n) →ₗ[ℂ] ℂ :=
  ((TwoBlock.basis 1).coord Finset.univ).comp
    (ExteriorAlgebra.map (constantFieldMap n)).toLinearMap

/-- Volume-normalized finite constant-field quartic probe. -/
noncomputable def finiteQuarticReadout (n : ℕ) (V : Alg (pairCount n)) : ℂ :=
  (siteCount n : ℂ)⁻¹ * constantQuarticProbe n V

private theorem constantFieldMap_single (n : ℕ) (i : Fin (4 * pairCount n)) :
    constantFieldMap n (Pi.single i 1) = Pi.single (indexColor (n := n) i) 1 := by
  rw [← Pi.basisFun_apply ℂ _ i, constantFieldMap, Module.Basis.constr_basis]

theorem constantFieldMap_siteVector (n : ℕ) (x : Position) :
    constantFieldMap n (siteVector n x) = seamSign n x • constantSiteVector x := by
  classical
  unfold siteVector majoranaVector
  simp only [map_sum, map_smul, constantFieldMap_single, indexColor_fieldIndex]
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have h (γ : Fin 4) :
      (fermiPrefactor γ * fermiPhase γ x) *
          (seamSign n x * (if j = γ then (1 : ℂ) else 0)) =
        if j = γ then seamSign n x * (fermiPrefactor γ * fermiPhase γ x) else 0 := by
    split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  simp [constantSiteVector]

private def axisSeamSign (n : ℕ) (t : ℤ) : ℂ :=
  if (t / (side n : ℤ)) % 2 = 0 then 1 else -1

private theorem seamSign_factor (n : ℕ) (x : Position) :
    seamSign n x = axisSeamSign n x.1 * axisSeamSign n x.2 := by
  unfold seamSign axisSeamSign
  have h (a b : ℤ) : (a + b) % 2 = 0 ↔ (a % 2 = 0 ↔ b % 2 = 0) := by omega
  simp only [h]
  by_cases h₁ : x.1 / (side n : ℤ) % 2 = 0 <;>
    by_cases h₂ : x.2 / (side n : ℤ) % 2 = 0 <;> simp [h₁, h₂]

private theorem axisSeamSign_sq (n : ℕ) (t : ℤ) : axisSeamSign n t ^ 2 = 1 := by
  unfold axisSeamSign
  split_ifs <;> norm_num

theorem plaquette_seam_product (n : ℕ) (x : Position) :
    (∏ i : Fin 4, seamSign n (x + plaquetteOffset i)) = 1 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, plaquetteOffset, e₁, e₂,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Prod.fst_add, Prod.snd_add, add_zero,
    zero_add, mul_one, seamSign_factor]
  calc
    _ = axisSeamSign n x.1 ^ 2 * axisSeamSign n (x.1 + 1) ^ 2 *
        axisSeamSign n x.2 ^ 2 * axisSeamSign n (x.2 + 1) ^ 2 := by ring
    _ = _ := by simp [axisSeamSign_sq]

theorem constantFieldMap_plaquetteVertex (n : ℕ) (x : Position) :
    ExteriorAlgebra.map (constantFieldMap n) (plaquetteVertex n x) =
      ExteriorAlgebra.ιMulti ℂ 4 (fun i => constantSiteVector (x + plaquetteOffset i)) := by
  rw [plaquetteVertex, ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, constantFieldMap_siteVector]
  rw [AlternatingMap.map_smul_univ, plaquette_seam_product, one_smul]

private theorem constantQuarticProbe_weightedPlaquette (n : ℕ) (v : ℝ) (x : Position) :
    constantQuarticProbe n ((2 * plaquetteActivity v) • plaquetteVertex n x) = (v : ℂ) := by
  change (TwoBlock.basis 1).coord Finset.univ
    (ExteriorAlgebra.map (constantFieldMap n) ((2 * plaquetteActivity v) • plaquetteVertex n x)) = _
  rw [map_smul, constantFieldMap_plaquetteVertex]
  exact constantPlaquetteVertex_coord v x

theorem constantQuarticProbe_bareHigher (n : ℕ) (v : ℝ) :
    constantQuarticProbe n (bareHigher n v) = 0 := by
  classical
  unfold bareHigher
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro horizontal _
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := (Finset.mem_Icc.mp hk).1
  split_ifs
  · unfold contourVertex
    rw [map_smul]
    have h : constantQuarticProbe n (ExteriorAlgebra.ιMulti ℂ (2 * k)
        (fun i => siteVector n (liftSite x + contourOffset horizontal k i))) = 0 := by
      change (TwoBlock.basis 1).coord Finset.univ
        (ExteriorAlgebra.map (constantFieldMap n) (ExteriorAlgebra.ιMulti ℂ (2 * k) _)) = 0
      rw [ExteriorAlgebra.map_apply_ιMulti]
      apply word_coord_eq_zero_of_card_ne
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    rw [h, smul_zero]
  · exact map_zero _

/-- The finite bare quartic equals the (6.50) coordinate, including at
plaquettes that cross the antiperiodic seam. -/
theorem finiteQuarticReadout_bare (n : ℕ) (v : ℝ) :
    finiteQuarticReadout n (barePotential n v) = (v : ℂ) := by
  classical
  have hcard : Fintype.card (Site n) = siteCount n := by
    simp [siteCount, Fintype.card_prod, ZMod.card, pow_two]
  have hpos : (siteCount n : ℂ) ≠ 0 := by
    exact_mod_cast (show siteCount n ≠ 0 by unfold siteCount side; positivity)
  unfold finiteQuarticReadout barePotential
  rw [map_add, constantQuarticProbe_bareHigher, add_zero, Finset.smul_sum, map_sum]
  simp only [constantQuarticProbe_weightedPlaquette, Finset.sum_const, Finset.card_univ,
    hcard, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

end TiltedIsing.Impl.Reference.GMT17Native
