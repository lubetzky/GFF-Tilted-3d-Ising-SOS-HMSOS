-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalBare
import Mathlib.Tactic

/-! # Appendix B (B.2) on the corrected finite bare potential

In the original variables the block exchange multiplies the site field
by i times the (π,π) character. Adjacent sites have opposite characters,
so this action fixes each oriented bond even on a winding row.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- The signs of the block exchange (B.2), in paper order. -/
@[expose] def blockFieldSign (γ : Fin 4) : ℂ := ![-1, -1, 1, 1] γ

theorem blockFieldSign_sq (γ : Fin 4) : blockFieldSign γ ^ 2 = 1 := by
  fin_cases γ <;> norm_num [blockFieldSign]

private noncomputable def blockImage (n : ℕ) (i : Fin (4 * pairCount n)) :
    Gen (pairCount n) :=
  if hi : InPhiBlock i then
    let a := internalLeg n ⟨i.val + 2 * pairCount n, by unfold InPhiBlock at hi; omega⟩
    blockFieldSign a.2 • majoranaVector n a.1 (interchangeBlocks a.2)
  else
    let a := internalLeg n i
    blockFieldSign a.2 • internalVector n a.1 (interchangeBlocks a.2)

/-- The linear block exchange on the external and integrated generators. -/
noncomputable def blockInterchangeGen (n : ℕ) : Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n) :=
  (Pi.basisFun ℂ _).constr ℂ (blockImage n)

theorem blockInterchangeGen_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    blockInterchangeGen n (majoranaVector n x γ) =
      blockFieldSign γ • majoranaVector n x (interchangeBlocks γ) := by
  unfold majoranaVector
  rw [map_smul, ← Pi.basisFun_apply, blockInterchangeGen, Module.Basis.constr_basis, blockImage,
    dite_eq_left (inPhi_fieldIndex n _ _)]
  have ht : (⟨(fieldIndex (reduceSite n x) γ).val + 2 * pairCount n,
      (internalIndex n (reduceSite n x) γ).isLt⟩ : Fin (4 * pairCount n)) =
      internalIndex n (reduceSite n x) γ := rfl
  rw [ht, internalLeg_internalIndex]
  dsimp only
  rw [majoranaVector_lift, smul_comm]

theorem blockInterchangeGen_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    blockInterchangeGen n (internalVector n x γ) =
      blockFieldSign γ • internalVector n x (interchangeBlocks γ) := by
  unfold internalVector
  rw [map_smul, ← Pi.basisFun_apply, blockInterchangeGen, Module.Basis.constr_basis, blockImage,
    dite_eq_right (not_inPhi_internalIndex n _ _), internalLeg_internalIndex]
  dsimp only
  rw [internalVector_lift, smul_comm]

/-- The block exchange on the finite Grassmann algebra. -/
@[expose] noncomputable def blockInterchange (n : ℕ) : Alg (pairCount n) →ₐ[ℂ] Alg (pairCount n) :=
  ExteriorAlgebra.map (blockInterchangeGen n)

theorem fermiPhase_one_mul_three (x : Position) :
    fermiPhase 1 x * fermiPhase 3 x = fermiPhase 2 x := by
  simp only [fermiPhase, fermiPoint, positionCharacter]
  rw [← Complex.exp_add]
  congr 1
  change (((Real.pi * (x.1 : ℝ) + 0 * (x.2 : ℝ) : ℝ) : ℂ) * Complex.I) +
    (((0 * (x.1 : ℝ) + Real.pi * (x.2 : ℝ) : ℝ) : ℂ) * Complex.I) =
    (((Real.pi * (x.1 : ℝ) + Real.pi * (x.2 : ℝ) : ℝ) : ℂ) * Complex.I)
  push_cast
  ring

private theorem fermiPhase_block (x : Position) (γ : Fin 4) :
    fermiPhase γ x = fermiPhase 2 x * fermiPhase (interchangeBlocks γ) x := by
  have h0 : fermiPhase 0 x = 1 := by simp [fermiPhase, fermiPoint, positionCharacter]
  have h1 := fermiPhase_sq 1 x
  have h2 := fermiPhase_sq 2 x
  have h3 := fermiPhase_sq 3 x
  rw [pow_two] at h1 h2 h3
  fin_cases γ
  · change fermiPhase 0 x = fermiPhase 2 x * fermiPhase 2 x
    rw [h0, h2]
  · change fermiPhase 1 x = fermiPhase 2 x * fermiPhase 3 x
    rw [← fermiPhase_one_mul_three, mul_assoc, h3, mul_one]
  · change fermiPhase 2 x = fermiPhase 2 x * fermiPhase 0 x
    rw [h0, mul_one]
  · change fermiPhase 3 x = fermiPhase 2 x * fermiPhase 1 x
    rw [← fermiPhase_one_mul_three, mul_comm (fermiPhase 1 x) (fermiPhase 3 x),
      mul_assoc, h1, mul_one]

private theorem fermiPrefactor_block (γ : Fin 4) :
    fermiPrefactor γ * blockFieldSign γ = Complex.I * fermiPrefactor (interchangeBlocks γ) := by
  fin_cases γ <;> norm_num [fermiPrefactor, blockFieldSign, interchangeBlocks, Complex.I_mul_I,
    pow_two]

private noncomputable def blockSiteFactor (x : Position) : ℂ :=
  Complex.I * fermiPhase 2 x

theorem blockInterchangeGen_siteVector (n : ℕ) (x : Position) :
    blockInterchangeGen n (siteVector n x) = (Complex.I * fermiPhase 2 x) • siteVector n x := by
  unfold siteVector
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv interchangeBlocks _ _ fun γ => ?_
  simp only [map_smul, blockInterchangeGen_majorana, smul_smul]
  congr 1
  rw [fermiPhase_block x γ]
  calc
    _ = (fermiPrefactor γ * blockFieldSign γ) *
        (fermiPhase 2 x * fermiPhase (interchangeBlocks γ) x) := by ring
    _ = _ := by rw [fermiPrefactor_block]; ring

private theorem blockSiteFactor_bond (x : Position) (dir : Bool) :
    blockSiteFactor x * blockSiteFactor (x + bondDirection dir) = 1 := by
  have hs : fermiPhase 2 (bondDirection dir) = -1 := by
    cases dir <;> simp [fermiPhase, fermiPoint, bondDirection, e₁, e₂, positionCharacter,
      Complex.exp_pi_mul_I]
  have h := fermiPhase_sq 2 x
  rw [pow_two] at h
  unfold blockSiteFactor
  rw [fermiPhase_add]
  calc
    _ = (Complex.I * Complex.I) * (fermiPhase 2 x * fermiPhase 2 x) *
        fermiPhase 2 (bondDirection dir) := by ring
    _ = _ := by rw [Complex.I_mul_I, h, hs]; norm_num

private theorem blockInterchange_plaquetteVertex (n : ℕ) (x : Position) :
    blockInterchange n (plaquetteVertex n x) = plaquetteVertex n x := by
  rw [blockInterchange, plaquetteVertex, ExteriorAlgebra.map_apply_ιMulti]
  have h : blockInterchangeGen n ∘ (fun i => siteVector n (x + plaquetteOffset i)) =
      fun i => blockSiteFactor (x + plaquetteOffset i) • siteVector n (x + plaquetteOffset i) := by
    funext i
    exact blockInterchangeGen_siteVector n _
  have hprod : (∏ i : Fin 4, blockSiteFactor (x + plaquetteOffset i)) = 1 := by
    rw [Fin.prod_univ_four]
    change blockSiteFactor (x + 0) * blockSiteFactor (x + e₁) *
      blockSiteFactor (x + e₂) * blockSiteFactor (x + (e₁ + e₂)) = 1
    have hx : x + (e₁ + e₂) = (x + e₂) + e₁ := by abel
    rw [add_zero, hx, mul_assoc (blockSiteFactor x * blockSiteFactor (x + e₁))]
    simpa only [bondDirection, if_true, one_mul] using
      congrArg₂ (· * ·) (blockSiteFactor_bond x true) (blockSiteFactor_bond (x + e₂) true)
  rw [h, AlternatingMap.map_smul_univ, hprod, one_smul]

private theorem blockInterchange_contourVertex (n : ℕ) (v : ℝ) (dir : Bool) (k : ℕ)
    (x : Position) :
    blockInterchange n (contourVertex n v dir k x) = contourVertex n v dir k x := by
  rw [blockInterchange, contourVertex, map_smul, ExteriorAlgebra.map_apply_ιMulti]
  have h : blockInterchangeGen n ∘ (fun i => siteVector n (x + contourOffset dir k i)) =
      fun i => blockSiteFactor (x + contourOffset dir k i) •
        siteVector n (x + contourOffset dir k i) := by
    funext i
    exact blockInterchangeGen_siteVector n _
  rw [h, AlternatingMap.map_smul_univ]
  have e : (∏ i, blockSiteFactor (x + contourOffset dir k i)) = 1 := by
    rw [← (bondSlots k).prod_comp, Fintype.prod_prod_type]
    apply Finset.prod_eq_one
    intro i _
    simp only [contourOffset_bondSlots, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero, ← add_assoc]
    exact blockSiteFactor_bond _ dir
  rw [e, one_smul]

/-- The actual periodic bare action is invariant under (B.2), including
the full-cycle activities and all higher degrees. -/
theorem blockInterchange_barePotential (n : ℕ) (v : ℝ) :
    blockInterchange n (barePotential n v) = barePotential n v := by
  unfold barePotential bareHigher
  simp only [map_add, map_smul, map_sum, blockInterchange_plaquetteVertex, add_right_inj]
  apply Finset.sum_congr rfl
  intro dir _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp only [map_zero, blockInterchange_contourVertex]

end TiltedIsing.Impl.Reference.GMT17Native
