-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBlockInterchange
import Mathlib.Tactic

/-! # Appendix B (B.3) on the corrected native bare potential

In the phased site variables the chiral exchange is horizontal
reflection times the character of the second Fermi point and the factor
−i. The factor on each bond compensates exactly for the conjugation of
the oriented bond prefactor in (B.1).
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- Signs of the reflected chirality exchange (B.3), in paper order. -/
@[expose] def chiralFieldSign (γ : Fin 4) : ℂ := ![-1, 1, -1, 1] γ

theorem chiralFieldSign_sq (γ : Fin 4) : chiralFieldSign γ ^ 2 = 1 := by
  fin_cases γ <;> norm_num [chiralFieldSign]

private noncomputable def chiralImage (n : ℕ) (i : Fin (4 * pairCount n)) :
    Gen (pairCount n) :=
  if hi : InPhiBlock i then
    let a := internalLeg n ⟨i.val + 2 * pairCount n, by unfold InPhiBlock at hi; omega⟩
    chiralFieldSign a.2 • majoranaVector n (reflectY a.1) (interchangeChiralities a.2)
  else
    let a := internalLeg n i
    chiralFieldSign a.2 • internalVector n (reflectY a.1) (interchangeChiralities a.2)

/-- Linear action (B.3) on both finite Grassmann blocks. -/
noncomputable def chiralInterchangeGen (n : ℕ) : Gen (pairCount n) →ₗ[ℂ] Gen (pairCount n) :=
  (Pi.basisFun ℂ _).constr ℂ (chiralImage n)

private theorem reflectedVector_lift (n : ℕ) (x : Position) (γ : Fin 4) :
    majoranaVector n (reflectY x) γ =
      seamSign n x • majoranaVector n (reflectY (liftSite (reduceSite n x))) γ := by
  nth_rw 1 [reflectY_lift n x]
  rw [majoranaVector_add_period, windingSign_reflectY]
  rfl

private theorem reflectedInternalVector_lift (n : ℕ) (x : Position) (γ : Fin 4) :
    internalVector n (reflectY x) γ =
      seamSign n x • internalVector n (reflectY (liftSite (reduceSite n x))) γ := by
  nth_rw 1 [reflectY_lift n x]
  rw [internalVector_add_period_reflect, windingSign_reflectY]
  rfl

theorem chiralInterchangeGen_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    chiralInterchangeGen n (majoranaVector n x γ) =
      chiralFieldSign γ • majoranaVector n (reflectY x) (interchangeChiralities γ) := by
  rw [reflectedVector_lift]
  conv_lhs => rw [majoranaVector]
  rw [map_smul, ← Pi.basisFun_apply, chiralInterchangeGen, Module.Basis.constr_basis, chiralImage,
    dite_eq_left (inPhi_fieldIndex n _ _)]
  have ht : (⟨(fieldIndex (reduceSite n x) γ).val + 2 * pairCount n,
      (internalIndex n (reduceSite n x) γ).isLt⟩ : Fin (4 * pairCount n)) =
      internalIndex n (reduceSite n x) γ := rfl
  rw [ht, internalLeg_internalIndex]
  dsimp only
  rw [smul_comm]

theorem chiralInterchangeGen_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    chiralInterchangeGen n (internalVector n x γ) =
      chiralFieldSign γ • internalVector n (reflectY x) (interchangeChiralities γ) := by
  rw [reflectedInternalVector_lift]
  conv_lhs => rw [internalVector]
  rw [map_smul, ← Pi.basisFun_apply, chiralInterchangeGen, Module.Basis.constr_basis, chiralImage,
    dite_eq_right (not_inPhi_internalIndex n _ _), internalLeg_internalIndex]
  dsimp only
  rw [smul_comm]

/-- The chirality exchange on the finite Grassmann algebra. -/
@[expose] noncomputable def chiralInterchange (n : ℕ) : Alg (pairCount n) →ₐ[ℂ] Alg (pairCount n) :=
  ExteriorAlgebra.map (chiralInterchangeGen n)

private theorem fermiPhase_chiral (x : Position) (γ : Fin 4) :
    fermiPhase γ x = fermiPhase 1 x * fermiPhase (interchangeChiralities γ) (reflectY x) := by
  rw [fermiPhase_reflectY]
  have h0 : fermiPhase 0 x = 1 := by simp [fermiPhase, fermiPoint, positionCharacter]
  have h1 := fermiPhase_sq 1 x
  rw [pow_two] at h1
  fin_cases γ
  · change fermiPhase 0 x = fermiPhase 1 x * fermiPhase 1 x
    rw [h0, h1]
  · change fermiPhase 1 x = fermiPhase 1 x * fermiPhase 0 x
    rw [h0, mul_one]
  · exact (fermiPhase_one_mul_three x).symm
  · change fermiPhase 3 x = fermiPhase 1 x * fermiPhase 2 x
    rw [← fermiPhase_one_mul_three, ← mul_assoc, h1, one_mul]

private theorem fermiPrefactor_chiral (γ : Fin 4) :
    fermiPrefactor γ * chiralFieldSign γ =
      -Complex.I * fermiPrefactor (interchangeChiralities γ) := by
  fin_cases γ <;> norm_num [fermiPrefactor, chiralFieldSign, interchangeChiralities, Complex.I_mul_I]

private noncomputable def chiralSiteFactor (x : Position) : ℂ := -Complex.I * fermiPhase 1 x

theorem chiralInterchangeGen_siteVector (n : ℕ) (x : Position) :
    chiralInterchangeGen n (siteVector n x) =
      (-Complex.I * fermiPhase 1 x) • siteVector n (reflectY x) := by
  unfold siteVector
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv interchangeChiralities _ _ fun γ => ?_
  simp only [map_smul, chiralInterchangeGen_majorana, smul_smul]
  congr 1
  rw [fermiPhase_chiral x γ]
  calc
    _ = (fermiPrefactor γ * chiralFieldSign γ) *
        (fermiPhase 1 x * fermiPhase (interchangeChiralities γ) (reflectY x)) := by ring
    _ = _ := by rw [fermiPrefactor_chiral]; ring

private theorem chiralSiteFactor_bond (x : Position) (dir : Bool) :
    chiralSiteFactor x * chiralSiteFactor (x + bondDirection dir) = if dir then 1 else -1 := by
  have hs : fermiPhase 1 (bondDirection dir) = if dir then -1 else 1 := by
    cases dir <;> simp [fermiPhase, fermiPoint, bondDirection, e₁, e₂, positionCharacter,
      Complex.exp_pi_mul_I]
  have h := fermiPhase_sq 1 x
  rw [pow_two] at h
  unfold chiralSiteFactor
  rw [fermiPhase_add]
  calc
    _ = (Complex.I * Complex.I) * (fermiPhase 1 x * fermiPhase 1 x) *
        fermiPhase 1 (bondDirection dir) := by ring
    _ = _ := by rw [Complex.I_mul_I, h, hs]; cases dir <;> norm_num

private theorem chiralInterchange_plaquetteVertex (n : ℕ) (x : Position) :
    chiralInterchange n (plaquetteVertex n x) = horizontalReflect n (plaquetteVertex n x) := by
  rw [chiralInterchange, horizontalReflect, plaquetteVertex, ExteriorAlgebra.map_apply_ιMulti,
    conjugateExterior_ιMulti]
  have h : chiralInterchangeGen n ∘ (fun i => siteVector n (x + plaquetteOffset i)) =
      fun i => chiralSiteFactor (x + plaquetteOffset i) •
        siteVector n (reflectY (x + plaquetteOffset i)) := by
    funext i
    exact chiralInterchangeGen_siteVector n _
  have hprod : (∏ i : Fin 4, chiralSiteFactor (x + plaquetteOffset i)) = 1 := by
    rw [Fin.prod_univ_four]
    change chiralSiteFactor (x + 0) * chiralSiteFactor (x + e₁) *
      chiralSiteFactor (x + e₂) * chiralSiteFactor (x + (e₁ + e₂)) = 1
    have hx : x + (e₁ + e₂) = (x + e₂) + e₁ := by abel
    rw [add_zero, hx, mul_assoc (chiralSiteFactor x * chiralSiteFactor (x + e₁))]
    simpa only [bondDirection, if_true, one_mul] using
      congrArg₂ (· * ·) (chiralSiteFactor_bond x true) (chiralSiteFactor_bond (x + e₂) true)
  rw [h, AlternatingMap.map_smul_univ, hprod, one_smul]
  congr 1
  funext i
  exact (horizontalReflectGen_siteVector n _).symm

private theorem chiralInterchange_contourVertex (n : ℕ) (v : ℝ) (dir : Bool) (k : ℕ)
    (x : Position) :
    chiralInterchange n (contourVertex n v dir k x) =
      horizontalReflect n (contourVertex n v dir k x) := by
  rw [chiralInterchange, horizontalReflect, contourVertex, map_smul, conjugateExterior_smul,
    ExteriorAlgebra.map_apply_ιMulti, conjugateExterior_ιMulti]
  have h : chiralInterchangeGen n ∘ (fun i => siteVector n (x + contourOffset dir k i)) =
      fun i => chiralSiteFactor (x + contourOffset dir k i) •
        siteVector n (reflectY (x + contourOffset dir k i)) := by
    funext i
    exact chiralInterchangeGen_siteVector n _
  have h' : horizontalReflectGen n ∘ (fun i => siteVector n (x + contourOffset dir k i)) =
      fun i => siteVector n (reflectY (x + contourOffset dir k i)) := by
    funext i
    exact horizontalReflectGen_siteVector n _
  rw [h, h', AlternatingMap.map_smul_univ, smul_smul]
  have e : (∏ i, chiralSiteFactor (x + contourOffset dir k i)) =
      (if dir then (1 : ℂ) else -1) ^ k := by
    rw [← (bondSlots k).prod_comp, Fintype.prod_prod_type]
    calc
      _ = ∏ _ : Fin k, (if dir then (1 : ℂ) else -1) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [contourOffset_bondSlots, Fin.prod_univ_two, Fin.val_zero, Fin.val_one,
          Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero, ← add_assoc]
        exact chiralSiteFactor_bond _ dir
      _ = _ := by simp
  rw [e, star_mul, star_mul, star_pow, star_pow, star_neg, star_one, contourActivity_star]
  have hb : star (bondPrefactor dir) = bondPrefactor dir * (if dir then 1 else -1 : ℂ) := by
    cases dir <;> simp [bondPrefactor]
  rw [hb, mul_pow, mul_assoc]
  congr 1
  ring

/-- The corrected bare action has the chirality exchange (B.3) in all degrees. -/
theorem chiralInterchange_barePotential (n : ℕ) (v : ℝ) :
    chiralInterchange n (barePotential n v) = barePotential n v := by
  nth_rw 2 [← horizontalReflect_barePotential n v]
  unfold barePotential bareHigher
  have hs (c : ℂ) (V : Alg (pairCount n)) :
      horizontalReflect n (c • V) = star c • horizontalReflect n V :=
    conjugateExterior_smul _ c V
  have h : star (2 * plaquetteActivity v : ℂ) = 2 * plaquetteActivity v := by
    simp [plaquetteActivity, star_mul, star_div₀, mul_comm]
  simp only [map_add, map_smul, map_sum, hs, h, chiralInterchange_plaquetteVertex, add_right_inj]
  apply Finset.sum_congr rfl
  intro dir _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp only [map_zero, chiralInterchange_contourVertex]

end TiltedIsing.Impl.Reference.GMT17Native
