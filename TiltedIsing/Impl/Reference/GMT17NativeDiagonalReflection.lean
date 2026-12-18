-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeHorizontalBare
import Mathlib.Tactic

/-! # The reflected, conjugated diagonal symmetry (B.4)

On the original phase-weighted site field, diagonal reflection
contributes one common square root of i. The square swaps the
oriented bond prefactors after conjugation.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- The square root of i with positive real part, used in (B.4). -/
@[expose] noncomputable def diagonalRoot : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

theorem diagonalRoot_sq : diagonalRoot ^ 2 = Complex.I := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [diagonalRoot, div_pow, hs]
  apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, pow_two, Complex.mul_re, Complex.mul_im]

/-- The four signed multipliers of the conjugate exchange (B.4). -/
@[expose] noncomputable def diagonalFieldFactor (γ : Fin 4) : ℂ :=
  diagonalRoot * (![1, -Complex.I, -1, -Complex.I] γ)

theorem diagonalFieldFactor_sq (γ : Fin 4) :
    diagonalFieldFactor γ ^ 2 = diagonalPairFactor γ := by
  rw [diagonalFieldFactor, mul_pow, diagonalRoot_sq]
  fin_cases γ <;> norm_num [diagonalPairFactor, plusChirality, pow_two, Complex.I_mul_I]

private noncomputable def diagonalImage (n : ℕ) (i : Fin (4 * pairCount n)) :
    Gen (pairCount n) :=
  if hi : InPhiBlock i then
    let a := internalLeg n ⟨i.val + 2 * pairCount n, by unfold InPhiBlock at hi; omega⟩
    diagonalFieldFactor a.2 • majoranaVector n a.1.swap (interchangeDiagonal a.2)
  else
    let a := internalLeg n i
    diagonalFieldFactor a.2 • internalVector n a.1.swap (interchangeDiagonal a.2)

/-- The conjugate-linear diagonal reflection on both Grassmann blocks. -/
noncomputable def diagonalReflectGen (n : ℕ) :
    Gen (pairCount n) →ₛₗ[starRingEnd ℂ] Gen (pairCount n) where
  toFun U := ∑ i, star (U i) • diagonalImage n i
  map_add' U V := by
    simp only [Pi.add_apply, star_add, add_smul, Finset.sum_add_distrib]
  map_smul' c U := by
    change (∑ i, star (c * U i) • diagonalImage n i) =
      star c • ∑ i, star (U i) • diagonalImage n i
    simp only [star_mul, Finset.smul_sum, mul_smul]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm (star (U i)) (star c) _

private theorem diagonalReflectGen_single (n : ℕ) (i : Fin (4 * pairCount n)) :
    diagonalReflectGen n (Pi.single i 1) = diagonalImage n i := by
  change ∑ j, star ((Pi.single i 1 : Gen (pairCount n)) j) • diagonalImage n j = _
  classical
  simp [Pi.single_apply]

theorem swap_add_position (x y : Position) : (x + y).swap = x.swap + y.swap := rfl

private theorem swap_lift (n : ℕ) (x : Position) :
    x.swap = (liftSite (reduceSite n x)).swap +
      periodDisplacement n (x.2 / (side n : ℤ), x.1 / (side n : ℤ)) :=
  congrArg Prod.swap (liftSite_reduce_add_period n x).symm

private theorem windingSign_swap (q : Position) : windingSign q.swap = windingSign q := by
  simp [windingSign, Prod.swap, add_comm]

theorem seamSign_swap (n : ℕ) (x : Position) : seamSign n x.swap = seamSign n x := by
  unfold seamSign
  simp [Prod.swap, add_comm]

private theorem realSeam (n : ℕ) (x : Position) : star (seamSign n x) = seamSign n x := by
  unfold seamSign
  split_ifs <;> simp

theorem diagonalReflectGen_majorana (n : ℕ) (x : Position) (γ : Fin 4) :
    diagonalReflectGen n (majoranaVector n x γ) =
      diagonalFieldFactor γ • majoranaVector n x.swap (interchangeDiagonal γ) := by
  have h : majoranaVector n x.swap (interchangeDiagonal γ) =
      seamSign n x • majoranaVector n (liftSite (reduceSite n x)).swap (interchangeDiagonal γ) := by
    nth_rw 1 [swap_lift n x]
    rw [majoranaVector_add_period]
    congr 1
    exact windingSign_swap (x.1 / (side n : ℤ), x.2 / (side n : ℤ))
  rw [h]
  conv_lhs => rw [majoranaVector]
  rw [map_smulₛₗ, starRingEnd_apply, realSeam, diagonalReflectGen_single, diagonalImage,
    dite_eq_left (inPhi_fieldIndex n _ _)]
  have ht : (⟨(fieldIndex (reduceSite n x) γ).val + 2 * pairCount n,
      (internalIndex n (reduceSite n x) γ).isLt⟩ : Fin (4 * pairCount n)) =
      internalIndex n (reduceSite n x) γ := rfl
  rw [ht, internalLeg_internalIndex]
  dsimp only
  rw [smul_comm]

theorem diagonalReflectGen_internal (n : ℕ) (x : Position) (γ : Fin 4) :
    diagonalReflectGen n (internalVector n x γ) =
      diagonalFieldFactor γ • internalVector n x.swap (interchangeDiagonal γ) := by
  have h : internalVector n x.swap (interchangeDiagonal γ) =
      seamSign n x • internalVector n (liftSite (reduceSite n x)).swap (interchangeDiagonal γ) := by
    nth_rw 1 [swap_lift n x]
    rw [internalVector_add_period_reflect]
    congr 1
    exact windingSign_swap (x.1 / (side n : ℤ), x.2 / (side n : ℤ))
  rw [h]
  conv_lhs => rw [internalVector]
  rw [map_smulₛₗ, starRingEnd_apply, realSeam, diagonalReflectGen_single, diagonalImage,
    dite_eq_right (not_inPhi_internalIndex n _ _), internalLeg_internalIndex]
  dsimp only
  rw [smul_comm]

/-- The exterior action of (B.4). -/
@[expose] noncomputable def diagonalReflect (n : ℕ) : Alg (pairCount n) →+* Alg (pairCount n) :=
  conjugateExterior (diagonalReflectGen n)

private theorem fermiPhase_diagonal (γ : Fin 4) (x : Position) :
    fermiPhase (interchangeDiagonal γ) x.swap = fermiPhase γ x := by
  have h : fermiPoint (interchangeDiagonal γ) = (fermiPoint γ).swap := by
    fin_cases γ <;> rfl
  simp [fermiPhase, h, positionCharacter, Prod.swap, add_comm]

private theorem fermiPrefactor_diagonal (γ : Fin 4) :
    star (fermiPrefactor γ) * diagonalFieldFactor γ =
      diagonalRoot * fermiPrefactor (interchangeDiagonal γ) := by
  fin_cases γ <;> simp [fermiPrefactor, diagonalFieldFactor, interchangeDiagonal,
    Equiv.swap_apply_def, ← mul_assoc, mul_comm (Complex.I)]
  rw [mul_assoc, Complex.I_mul_I, mul_neg_one, neg_neg]

theorem diagonalReflectGen_siteVector (n : ℕ) (x : Position) :
    diagonalReflectGen n (siteVector n x) = diagonalRoot • siteVector n x.swap := by
  unfold siteVector
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv interchangeDiagonal _ _ fun γ => ?_
  simp only [map_smulₛₗ, starRingEnd_apply, star_mul, fermiPhase_star, diagonalReflectGen_majorana,
    smul_smul, fermiPhase_diagonal]
  congr 1
  calc
    _ = (star (fermiPrefactor γ) * diagonalFieldFactor γ) * fermiPhase γ x := by ring
    _ = _ := by rw [fermiPrefactor_diagonal]; ring

private theorem diagonalReflect_contourVertex (n : ℕ) (v : ℝ) (dir : Bool) (k : ℕ) (x : Position) :
    diagonalReflect n (contourVertex n v dir k x) = contourVertex n v (!dir) k x.swap := by
  unfold diagonalReflect contourVertex
  rw [conjugateExterior_smul, conjugateExterior_ιMulti]
  have h :
      diagonalReflectGen n ∘ (fun i => siteVector n (x + contourOffset dir k i)) =
        fun i => diagonalRoot • siteVector n (x.swap + contourOffset (!dir) k i) := by
    funext i
    rw [Function.comp_apply, diagonalReflectGen_siteVector, swap_add_position]
    cases dir <;> rfl
  rw [h, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    pow_mul diagonalRoot, diagonalRoot_sq, smul_smul]
  have hb : star (bondPrefactor dir) * Complex.I = bondPrefactor (!dir) := by
    cases dir <;> simp [bondPrefactor, Complex.I_mul_I]
  simp only [star_mul, star_pow, contourActivity_star, star_neg, star_one]
  congr 1
  calc
    _ = ((-1 : ℂ) ^ k * contourActivity n k (plaquetteActivity v)) *
        (star (bondPrefactor dir) ^ k * Complex.I ^ k) := by ring
    _ = _ := by rw [← mul_pow, hb]

private theorem diagonalReflect_plaquetteVertex (n : ℕ) (x : Position) :
    diagonalReflect n (plaquetteVertex n x) = plaquetteVertex n x.swap := by
  unfold diagonalReflect plaquetteVertex
  rw [conjugateExterior_ιMulti]
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have h : diagonalReflectGen n ∘ (fun i => siteVector n (x + plaquetteOffset i)) =
      fun i => diagonalRoot • siteVector n (x.swap + plaquetteOffset (σ i)) := by
    funext i
    rw [Function.comp_apply, diagonalReflectGen_siteVector, swap_add_position]
    fin_cases i <;> rfl
  rw [h, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpower : diagonalRoot ^ 4 = -1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, diagonalRoot_sq, pow_two, Complex.I_mul_I]
  rw [hpower]
  change (-1 : ℂ) • ExteriorAlgebra.ιMulti ℂ 4
    ((fun i => siteVector n (x.swap + plaquetteOffset i)) ∘ σ) = _
  rw [AlternatingMap.map_perm, show Equiv.Perm.sign σ = -1 from Equiv.Perm.sign_swap (by decide),
    Units.smul_def]
  simp

/-- The physical periodic bare action has the conjugate diagonal
reflection, with both orientations and full-cycle contours included. -/
theorem diagonalReflect_barePotential (n : ℕ) (v : ℝ) :
    diagonalReflect n (barePotential n v) = barePotential n v := by
  have hs (c : ℂ) (V : Alg (pairCount n)) :
      diagonalReflect n (c • V) = star c • diagonalReflect n V :=
    conjugateExterior_smul _ c V
  have hc : star (2 * plaquetteActivity v : ℂ) = 2 * plaquetteActivity v := by
    simp [plaquetteActivity, star_mul, star_div₀, mul_comm]
  have h₄ : diagonalReflect n (∑ x : Site n, plaquetteVertex n (liftSite x)) =
      ∑ x : Site n, plaquetteVertex n (liftSite x) := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _
      (fun x => diagonalReflect_plaquetteVertex n (liftSite x))
  unfold barePotential bareHigher
  rw [map_add, hs, hc, h₄, add_right_inj, map_sum]
  let e : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  refine Fintype.sum_equiv e _ _ fun dir => ?_
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun x => ?_
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  change diagonalReflect n (if countContour dir k x then contourVertex n v dir k (liftSite x)
    else 0) = if countContour (!dir) k x.swap then contourVertex n v (!dir) k (liftSite x.swap)
    else 0
  have hc' : countContour dir k x ↔ countContour (!dir) k x.swap := by
    cases dir <;> rfl
  by_cases h : countContour dir k x
  · rw [if_pos h, if_pos (hc'.mp h)]
    exact diagonalReflect_contourVertex n v dir k (liftSite x)
  · rw [if_neg h, if_neg (fun hh => h (hc'.mpr hh)), map_zero]

end TiltedIsing.Impl.Reference.GMT17Native
