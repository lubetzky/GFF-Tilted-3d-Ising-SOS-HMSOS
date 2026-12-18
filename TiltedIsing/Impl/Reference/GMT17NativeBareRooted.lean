-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareLocalization
public import TiltedIsing.Impl.Reference.GMT17NativeKernelCoordinates
import Mathlib.Tactic

/-! # Rooted localization of the bare plaquette

The signed sum of GMT17 (6.33) pins one of the four fields at the
origin. The other three displacements then have coordinates in
`[-1,1]`, where their centered lifts have weight one. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

private theorem siteIndex_injective (n : ℕ) : Function.Injective (@siteIndex n) := by
  intro x y h
  have hv := congrArg Fin.val h
  change x.1.val * side n + x.2.val = y.1.val * side n + y.2.val at hv
  have hfirst : x.1.val = y.1.val := by
    have hq := congrArg (fun t : ℕ => t / side n) hv
    have hf (t : Site n) :
        (t.1.val * side n + t.2.val) / side n = t.1.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos (side n)),
        Nat.div_eq_of_lt (ZMod.val_lt t.2), zero_add]
    exact (hf x).symm.trans (hq.trans (hf y))
  have hsecond : x.2.val = y.2.val := by
    rw [hfirst] at hv
    omega
  exact Prod.ext (ZMod.val_injective _ hfirst) (ZMod.val_injective _ hsecond)

private theorem fieldIndex_injective {n : ℕ} {x y : Site n} {a b : Fin 4}
    (h : fieldIndex x a = fieldIndex y b) : x = y ∧ a = b := by
  have hab := congrArg (indexColor (n := n)) h
  simp only [indexColor_fieldIndex] at hab
  subst b
  refine ⟨siteIndex_injective n ?_, rfl⟩
  apply Fin.ext
  have hv := congrArg Fin.val h
  by_cases ha : a.val % 2 = 1 <;>
    simp [fieldIndex, TwoBlock.phiIdx, fieldPairIndex, ha] at hv <;> omega

private theorem siteVector_coordinate (n : ℕ) (x : Position) (y : Site n) (a : Fin 4) :
    siteVector n x (fieldIndex y a) =
      if reduceSite n x = y then seamSign n x * constantSiteVector x a else 0 := by
  classical
  unfold siteVector majoranaVector
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have h (b : Fin 4) : fieldIndex y a = fieldIndex (reduceSite n x) b ↔
      reduceSite n x = y ∧ b = a := by
    constructor
    · exact fun he => ⟨(fieldIndex_injective he).1.symm, (fieldIndex_injective he).2.symm⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp_rw [h]
  by_cases hy : reduceSite n x = y
  · simp only [hy, true_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, constantSiteVector]
    ring
  · simp [hy]

private theorem reduceSite_add (n : ℕ) (x y : Position) :
    reduceSite n (x + y) = reduceSite n x + reduceSite n y := by
  ext <;> simp [reduceSite]

private theorem reduceSite_sub (n : ℕ) (x y : Position) :
    reduceSite n (x - y) = reduceSite n x - reduceSite n y := by
  ext <;> simp [reduceSite]

private theorem reduceSite_liftSite (n : ℕ) (x : Site n) :
    reduceSite n (liftSite x) = x := by
  exact Prod.ext (ZMod.intCast_zmod_cast x.1) (ZMod.intCast_zmod_cast x.2)

private theorem reduceSite_zero (n : ℕ) : reduceSite n 0 = 0 := by
  ext <;> simp [reduceSite]

private theorem offset_bounds (i : Fin 4) :
    0 ≤ (plaquetteOffset i).1 ∧ (plaquetteOffset i).1 ≤ 1 ∧
    0 ≤ (plaquetteOffset i).2 ∧ (plaquetteOffset i).2 ≤ 1 := by
  fin_cases i <;> decide

private theorem small_axis_eq (n : ℕ) (a t : ℤ)
    (ha : |a| ≤ 1) (ht : |t| ≤ (n : ℤ) + 2)
    (h : (a : ZMod (side n)) = (t : ZMod (side n))) : a = t := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a t (side n)).mp h
  have ha' := abs_le.mp ha
  have ht' := abs_le.mp ht
  have hsmall : (t - a).natAbs < (side n : ℤ).natAbs := by
    have hs : ((side n : ℕ) : ℤ) = 2 * ((n : ℤ) + 2) := by simp [side]
    omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hsmall
  omega

private theorem rootOffset_mem (n : ℕ) (i j : Fin 4) :
    plaquetteOffset i - plaquetteOffset j ∈ relativePositions n := by
  have hi := offset_bounds i
  have hj := offset_bounds j
  change _ ∈ (Finset.Icc (-((n : ℤ) + 2)) (n + 2)).product
    (Finset.Icc (-((n : ℤ) + 2)) (n + 2))
  rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

private theorem rootOffset_weight (n : ℕ) (i j : Fin 4) :
    liftWeight n (plaquetteOffset i - plaquetteOffset j) = 1 := by
  have hi := offset_bounds i
  have hj := offset_bounds j
  unfold liftWeight
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h₁ : |(plaquetteOffset i).1 - (plaquetteOffset j).1| ≤ 1 := abs_le.mpr (by omega)
  have h₂ : |(plaquetteOffset i).2 - (plaquetteOffset j).2| ≤ 1 := abs_le.mpr (by omega)
  rw [ite_eq_right (by omega), ite_eq_right (by omega), one_mul]

private theorem rootOffset_unique (n : ℕ) (i j : Fin 4) (t : Position)
    (ht : t ∈ relativePositions n)
    (h : reduceSite n (plaquetteOffset i - plaquetteOffset j) = reduceSite n t) :
    t = plaquetteOffset i - plaquetteOffset j := by
  have hi := offset_bounds i
  have hj := offset_bounds j
  change t ∈ (Finset.Icc (-((n : ℤ) + 2)) (n + 2)).product
    (Finset.Icc (-((n : ℤ) + 2)) (n + 2)) at ht
  rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at ht
  apply Prod.ext
  · exact (small_axis_eq n _ _ (abs_le.mpr (by simp only [Prod.fst_sub]; omega))
      (abs_le.mpr ht.1) (congrArg Prod.fst h)).symm
  · exact (small_axis_eq n _ _ (abs_le.mpr (by simp only [Prod.snd_sub]; omega))
      (abs_le.mpr ht.2) (congrArg Prod.snd h)).symm

private noncomputable def liftedEvaluation (n : ℕ) (x t : Position) (a : Fin 4) : ℂ :=
  seamSign n t * siteVector n x (fieldIndex (reduceSite n t) a)

private theorem liftedEvaluation_eq (n : ℕ) (x t : Position) (a : Fin 4) :
    liftedEvaluation n x t a =
      if reduceSite n x = reduceSite n t then
        seamSign n t * (seamSign n x * constantSiteVector x a)
      else 0 := by
  rw [liftedEvaluation, siteVector_coordinate]
  split_ifs <;> simp

private theorem top_placement (n : ℕ) (x : Site n) (j : Fin 4) :
    reduceSite n (liftSite x + plaquetteOffset j) = reduceSite n 0 ↔
      x = -reduceSite n (plaquetteOffset j) := by
  rw [reduceSite_add, reduceSite_liftSite, reduceSite_zero, add_eq_zero_iff_eq_neg]

private theorem shifted_placement (n : ℕ) (x : Site n) (i j : Fin 4)
    (hx : x = -reduceSite n (plaquetteOffset j)) :
    reduceSite n (liftSite x + plaquetteOffset i) =
      reduceSite n (plaquetteOffset i - plaquetteOffset j) := by
  rw [reduceSite_add, reduceSite_liftSite, reduceSite_sub, hx, sub_eq_add_neg, add_comm]

private theorem sum_liftedEvaluation (n : ℕ) (x : Site n) (i j a : Fin 4)
    (hx : x = -reduceSite n (plaquetteOffset j)) :
    ∑ t ∈ relativePositions n, liftWeight n t *
      liftedEvaluation n (liftSite x + plaquetteOffset i) t a =
      seamSign n (plaquetteOffset i - plaquetteOffset j) *
        (seamSign n (liftSite x + plaquetteOffset i) *
          constantSiteVector (liftSite x + plaquetteOffset i) a) := by
  classical
  rw [Finset.sum_eq_single_of_mem _ (rootOffset_mem n i j), rootOffset_weight, one_mul,
    liftedEvaluation_eq, ite_eq_left (shifted_placement n x i j hx)]
  intro t ht hne
  rw [liftedEvaluation_eq, ite_eq_right, mul_zero]
  exact fun h => hne (rootOffset_unique n i j t ht ((shifted_placement n x i j hx).symm.trans h))

private theorem plaquette_signed_det (n : ℕ) (x : Position) (t : Fin 4 → Position)
    (σ : Equiv.Perm (Fin 4)) :
    (((4 : ℕ).factorial : ℂ)⁻¹ * ∏ i, seamSign n (t i) /
        fermiPhase (σ i) (t i)) *
      (Matrix.of fun i j => siteVector n (x + plaquetteOffset i)
        (fieldIndex (reduceSite n (t j)) (σ j))).det *
      (∏ i, fermiPhase (σ i) (t i)) =
    (24 : ℂ)⁻¹ *
      (Matrix.of fun i j => liftedEvaluation n (x + plaquetteOffset i) (t j) (σ j)).det := by
  have hphase (i : Fin 4) : fermiPhase (σ i) (t i) ≠ 0 := Complex.exp_ne_zero _
  have hprod : (∏ i, fermiPhase (σ i) (t i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => hphase i)
  have hmatrix : (Matrix.of fun i j => liftedEvaluation n
      (x + plaquetteOffset i) (t j) (σ j)) =
      Matrix.of fun i j => seamSign n (t j) *
        (Matrix.of fun i j => siteVector n (x + plaquetteOffset i)
          (fieldIndex (reduceSite n (t j)) (σ j))) i j := rfl
  rw [hmatrix, Matrix.det_mul_row, Finset.prod_div_distrib]
  norm_num [Nat.factorial]
  field_simp

private theorem quarticPermutationTerm_plaquette (n : ℕ) (x x₂ x₃ x₄ : Position)
    (σ : Equiv.Perm (Fin 4)) :
    quarticPermutationTerm n (plaquetteVertex n x) x₂ x₃ x₄ σ =
      (24 : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∑ τ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i, liftedEvaluation n (x + plaquetteOffset (τ i))
            (![0, x₂, x₃, x₄] i) (σ i) := by
  rw [quarticPermutationTerm, plaquetteVertex, phaseStrippedKernel_ιMulti]
  let t : Fin 4 → Position := ![0, x₂, x₃, x₄]
  have h := plaquette_signed_det n x t σ
  have hd := Matrix.det_apply' (Matrix.of fun i j =>
    liftedEvaluation n (x + plaquetteOffset i) (t j) (σ j))
  simp only [Matrix.of_apply] at hd
  simp only [localizedQuarticWord]
  calc
    _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * _ := by
      rw [mul_assoc]
    _ = _ := by rw [h, hd]; ring

private theorem sum_three {α : Type*} (s : Finset α) (w : α → ℂ)
    (g : Fin 4 → α → ℂ) (t₀ : α) :
    (∑ t₁ ∈ s, ∑ t₂ ∈ s, ∑ t₃ ∈ s, w t₁ * w t₂ * w t₃ *
      ∏ i, g i (![t₀, t₁, t₂, t₃] i)) =
    g 0 t₀ * ((∑ t ∈ s, w t * g 1 t) *
      ((∑ t ∈ s, w t * g 2 t) * (∑ t ∈ s, w t * g 3 t))) := by
  calc
    _ = (((g 0 t₀ * (∑ t ∈ s, w t * g 3 t)) *
        (∑ t ∈ s, w t * g 2 t)) * (∑ t ∈ s, w t * g 1 t)) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t₁ _
      apply Finset.sum_congr rfl
      intro t₂ _
      apply Finset.sum_congr rfl
      intro t₃ _
      simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
        Matrix.cons_val_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        show (Fin.succ (2 : Fin 3)) = 3 by decide, mul_one]
      ring
    _ = _ := by ring

private theorem placement_rooted_sum (n : ℕ) (x : Site n)
    (τ σ : Equiv.Perm (Fin 4)) :
    (∑ x₂ ∈ relativePositions n, ∑ x₃ ∈ relativePositions n,
      ∑ x₄ ∈ relativePositions n, liftWeight n x₂ * liftWeight n x₃ * liftWeight n x₄ *
        ∏ i, liftedEvaluation n (liftSite x + plaquetteOffset (τ i))
          (![0, x₂, x₃, x₄] i) (σ i)) =
    if x = -reduceSite n (plaquetteOffset (τ 0)) then
      ∏ i, constantSiteVector (plaquetteOffset (τ i)) (σ i)
    else 0 := by
  classical
  rw [sum_three _ _ (fun i t =>
    liftedEvaluation n (liftSite x + plaquetteOffset (τ i)) t (σ i))]
  by_cases hx : x = -reduceSite n (plaquetteOffset (τ 0))
  · rw [ite_eq_left hx]
    rw [sum_liftedEvaluation n x (τ 1) (τ 0) (σ 1) hx,
      sum_liftedEvaluation n x (τ 2) (τ 0) (σ 2) hx,
      sum_liftedEvaluation n x (τ 3) (τ 0) (σ 3) hx, liftedEvaluation_eq,
      ite_eq_left ((top_placement n x (τ 0)).mpr hx)]
    let g (i : Fin 4) :=
      seamSign n (plaquetteOffset (τ i) - plaquetteOffset (τ 0)) *
        (seamSign n (liftSite x + plaquetteOffset (τ i)) *
          constantSiteVector (liftSite x + plaquetteOffset (τ i)) (σ i))
    have h₀ : seamSign n 0 *
        (seamSign n (liftSite x + plaquetteOffset (τ 0)) *
          constantSiteVector (liftSite x + plaquetteOffset (τ 0)) (σ 0)) = g 0 := by
      simp [g]
    rw [h₀]
    change g 0 * (g 1 * (g 2 * g 3)) = _
    have hprod : (∏ i, g i) = g 0 * (g 1 * (g 2 * g 3)) := by
      simp [Fin.prod_univ_succ]
    rw [← hprod]
    dsimp only [g]
    simp_rw [Finset.prod_mul_distrib]
    have hs₁ : (∏ i, seamSign n (plaquetteOffset (τ i) - plaquetteOffset (τ 0))) = 1 := by
      rw [Fintype.prod_equiv τ _ (fun i =>
        seamSign n (-plaquetteOffset (τ 0) + plaquetteOffset i)) (by
          intro i
          rw [sub_eq_add_neg, add_comm])]
      exact plaquette_seam_product n _
    have hs₂ : (∏ i, seamSign n (liftSite x + plaquetteOffset (τ i))) = 1 := by
      rw [Fintype.prod_equiv τ _ (fun i => seamSign n (liftSite x + plaquetteOffset i))
        (fun _ => rfl)]
      exact plaquette_seam_product n _
    rw [hs₁, hs₂, one_mul, one_mul]
    calc
      _ = ∏ i, fermiPhase (σ i) (liftSite x) *
          constantSiteVector (plaquetteOffset (τ i)) (σ i) := by
        apply Finset.prod_congr rfl
        intro i _
        simp only [constantSiteVector, fermiPhase_add]
        ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _
          (fun i => fermiPhase i (liftSite x)) (fun _ => rfl), fermiPhase_product, one_mul]
  · have hn := (top_placement n x (τ 0)).not.mpr hx
    rw [ite_eq_right hx, liftedEvaluation_eq, ite_eq_right hn, zero_mul]

private theorem bare_corner_det :
    (Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j).det = -16 := by
  have h :
      (Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j) =
        !![1, -Complex.I, Complex.I, 1;
            1, Complex.I, -Complex.I, 1;
            1, -Complex.I, -Complex.I, -1;
            1, Complex.I, Complex.I, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [constantSiteVector, plaquetteOffset, e₁, e₂, fermiPrefactor, fermiPhase,
        fermiPoint, positionCharacter, ← Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_two_pi_mul_I]
    rw [show ((Real.pi : ℂ) + Real.pi) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  rw [h, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Fin.predAbove]
  all_goals ring_nf
  all_goals rw [Complex.I_sq]; norm_num

private theorem placement_signed_sum (τ : Equiv.Perm (Fin 4)) :
    ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ i, constantSiteVector (plaquetteOffset (τ i)) (σ i) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (-16) := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => constantSiteVector (plaquetteOffset i) j
  calc
    _ = ((M.submatrix τ id).transpose).det := by
      rw [Matrix.det_apply']
      rfl
    _ = _ := by rw [Matrix.det_transpose, Matrix.det_permute, bare_corner_det]

private theorem quarticPermutationTerm_sum (n : ℕ) (W : Site n → Alg (pairCount n))
    (x₂ x₃ x₄ : Position) (σ : Equiv.Perm (Fin 4)) :
    quarticPermutationTerm n (∑ x : Site n, W x) x₂ x₃ x₄ σ =
      ∑ x : Site n, quarticPermutationTerm n (W x) x₂ x₃ x₄ σ := by
  classical
  let w := localizedQuarticWord x₂ x₃ x₄ σ
  have h (S : Finset (Fin (4 * pairCount n))) :
      (if hS : S.card = 4 then (TwoBlock.basis (pairCount n)).coord S
        (∑ x : Site n, W x) * (orderingMatrix n w S hS).det else 0) =
      ∑ x : Site n, if hS : S.card = 4 then (TwoBlock.basis (pairCount n)).coord S
        (W x) * (orderingMatrix n w S hS).det else 0 := by
    by_cases hS : S.card = 4
    · simp only [hS, dite_eq_left, map_sum, Finset.sum_mul]
    · simp [hS]
  dsimp only [w] at h
  simp only [quarticPermutationTerm, phaseStrippedKernel, h]
  rw [Finset.sum_comm (s := Finset.univ (α := Finset (Fin (4 * pairCount n))))
    (t := Finset.univ (α := Site n))]
  simp only [Finset.mul_sum, Finset.sum_mul]

private theorem ell_sum_plaquette (n : ℕ) :
    ell n (∑ x : Site n, plaquetteVertex n (liftSite x)) = -16 := by
  classical
  simp only [ell, quarticPermutationTerm_sum, quarticPermutationTerm_plaquette]
  let s := relativePositions n
  have unwind (x₂ x₃ x₄ : Position) :
      (liftWeight n x₂ * liftWeight n x₃ * liftWeight n x₄) *
        (∑ σ : Equiv.Perm (Fin 4), ∑ x : Site n,
          (24 : ℂ)⁻¹ * ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∑ τ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ i, liftedEvaluation n (liftSite x + plaquetteOffset (τ i))
                (![0, x₂, x₃, x₄] i) (σ i)) =
      ∑ τ : Equiv.Perm (Fin 4), ∑ σ : Equiv.Perm (Fin 4), ∑ x : Site n,
        ((24 : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) *
          ((liftWeight n x₂ * liftWeight n x₃ * liftWeight n x₄) *
            ∏ i, liftedEvaluation n (liftSite x + plaquetteOffset (τ i))
              (![0, x₂, x₃, x₄] i) (σ i)) := by
    simp only [Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Site n))
      (t := Finset.univ (α := Equiv.Perm (Fin 4)))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro x _
    ring
  simp_rw [unwind]
  change (∑ x₂ ∈ s, ∑ x₃ ∈ s, ∑ x₄ ∈ s, _) = _
  simp_rw [Finset.sum_comm (s := s) (t := Finset.univ (α := Equiv.Perm (Fin 4))),
    Finset.sum_comm (s := s) (t := Finset.univ (α := Site n))]
  simp only [← Finset.mul_sum]
  simp only [s]
  simp only [placement_rooted_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsign (τ : Equiv.Perm (Fin 4)) :
      (((Equiv.Perm.sign τ : ℤ) : ℂ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have hterm (τ : Equiv.Perm (Fin 4)) :
      (∑ σ : Equiv.Perm (Fin 4), (24 : ℂ)⁻¹ * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i, constantSiteVector (plaquetteOffset (τ i)) (σ i)) = (24 : ℂ)⁻¹ * (-16) := by
    simp only [mul_assoc, ← Finset.mul_sum, placement_signed_sum]
    rw [← mul_assoc (((Equiv.Perm.sign τ : ℤ) : ℂ)), ← pow_two, hsign, one_mul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  norm_num

/-- At every even regulator side, the full rooted (6.33) readout of the
bare action is the quartic coordinate (6.50). -/
theorem ell_bare (n : ℕ) (v : ℝ) :
    ell n (barePotential n v) = (v : ℂ) := by
  rw [barePotential, ell_add, ell_bareHigher, add_zero, ell_smul, ell_sum_plaquette,
    plaquetteActivity]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
