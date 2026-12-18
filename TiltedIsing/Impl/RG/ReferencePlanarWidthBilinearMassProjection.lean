-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearModeLimit
import Mathlib.Tactic

/-! # The planar two-leg mass after signed fermion projection -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem sum_perm_finTwo {B : Type*} [AddCommMonoid B] (F : Equiv.Perm (Fin 2) → B) :
    (∑ p, F p) = F 1 + F (Equiv.swap 0 1) := by
  classical
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
    intro he
    have h := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) he
    simpa using h
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hn, Fintype.card_perm, Fintype.card_fin, Nat.factorial_two]
  rw [huniv, Finset.sum_pair hn]

/-- The signed planar two-leg readout is twice the projected coefficient
on the black-white ordered word. The two fermion permutations cancel
the alternating normalization. The coupling-order factorial is already
included in the projected measure. -/
theorem referencePlanar_widthBilinearModeMass_eq_projected {r : ℕ}
    (w : ℝ) (h : ℤ) (n : ℕ) (χ : ReferenceUVBilinearChiralities 1) (ω ω' : Bool) :
    (r.factorial : ℂ)⁻¹ * referencePlanar_widthBilinearModeMass (r := r) w h n χ 0 ω ω' =
      2 * referencePlanar_widthBilinearCoefficient (r := r) w χ
        ![(ω,true),(ω',false)] h n (.inr 0) univ := by
  classical
  let α : Fin 2 → Bool × Bool := ![(ω,true),(ω',false)]
  let p : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let β := α ∘ p
  let j : Fin 2 ⊕ Fin 1 := .inr 0
  let P (a : Fin 2 → Bool × Bool) :=
    referencePlanar_widthBilinearOrderedCoefficient (r := r) w χ a h n j
  let M (s : {s // s ∈ referenceUV_bareSelections r 1 2}) :=
    referencePlanar_widthBilinearSelectedLog w χ s j h n univ
  have hα (a : Fin 2 → Bool × Bool) :
      (a 0 = (ω,true) ∧ a 1 = (ω',false)) ↔ a = α := by
    constructor
    · rintro ⟨h0,h1⟩
      funext i
      fin_cases i <;> assumption
    · rintro rfl
      simp [α]
  have hβ (a : Fin 2 → Bool × Bool) :
      (a 1 = (ω,true) ∧ a 0 = (ω',false)) ↔ a = β := by
    constructor
    · rintro ⟨h1,h0⟩
      funext i
      fin_cases i
      · simpa [β, α, p] using h0
      · simpa [β, α, p] using h1
    · rintro rfl
      simp [β, α, p]
  have hP (a : Fin 2 → Bool × Bool) :
      P a univ = (r.factorial : ℂ)⁻¹ *
        ∑ s, if referenceUV_bilinearRetainedWord χ s = a then M s else 0 := by
    unfold P referencePlanar_widthBilinearOrderedCoefficient
    rw [VectorMeasure.smul_apply, FunLike.coe_sum, Finset.sum_apply, Finset.sum_filter]
    simp only [Nat.factorial_one, Nat.cast_one, mul_one, smul_eq_mul, M]
  have hm : (r.factorial : ℂ)⁻¹ * referencePlanar_widthBilinearModeMass (r := r) w h n χ 0 ω ω' =
      P α univ - P β univ := by
    rw [hP, hP, ← mul_sub]
    congr 1
    simp only [referencePlanar_widthBilinearModeMass, hα, hβ, Finset.sum_sub_distrib, j, M]
  rw [hm]
  have hp (e : Equiv.Perm (Fin 2)) :
      ((P (α ∘ e.symm)).map (fun x => x ∘ e.sumCongr (Equiv.refl (Fin 1)))) univ =
        P (α ∘ e.symm) univ := by
    have he : Measurable (fun x : (Fin 2 ⊕ Fin 1) → ℝ × ℝ =>
        x ∘ e.sumCongr (Equiv.refl (Fin 1))) :=
      Measurable.of_eval fun i => measurable_pi_apply (e.sumCongr (Equiv.refl (Fin 1)) i)
    rw [VectorMeasure.map_apply _ he MeasurableSet.univ, preimage_univ]
  have ht (F : Equiv.Perm (Fin 1) → ℂ) : (∑ t, F t) = F 1 :=
    Fintype.sum_eq_single 1 (fun t ht => (ht (Subsingleton.elim t 1)).elim)
  have hs : p.symm = p := Equiv.symm_swap _ _
  have hpSign : (p.sign : ℂ) = -1 := by
    dsimp only [p]
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  have hsum :
      referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j univ =
        (2 : ℂ)⁻¹ * (P α univ - P β univ) := by
    unfold referencePlanar_widthBilinearCoefficient referenceUV_symmetrizeBilinearCoefficient
    simp_rw [VectorMeasure.smul_apply, FunLike.coe_sum, Finset.sum_apply]
    rw [sum_perm_finTwo]
    simp only [Nat.factorial_two, Nat.factorial_one, Nat.cast_ofNat, Nat.cast_one, mul_one, smul_eq_mul]
    rw [ht, ht]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one]
    change (2 : ℂ)⁻¹ * ((1 : ℂ) *
      ((P (α ∘ (1 : Equiv.Perm (Fin 2)).symm)).map
        (fun x => x ∘ (1 : Equiv.Perm (Fin 2)).sumCongr (Equiv.refl (Fin 1)))) univ +
      (p.sign : ℂ) * ((P (α ∘ p.symm)).map
        (fun x => x ∘ p.sumCongr (Equiv.refl (Fin 1)))) univ) = _
    rw [hp, hp, hs, hpSign]
    simp [β, sub_eq_add_neg, Equiv.Perm.one_def]
  change P α univ - P β univ =
    2 * referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j univ
  rw [hsum]
  ring

/-- A cutoff difference of the signed planar readout is bounded
by the variation of the difference of the projected coefficients. -/
theorem referencePlanar_widthBilinearModeMass_sub_enorm_le {r : ℕ}
    (w : ℝ) (h : ℤ) (n m : ℕ) (χ : ReferenceUVBilinearChiralities 1) (ω ω' : Bool) :
    let A := referencePlanar_widthBilinearModeMass (r := r) w h n χ 0 ω ω'
    let B := referencePlanar_widthBilinearModeMass (r := r) w h m χ 0 ω ω'
    let W := fun k => referencePlanar_widthBilinearCoefficient (r := r) w χ
      ![(ω,true),(ω',false)] h k (.inr 0)
    ‖(r.factorial : ℂ)⁻¹ * (A - B)‖ₑ ≤ 2 * (W n - W m).variation univ := by
  intro A B W
  dsimp only [A, B, W]
  rw [mul_sub, referencePlanar_widthBilinearModeMass_eq_projected,
    referencePlanar_widthBilinearModeMass_eq_projected, ← mul_sub]
  let U := fun k => referencePlanar_widthBilinearCoefficient (r := r) w χ
    ![(ω,true),(ω',false)] h k (.inr 0)
  change ‖(2 : ℂ) * (U n univ - U m univ)‖ₑ ≤ 2 * (U n - U m).variation univ
  rw [enorm_mul, show ‖(2 : ℂ)‖ₑ = 2 by rw [← ofReal_norm, Complex.norm_two]; norm_num,
    ← VectorMeasure.sub_apply]
  exact mul_le_mul' le_rfl (VectorMeasure.enorm_measure_le_variation _ _)

end TiltedIsing.Impl.RG
