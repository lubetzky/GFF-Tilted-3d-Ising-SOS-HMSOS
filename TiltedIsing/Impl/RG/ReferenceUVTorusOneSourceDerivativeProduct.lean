-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitLabelSum
public import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingSourceReadout
import Mathlib.Tactic

/-! # Exact product assembly with one surviving source -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

private theorem oneSourceSubset_sum {A : Type*} [AddCommMonoid A] (F : Finset (Fin 1) → A) :
    (∑ J : Finset (Fin 1), F J) = F ∅ + F Finset.univ := by
  have H : (Finset.univ : Finset (Finset (Fin 1))) = {∅, Finset.univ} := by decide
  rw [H, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ Finset.univ)]

private theorem oneSourcePerm_sum {A : Type*} [AddCommMonoid A] (F : Equiv.Perm (Fin 1) → A) :
    (∑ t : Equiv.Perm (Fin 1), F t) = F 1 := by
  classical
  exact Fintype.sum_eq_single 1 (fun t ht => (ht (Subsingleton.elim t 1)).elim)

set_option backward.isDefEq.respectTransparency false in
/-- The labeled product in the one-source quadratic sector is twice
each of the two ordered splits of the source and fermion degrees. The
one-mark scalar vanishes before the exterior products are paired. -/
theorem referenceUV_torusOneSourceLabeledProduct_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 1 → Bool) (φ : Fin 1 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) (j : Fin 2 ⊕ Fin 1) :
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let a := Fin.natAdd (r+1) (1 : Fin 3)
    let b := Fin.natAdd (r+1) (2 : Fin 3)
    let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
    let prod₀ := referenceUV_torusRestoredSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L hL M h n v χ
    let prod₁ := referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L hL M h n v χ
    (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
      (∑ J : Finset (Fin 1), ∑ C : Finset (Fin r),
        ∫ z : T × T, v (z.1-z.2) •
          (K (insert a (referenceUV_bareLabelSubset C J)) z *
           K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z)) =
    (2 : ℂ) * ((∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; prod₀ β j]) +
      (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; prod₁ β j])) := by
  classical
  intro T B Q a b K prod₀ prod₁
  let t₀ : Fin 0 ↪ Fin 1 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  let t₁ : Fin 1 ↪ Fin 1 := Function.Embedding.refl _
  have ht₀ : (Finset.univ : Finset (Fin 0)).map t₀ = ∅ := by simp
  have ht₁ : (Finset.univ : Finset (Fin 1)).map t₁ = Finset.univ := by simp [t₁]
  have ht₀' : (Finset.univ : Finset (Fin 0)).map t₀ = (Finset.univ : Finset (Fin 1)) \ Finset.univ := by
    simpa only [Finset.sdiff_self] using ht₀
  have ht₁' : (Finset.univ : Finset (Fin 1)).map t₁ = (Finset.univ : Finset (Fin 1)) \ ∅ := by
    simpa only [Finset.sdiff_empty] using ht₁
  have hχ₀ : χ ∘ t₀ = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
  have hφ₀ : φ ∘ t₀ = (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) := funext fun i => Fin.elim0 i
  let E := referenceUV_exteriorComponent (d := d)
  let read := (monomialBasis d).coord u
  let A₀ (k : ℕ) (ω : Bool) := referenceUV_torusOneMarkedCumulant (r := k)
    L hL M h n v (χ ∘ t₀) (φ ∘ t₀) P ω
  let A₁ (k : ℕ) (ω : Bool) := referenceUV_torusOneMarkedCumulant (r := k)
    L hL M h n v (χ ∘ t₁) (φ ∘ t₁) P ω
  have hCont₀ k ω : Continuous (A₀ k ω) :=
    referenceUV_torusOneMarkedCumulant_continuous L hL M h n v (χ ∘ t₀) (φ ∘ t₀) P ω
  have hCont₁ k ω : Continuous (A₁ k ω) :=
    referenceUV_torusOneMarkedCumulant_continuous L hL M h n v (χ ∘ t₁) (φ ∘ t₁) P ω
  have heven₀ k ω z : GrassmannEven (A₀ k ω z) :=
    referenceUV_torusOneMarkedCumulant_even L hL M h n v hv hev _ _
      (fun i => Fin.elim0 i) P ω z
  have heven₁ k ω z : GrassmannEven (A₁ k ω z) :=
    referenceUV_torusOneMarkedCumulant_even L hL M h n v hv hev _ _ (fun i => hφ (t₁ i)) P ω z
  have hScalar k ω z : E 0 (A₀ k ω z) = 0 := by
    apply referenceUV_exteriorComponent_zero_of_scalarZero
    unfold A₀
    rw [hχ₀, hφ₀]
    exact referenceUV_torusOneMarkedCumulant_scalar_zero k L hL M h n hM v hv hev P ω z
  let U (C : Finset (Fin r)) := Finset.univ \ C
  let D (J : Finset (Fin 1)) (C : Finset (Fin r)) :=
    ∫ z : T × T, v (z.1-z.2) •
      (K (insert a (referenceUV_bareLabelSubset C J)) z *
        K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ J))) z)
  have hC₀ (C : Finset (Fin r)) :
      read (D ∅ C) = read (∫ z : T × T, v (z.1-z.2) •
        (E 2 (K (insert a (referenceUV_bareLabelSubset C ∅)) z) *
          E 0 (K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ ∅))) z))) := by
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C ∅)) z = A₀ C.card true z.1 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P C ∅ t₀ ht₀ true z
    have hm (z : T × T) : K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ ∅))) z =
        A₁ (U C).card false z.2 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P
        (U C) (Finset.univ \ ∅) t₁ ht₁' false z
    unfold D
    simp_rw [hp, hm]
    have H := referenceUV_integral_quadraticProduct_eq v hv (A₀ C.card true) (A₁ (U C).card false)
      (hCont₀ _ _) (hCont₁ _ _) (heven₀ _ _) u hu
    change read _ = read (∫ z : T × T, v (z.1-z.2) • (E 0 (A₀ C.card true z.1) * E 2 (A₁ (U C).card false z.2))) + _ at H
    simpa only [hScalar, zero_mul, smul_zero, integral_zero, map_zero, zero_add] using H
  have hC₁ (C : Finset (Fin r)) :
      read (D Finset.univ C) = read (∫ z : T × T, v (z.1-z.2) •
        (E 0 (K (insert a (referenceUV_bareLabelSubset C Finset.univ)) z) *
          E 2 (K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ Finset.univ))) z))) := by
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C Finset.univ)) z =
        A₁ C.card true z.1 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P
        C Finset.univ t₁ ht₁ true z
    have hm (z : T × T) : K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ Finset.univ))) z =
        A₀ (U C).card false z.2 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P
        (U C) (Finset.univ \ Finset.univ) t₀ ht₀' false z
    unfold D
    simp_rw [hp, hm]
    have H := referenceUV_integral_quadraticProduct_eq v hv (A₁ C.card true) (A₀ (U C).card false)
      (hCont₁ _ _) (hCont₀ _ _) (heven₁ _ _) u hu
    change read _ = _ + read (∫ z : T × T, v (z.1-z.2) • (E 2 (A₁ C.card true z.1) * E 0 (A₀ (U C).card false z.2))) at H
    simpa only [hScalar, mul_zero, smul_zero, integral_zero, map_zero, add_zero] using H
  have H₀ := referenceUV_torusMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
    (r := r) (f₁ := 2) (f₂ := 0) L hL M h n v hv hev χ φ hφ hb ∅ t₀ t₁ ht₀ ht₁' u P
  have H₁ := referenceUV_torusMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
    (r := r) (f₁ := 0) (f₂ := 2) L hL M h n v hv hev χ φ hφ hb Finset.univ t₁ t₀ ht₁ ht₀' u P
  have Q₀ := referenceUV_torusRestoredSourceSplitProduct_pair
    (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) r L hL M h n v hv χ φ hφ hb P u j
  have Q₁ := referenceUV_torusRestoredSourceSplitProduct_pair
    (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) r L hL M h n v hv χ φ hφ hb P u j
  have hφLeft : Fin.append (φ ∘ t₀) (φ ∘ t₁) = φ := by
    funext i
    refine Fin.addCases (m := 0) (n := 1) (motive := fun i => Fin.append (φ ∘ t₀) (φ ∘ t₁) i = φ i) ?_ ?_ i
    · intro i; exact Fin.elim0 i
    · intro i
      rw [Fin.append_right]
      exact congrArg φ (Subsingleton.elim (t₁ i) (Fin.natAdd 0 i))
  have hφRight : Fin.append (φ ∘ t₁) (φ ∘ t₀) = φ := by
    funext i
    refine Fin.addCases (m := 1) (n := 0) (motive := fun i => Fin.append (φ ∘ t₁) (φ ∘ t₀) i = φ i) ?_ ?_ i
    · intro i
      rw [Fin.append_left]
      rfl
    · intro i; exact Fin.elim0 i
  have hColor₀ : χ ∘ t₀ = χ ∘ Fin.castAdd 1 := funext fun i => Fin.elim0 i
  have hColor₁ : χ ∘ t₀ = χ ∘ Fin.natAdd 1 := funext fun i => Fin.elim0 i
  have hColor₂ : χ ∘ t₁ = χ ∘ Fin.castAdd 0 := funext fun i => congrArg χ (Fin.ext rfl)
  have hColor₃ : χ ∘ t₁ = χ ∘ Fin.natAdd 0 := funext fun i => congrArg χ (Subsingleton.elim _ _)
  dsimp only at Q₀ Q₁ H₀ H₁
  simp only [Nat.zero_add, Nat.add_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul] at Q₀ Q₁
  rw [oneSourcePerm_sum] at Q₀ Q₁
  simp only [Equiv.Perm.one_def, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id,
    Function.id_comp] at Q₀ Q₁
  simp only [hφLeft, hColor₀, hColor₃] at H₀
  simp only [hφRight, hColor₁, hColor₂] at H₁
  have hc₀ : (((0+1 : ℕ).factorial : ℂ) * ((1+1 : ℕ).factorial : ℂ)) = 2 := by norm_num [Nat.factorial]
  have hc₁ : (((1+1 : ℕ).factorial : ℂ) * ((0+1 : ℕ).factorial : ℂ)) = 2 := by norm_num [Nat.factorial]
  rw [hc₀] at H₀
  rw [hc₁] at H₁
  change (r.factorial : ℂ)⁻¹ * read (∑ J, ∑ C, D J C) =
    (2 : ℂ) * ((∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; prod₀ β j]) +
      (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; prod₁ β j]))
  rw [oneSourceSubset_sum, map_add, mul_add, mul_add]
  apply congrArg₂ (· + ·)
  · calc
      _ = (r.factorial : ℂ)⁻¹ * ∑ C, read (D ∅ C) := by rw [map_sum]
      _ = _ := by
        simp_rw [hC₀]
        rw [← Q₀] at H₀
        simpa only [map_sum] using H₀
  · calc
      _ = (r.factorial : ℂ)⁻¹ * ∑ C, read (D Finset.univ C) := by rw [map_sum]
      _ = _ := by
        simp_rw [hC₁]
        rw [← Q₁] at H₁
        simpa only [map_sum] using H₁

end TiltedIsing.Impl.RG
