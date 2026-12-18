-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitLabelSum
import TiltedIsing.Impl.RG.ReferenceUVTwoSourceSplits
import Mathlib.Tactic

/-! # The two-source scalar product and its labeled factorials -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- With two surviving sources and no fermions, each factor must carry
one unmarked source, because the one-mark scalar vanishes. The sum
over the two ordered label splits is the projected product with
factor `4`, after the two-source factorial is divided out. -/
theorem referenceUV_torusTwoSourceLabeledProduct_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 2 → Bool) (φ : Fin 2 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    (j : Fin 0 ⊕ Fin 2) :
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let a := Fin.natAdd (r+2) (1 : Fin 3)
    let b := Fin.natAdd (r+2) (2 : Fin 3)
    let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
    let prod := referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r L hL M h n v χ
    ((r.factorial : ℂ) * (2 : ℕ).factorial)⁻¹ * (monomialBasis d).coord ∅
      (∑ J : Finset (Fin 2), ∑ C : Finset (Fin r),
        ∫ z : T × T, v (z.1-z.2) •
          (K (insert a (referenceUV_bareLabelSubset C J)) z *
           K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z)) =
    (4 : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest (∅ : Finset (Fin (2*d))) β Q φ x
      ∂[B; prod β j]) := by
  classical
  intro T B Q a b K prod
  let t₀ : Fin 0 ↪ Fin 2 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  let t₂ : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  have ht₀ : (Finset.univ : Finset (Fin 0)).map t₀ = ∅ := by simp
  have ht₂ : (Finset.univ : Finset (Fin 2)).map t₂ = Finset.univ := by simp [t₂]
  have ht₀' : (Finset.univ : Finset (Fin 0)).map t₀ = (Finset.univ : Finset (Fin 2)) \ Finset.univ := by
    simpa only [Finset.sdiff_self] using ht₀
  have ht₂' : (Finset.univ : Finset (Fin 2)).map t₂ = (Finset.univ : Finset (Fin 2)) \ ∅ := by
    simpa only [Finset.sdiff_empty] using ht₂
  let U (C : Finset (Fin r)) := Finset.univ \ C
  let V (J : Finset (Fin 2)) := Finset.univ \ J
  let E := referenceUV_exteriorComponent (d := d) 0
  let R := (monomialBasis d).coord ∅
  let D (J : Finset (Fin 2)) (C : Finset (Fin r)) :=
    ∫ z : T × T, v (z.1-z.2) •
      (K (insert a (referenceUV_bareLabelSubset C J)) z *
        K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z)
  let D' (J : Finset (Fin 2)) (C : Finset (Fin r)) :=
    ∫ z : T × T, v (z.1-z.2) •
      (E (K (insert a (referenceUV_bareLabelSubset C J)) z) *
        E (K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z))
  let A {q : ℕ} (t : Fin q ↪ Fin 2) (k : ℕ) (ω : Bool) :=
    referenceUV_torusOneMarkedCumulant (r := k) L hL M h n v (χ ∘ t) (φ ∘ t) P ω
  have hA {q : ℕ} (t : Fin q ↪ Fin 2) (k : ℕ) (ω : Bool) : Continuous (A t k ω) :=
    referenceUV_torusOneMarkedCumulant_continuous L hL M h n v (χ ∘ t) (φ ∘ t) P ω
  have hzero k ω z : E (A t₀ k ω z) = 0 := by
    apply referenceUV_exteriorComponent_zero_of_scalarZero
    have hχ : χ ∘ t₀ = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
    have hf : φ ∘ t₀ = (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) := funext fun i => Fin.elim0 i
    unfold A
    rw [hχ, hf]
    exact referenceUV_torusOneMarkedCumulant_scalar_zero k L hL M h n hM v hv hev P ω z
  have hP {q₁ q₂ : ℕ} (J : Finset (Fin 2)) (C : Finset (Fin r))
      (s : Fin q₁ ↪ Fin 2) (t : Fin q₂ ↪ Fin 2)
      (hs : Finset.univ.map s = J) (ht : Finset.univ.map t = V J) :
      R (D J C) = R (D' J C) := by
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C J)) z = A s C.card true z.1 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P C J s hs true z
    have hm (z : T × T) :
        K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z = A t (U C).card false z.2 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P (U C) (V J) t ht false z
    unfold D D'
    simp_rw [hp, hm]
    exact referenceUV_integral_scalarProduct_eq v hv _ _ (hA s _ _) (hA t _ _)
  have h₀ (C : Finset (Fin r)) : R (D ∅ C) = 0 := by
    rw [hP ∅ C t₀ t₂ ht₀ ht₂']
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C ∅)) z = A t₀ C.card true z.1 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P C ∅ t₀ ht₀ true z
    unfold D'
    simp only [hp, hzero, zero_mul, smul_zero, integral_zero, map_zero]
  have h₂ (C : Finset (Fin r)) : R (D Finset.univ C) = 0 := by
    rw [hP Finset.univ C t₂ t₀ ht₂ ht₀']
    have hm (z : T × T) : K (insert b (referenceUV_bareLabelSubset (U C) (V Finset.univ))) z =
        A t₀ (U C).card false z.2 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock L hL M h n v hv hev χ φ hφ P
        (U C) (V Finset.univ) t₀ ht₀' false z
    unfold D'
    simp only [hm, hzero, mul_zero, smul_zero, integral_zero, map_zero]
  let left (t : Equiv.Perm (Fin 2)) : Fin 1 ↪ Fin 2 :=
    (Fin.castAddEmb 1).trans t.symm.toEmbedding
  let right (t : Equiv.Perm (Fin 2)) : Fin 1 ↪ Fin 2 :=
    (Fin.natAddEmb 1).trans t.symm.toEmbedding
  have hone : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp [Fin.eq_zero i]
  have hs (t : Equiv.Perm (Fin 2)) : Finset.univ.map (left t) = {t.symm 0} := by
    rw [hone, Finset.map_singleton]
    rfl
  have ht (t : Equiv.Perm (Fin 2)) : Finset.univ.map (right t) = V {t.symm 0} := by
    rw [hone, Finset.map_singleton]
    change {right t 0} = (Finset.univ : Finset (Fin 2)) \ {t.symm 0}
    rw [referenceUV_twoSourceSingleton_complement]
    rfl
  have hφt (t : Equiv.Perm (Fin 2)) :
      Fin.append (φ ∘ left t) (φ ∘ right t) = φ ∘ t.symm := by
    funext i
    refine Fin.addCases (m := 1) (n := 1) (motive := fun i =>
      Fin.append (φ ∘ left t) (φ ∘ right t) i = (φ ∘ t.symm) i) ?_ ?_ i
    · intro k
      simp only [Fin.append_left]
      rfl
    · intro k
      simp only [Fin.append_right]
      rfl
  have H (t : Equiv.Perm (Fin 2)) :=
    referenceUV_torusMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
      (r := r) (f₁ := 0) (f₂ := 0) L hL M h n v hv hev χ φ hφ hb
      {t.symm 0} (left t) (right t) (hs t) (ht t) ∅ P
  have hprod := referenceUV_torusRestoredSourceSplitProduct_pair
    (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r L hL M h n v hv χ φ hφ hb P ∅ j
  have hc₁ (t : Equiv.Perm (Fin 2)) : χ ∘ left t =
      χ ∘ t.symm ∘ (Fin.castAdd 1 : Fin 1 → Fin 2) := rfl
  have hc₂ (t : Equiv.Perm (Fin 2)) : χ ∘ right t =
      χ ∘ t.symm ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) := rfl
  dsimp only at H hprod
  simp only [hφt, hc₁, hc₂] at H
  change ((r.factorial : ℂ) * (2 : ℕ).factorial)⁻¹ * R (∑ J, ∑ C, D J C) =
    (4 : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest (∅ : Finset (Fin (2*d))) β Q φ x ∂[B; prod β j])
  rw [hprod]
  simp only [map_sum]
  rw [referenceUV_sum_twoSourceSingletons (fun J => ∑ C, R (D J C))
    (Finset.sum_eq_zero fun C _ => h₀ C) (Finset.sum_eq_zero fun C _ => h₂ C)]
  rw [← mul_assoc (4 : ℂ), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have H' := H t
  simp only [map_sum] at H'
  simp_rw [hP _ _ (left t) (right t) (hs t) (ht t)]
  rw [mul_inv_rev, mul_assoc]
  rw [show ((r.factorial : ℂ)⁻¹ * (∑ C, R (D' {t.symm 0} C))) = _ from H']
  norm_num [Nat.factorial] <;> ring

end TiltedIsing.Impl.RG
