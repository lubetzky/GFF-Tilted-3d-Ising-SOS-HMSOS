-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedSplit
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSourceSplitProduct
import all TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceDerivativeProduct
import TiltedIsing.Impl.RG.ReferenceUVTwoSourceSplits
import Mathlib.Tactic

/-! # Quadratic and scalar source products in the transported C.3 band -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The labeled product in the one-source quadratic sector is twice
each of the two ordered splits of the source and fermion degrees. The
one-mark scalar vanishes before the exterior products are paired. -/
theorem nativeUVC3TopOneSourceLabeledProduct_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 1 → Bool) (φ : Fin 1 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ] GeneratorSpace d)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) (j : Fin 2 ⊕ Fin 1) :
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let a := Fin.natAdd (r+1) (1 : Fin 3)
    let b := Fin.natAdd (r+1) (2 : Fin 3)
    let K := nativeUVMarkedLabeledCumulant (r := r) L hL ambient (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) v χ φ P
    let prod₀ := nativeUVC3TopFullSourceSplitProduct (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1)
      r L hL top h M v χ
    let prod₁ := nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0)
      r L hL top h M v χ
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
  have hzeroIntegral : read (∫ _ : T × T, (0 : Algebra d)) = 0 := by
    exact (congrArg read (MeasureTheory.integral_zero (μ := (volume : Measure (T × T)))
      (G := Algebra d))).trans (map_zero read)
  let A₀ (k : ℕ) (ω : Bool) := nativeUVC3TopOneMarkedCumulant (r := k)
    L hL top h M ambient v (χ ∘ t₀) (φ ∘ t₀) P ω
  let A₁ (k : ℕ) (ω : Bool) := nativeUVC3TopOneMarkedCumulant (r := k)
    L hL top h M ambient v (χ ∘ t₁) (φ ∘ t₁) P ω
  have hCont₀ k ω : Continuous (A₀ k ω) :=
    nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v (χ ∘ t₀) (φ ∘ t₀) P ω
  have hCont₁ k ω : Continuous (A₁ k ω) :=
    nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v (χ ∘ t₁) (φ ∘ t₁) P ω
  have heven₀ k ω z : GrassmannEven (A₀ k ω z) :=
    nativeUVC3TopOneMarkedCumulant_even L hL top h M ambient v hv hev _ _
      (fun i => Fin.elim0 i) P ω z
  have heven₁ k ω z : GrassmannEven (A₁ k ω z) :=
    nativeUVC3TopOneMarkedCumulant_even L hL top h M ambient v hv hev _ _ (fun i => hφ (t₁ i)) P ω z
  have hScalar k ω z : E 0 (A₀ k ω z) = 0 := by
    apply referenceUV_exteriorComponent_zero_of_scalarZero
    unfold A₀
    rw [hχ₀, hφ₀]
    exact nativeUVC3TopMarkedOneSource_scalar_eq_zero_on k L hL top h M ambient hh hambient v hv hev P ω z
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
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P C ∅ t₀ ht₀ true z
    have hm (z : T × T) : K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ ∅))) z =
        A₁ (U C).card false z.2 :=
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P
        (U C) (Finset.univ \ ∅) t₁ ht₁' false z
    unfold D
    simp_rw [hp, hm]
    have H := referenceUV_integral_quadraticProduct_eq v hv (A₀ C.card true) (A₁ (U C).card false)
      (hCont₀ _ _) (hCont₁ _ _) (heven₀ _ _) u hu
    change read _ = read (∫ z : T × T, v (z.1-z.2) • (E 0 (A₀ C.card true z.1) * E 2 (A₁ (U C).card false z.2))) + _ at H
    simpa only [hScalar, zero_mul, smul_zero, hzeroIntegral, zero_add] using H
  have hC₁ (C : Finset (Fin r)) :
      read (D Finset.univ C) = read (∫ z : T × T, v (z.1-z.2) •
        (E 0 (K (insert a (referenceUV_bareLabelSubset C Finset.univ)) z) *
          E 2 (K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ Finset.univ))) z))) := by
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C Finset.univ)) z =
        A₁ C.card true z.1 :=
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P
        C Finset.univ t₁ ht₁ true z
    have hm (z : T × T) : K (insert b (referenceUV_bareLabelSubset (U C) (Finset.univ \ Finset.univ))) z =
        A₀ (U C).card false z.2 :=
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P
        (U C) (Finset.univ \ Finset.univ) t₀ ht₀' false z
    unfold D
    simp_rw [hp, hm]
    have H := referenceUV_integral_quadraticProduct_eq v hv (A₁ C.card true) (A₀ (U C).card false)
      (hCont₁ _ _) (hCont₀ _ _) (heven₁ _ _) u hu
    change read _ = _ + read (∫ z : T × T, v (z.1-z.2) • (E 2 (A₁ C.card true z.1) * E 0 (A₀ (U C).card false z.2))) at H
    simpa only [hScalar, mul_zero, smul_zero, hzeroIntegral, add_zero] using H
  have H₀ := nativeUVC3TopMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
    (r := r) (f₁ := 2) (f₂ := 0) L hL top h M ambient v hv hev χ φ hφ hh hambient hb ∅ t₀ t₁ ht₀ ht₁' u P
  have H₁ := nativeUVC3TopMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
    (r := r) (f₁ := 0) (f₂ := 2) L hL top h M ambient v hv hev χ φ hφ hh hambient hb Finset.univ t₁ t₀ ht₁ ht₀' u P
  have Q₀ := nativeUVC3TopFullSourceSplitProduct_pair
    (f₁ := 2) (f₂ := 0) (q₁ := 0) (q₂ := 1) r L hL top h M ambient v hv χ φ hφ hb P u j
  have Q₁ := nativeUVC3TopFullSourceSplitProduct_pair
    (f₁ := 0) (f₂ := 2) (q₁ := 1) (q₂ := 0) r L hL top h M ambient v hv χ φ hφ hb P u j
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

/-- With two surviving sources and no fermions, each factor must carry
one unmarked source, because the one-mark scalar vanishes. The sum
over the two ordered label splits is the projected product with
factor `4`, after the two-source factorial is divided out. -/
theorem nativeUVC3TopTwoSourceLabeledProduct_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 2 → Bool) (φ : Fin 2 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ] GeneratorSpace d)
    (j : Fin 0 ⊕ Fin 2) :
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let a := Fin.natAdd (r+2) (1 : Fin 3)
    let b := Fin.natAdd (r+2) (2 : Fin 3)
    let K := nativeUVMarkedLabeledCumulant (r := r) L hL ambient (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) v χ φ P
    let prod := nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r L hL top h M v χ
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
  have hzeroIntegral : R (∫ _ : T × T, (0 : Algebra d)) = 0 := by
    exact (congrArg R (MeasureTheory.integral_zero (μ := (volume : Measure (T × T)))
      (G := Algebra d))).trans (map_zero R)
  let D (J : Finset (Fin 2)) (C : Finset (Fin r)) :=
    ∫ z : T × T, v (z.1-z.2) •
      (K (insert a (referenceUV_bareLabelSubset C J)) z *
        K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z)
  let D' (J : Finset (Fin 2)) (C : Finset (Fin r)) :=
    ∫ z : T × T, v (z.1-z.2) •
      (E (K (insert a (referenceUV_bareLabelSubset C J)) z) *
        E (K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z))
  let A {q : ℕ} (t : Fin q ↪ Fin 2) (k : ℕ) (ω : Bool) :=
    nativeUVC3TopOneMarkedCumulant (r := k) L hL top h M ambient v (χ ∘ t) (φ ∘ t) P ω
  have hA {q : ℕ} (t : Fin q ↪ Fin 2) (k : ℕ) (ω : Bool) : Continuous (A t k ω) :=
    nativeUVC3TopOneMarkedCumulant_continuous L hL top h M ambient v (χ ∘ t) (φ ∘ t) P ω
  have hzero k ω z : E (A t₀ k ω z) = 0 := by
    apply referenceUV_exteriorComponent_zero_of_scalarZero
    have hχ : χ ∘ t₀ = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
    have hf : φ ∘ t₀ = (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) := funext fun i => Fin.elim0 i
    unfold A
    rw [hχ, hf]
    exact nativeUVC3TopMarkedOneSource_scalar_eq_zero_on k L hL top h M ambient hh hambient v hv hev P ω z
  have hP {q₁ q₂ : ℕ} (J : Finset (Fin 2)) (C : Finset (Fin r))
      (s : Fin q₁ ↪ Fin 2) (t : Fin q₂ ↪ Fin 2)
      (hs : Finset.univ.map s = J) (ht : Finset.univ.map t = V J) :
      R (D J C) = R (D' J C) := by
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C J)) z = A s C.card true z.1 :=
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P C J s hs true z
    have hm (z : T × T) :
        K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z = A t (U C).card false z.2 :=
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P (U C) (V J) t ht false z
    unfold D D'
    simp_rw [hp, hm]
    exact referenceUV_integral_scalarProduct_eq v hv _ _ (hA s _ _) (hA t _ _)
  have h₀ (C : Finset (Fin r)) : R (D ∅ C) = 0 := by
    rw [hP ∅ C t₀ t₂ ht₀ ht₂']
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C ∅)) z = A t₀ C.card true z.1 :=
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P C ∅ t₀ ht₀ true z
    unfold D'
    simp only [hp, hzero, zero_mul, smul_zero, hzeroIntegral]
  have h₂ (C : Finset (Fin r)) : R (D Finset.univ C) = 0 := by
    rw [hP Finset.univ C t₂ t₀ ht₂ ht₀']
    have hm (z : T × T) : K (insert b (referenceUV_bareLabelSubset (U C) (V Finset.univ))) z =
        A t₀ (U C).card false z.2 :=
      nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P
        (U C) (V Finset.univ) t₀ ht₀' false z
    unfold D'
    simp only [hm, hzero, mul_zero, smul_zero, hzeroIntegral]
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
    nativeUVC3TopMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
      (r := r) (f₁ := 0) (f₂ := 0) L hL top h M ambient v hv hev χ φ hφ hh hambient hb
      {t.symm 0} (left t) (right t) (hs t) (ht t) ∅ P
  have hprod := nativeUVC3TopFullSourceSplitProduct_pair
    (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r L hL top h M ambient v hv χ φ hφ hb P ∅ j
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

end TiltedIsing.Impl.Reference
