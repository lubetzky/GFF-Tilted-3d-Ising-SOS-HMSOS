-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationPartitionMoments
import Mathlib.Tactic

/-! # Independent blocks with external Grassmann coefficients

See the proof of Theorem 5.10 [`thm:truncated_expectation_bound`]. The external algebra is retained in the actual graded
product. Moving it past an integrated word contributes its fermionic sign;
that sign disappears only after Gaussian colour balance is used.
-/

public section

open Classical
open scoped TensorProduct

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Extend the actual covariance functional to the joint integrated/external
exterior algebra. Singular replica covariances are permitted. -/
@[expose] noncomputable def externalCovarianceFunctional {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) : GaussianExternalAlgebra n d →ₗ[ℂ] Algebra d :=
  (TensorProduct.lid ℂ (Algebra d)).toLinearMap.comp
    ((TensorProduct.map (gaussianCovarianceFunctional C)
      (LinearMap.id : Algebra d →ₗ[ℂ] Algebra d)).comp
      ((GradedTensorProduct.of ℂ (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace n))
        (fun i : ℕ => ⋀[ℂ]^i (GeneratorSpace d))).symm.toLinearMap.comp
          (ExteriorAlgebra.prodEquivTensor ℂ (GeneratorSpace n)
            (GeneratorSpace d)).toLinearMap))

theorem externalCovarianceFunctional_separated {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (F : Algebra n) (A : Algebra d) :
    externalCovarianceFunctional C
      (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) A) =
      gaussianCovarianceFunctional C F • A := by
  rw [← ExteriorAlgebra.prodEquivTensor_symm_tmul]
  simp [externalCovarianceFunctional]

/-- This extension agrees on the entire joint algebra with the original
normalized Berezin expectation at an invertible covariance. -/
theorem externalCovarianceFunctional_eq {n d : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) :
    externalCovarianceFunctional (d := d) K⁻¹.transpose =
      externalGaussianExpectation K hK := by
  unfold externalCovarianceFunctional externalGaussianExpectation
  rw [gaussianCovarianceFunctional_eq_gaussianExpectation K hK]

/-- A separated word in the actual joint exterior algebra, with independent
black and white counts and an arbitrary external homogeneous word. -/
@[expose] noncomputable def gaussianExternalWord {n d r s t : ℕ}
    (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d) :
    GaussianExternalAlgebra n d :=
  ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
      (gaussianColourWord b w) *
    ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
      (ExteriorAlgebra.ιMulti ℂ t e)

theorem externalCovarianceFunctional_word {n d r s t : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d) :
    externalCovarianceFunctional C (gaussianExternalWord b w e) =
      gaussianCovarianceFunctional C (gaussianColourWord b w) •
        ExteriorAlgebra.ιMulti ℂ t e :=
  externalCovarianceFunctional_separated C _ _

/-- The precise sign for moving an external word past an integrated word. -/
theorem gaussianExternalWord_mul {n d r s t u v a : ℕ}
    (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d)
    (b' : Fin u → Fin n) (w' : Fin v → Fin n) (e' : Fin a → GeneratorSpace d) :
    gaussianExternalWord b w e * gaussianExternalWord b' w' e' =
      ((-1 : ℤˣ) ^ ((u + v) * t)) •
        (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))
          (gaussianColourWord b w * gaussianColourWord b' w') *
        ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))
          (ExteriorAlgebra.ιMulti ℂ t e * ExteriorAlgebra.ιMulti ℂ a e')) := by
  have hc := ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm ℂ
    (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d) ∘ e)
    (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d) ∘
      Fin.append (blackVector ∘ b') (whiteVector ∘ w'))
  have hw : gaussianColourWord b' w' =
      ExteriorAlgebra.ιMulti ℂ (u + v)
        (Fin.append (blackVector ∘ b') (whiteVector ∘ w')) :=
    ExteriorAlgebra.ιMulti_mul_ιMulti _ _
  unfold gaussianExternalWord
  rw [map_mul, map_mul]
  rw [hw, ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti,
    ExteriorAlgebra.map_apply_ιMulti]
  rw [mul_assoc, ← mul_assoc (ExteriorAlgebra.ιMulti ℂ t _)
    (ExteriorAlgebra.ιMulti ℂ (u + v) _) (ExteriorAlgebra.ιMulti ℂ a _),
    hc, smul_mul_assoc, mul_smul_comm]
  simp only [mul_assoc]

/-- Independent integrated blocks factor with their actual external
coefficients. Odd integrated words are allowed: Gaussian balance, rather
than a commutation assumption on the external coefficients, removes the
interchange sign. -/
theorem externalCovarianceFunctional_words_independent {n d r s t u v a : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin r → Fin n) (w : Fin s → Fin n) (e : Fin t → GeneratorSpace d)
    (b' : Fin u → Fin n) (w' : Fin v → Fin n) (e' : Fin a → GeneratorSpace d)
    (hcross : ∀ i j, C (b i) (w' j) = 0)
    (hcross' : ∀ i j, C (b' i) (w j) = 0) :
    externalCovarianceFunctional C
      (gaussianExternalWord b w e * gaussianExternalWord b' w' e') =
      externalCovarianceFunctional C (gaussianExternalWord b w e) *
        externalCovarianceFunctional C (gaussianExternalWord b' w' e') := by
  rw [gaussianExternalWord_mul]
  simp only [Units.smul_def, map_zsmul]
  rw [externalCovarianceFunctional_separated,
    gaussianCovarianceFunctional_colourWords_independent C b w b' w' hcross hcross',
    externalCovarianceFunctional_word, externalCovarianceFunctional_word]
  by_cases huv : u = v
  · subst v
    have hs : (-1 : ℤˣ) ^ ((u + u) * t) = 1 := by
      apply Units.ext
      change (-1 : ℤ) ^ ((u + u) * t) = 1
      exact (Even.mul_right (show Even (u + u) from ⟨u, rfl⟩) t).neg_one_pow
    rw [hs]
    simp only [Units.val_one, one_zsmul, smul_mul_smul]
  · rw [gaussianCovarianceFunctional_unbalanced C b' w' huv]
    simp

/-- Joint words supported on an integrated occurrence block. External
labels are unrestricted and retain their exterior-algebra multiplication. -/
@[expose] def gaussianExternalWordsOn {n d : ℕ} (S : Set (Fin n)) :
    Set (GaussianExternalAlgebra n d) :=
  {F | ∃ (r s t : ℕ) (b : Fin r → Fin n) (w : Fin s → Fin n)
    (e : Fin t → GeneratorSpace d),
    (∀ i, b i ∈ S) ∧ (∀ j, w j ∈ S) ∧ F = gaussianExternalWord b w e}

theorem gaussianExternalWordsOn_mono {n d : ℕ} {S T : Set (Fin n)} (h : S ⊆ T) :
    gaussianExternalWordsOn (d := d) S ⊆ gaussianExternalWordsOn T := by
  rintro F ⟨r, s, t, b, w, e, hb, hw, rfl⟩
  exact ⟨r, s, t, b, w, e, fun i => h (hb i), fun j => h (hw j), rfl⟩

theorem gaussianExternalWordsOn_one {n d : ℕ} (S : Set (Fin n)) :
    (1 : GaussianExternalAlgebra n d) ∈ Submodule.span ℂ (gaussianExternalWordsOn S) := by
  have h := Submodule.subset_span (R := ℂ) (s := gaussianExternalWordsOn (d := d) S)
    ⟨0, 0, 0, Fin.elim0, Fin.elim0, Fin.elim0,
      (fun i => i.elim0), (fun i => i.elim0), rfl⟩
  simpa [gaussianExternalWord, gaussianColourWord] using h

/-- The supported joint carrier is closed under actual exterior products. -/
theorem gaussianExternalWordsOn_mul {n d : ℕ} (S : Set (Fin n))
    {F G : GaussianExternalAlgebra n d}
    (hF : F ∈ Submodule.span ℂ (gaussianExternalWordsOn S))
    (hG : G ∈ Submodule.span ℂ (gaussianExternalWordsOn S)) :
    F * G ∈ Submodule.span ℂ (gaussianExternalWordsOn S) := by
  induction hF, hG using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨r, s, t, b, w, e, hb, hw, rfl⟩ := hx
    obtain ⟨u, v, a, b', w', e', hb', hw', rfl⟩ := hy
    rw [gaussianExternalWord_mul, gaussianColourWord_mul]
    simp only [Units.smul_def, map_zsmul, smul_mul_assoc]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    apply Submodule.subset_span
    refine ⟨r + u, s + v, t + a, Fin.append b b', Fin.append w w',
      Fin.append e e', ?_, ?_, rfl⟩
    · intro i
      exact Fin.addCases (fun j => by simpa using hb j)
        (fun j => by simpa using hb' j) i
    · intro i
      exact Fin.addCases (fun j => by simpa using hw j)
        (fun j => by simpa using hw' j) i
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simpa only [add_mul] using Submodule.add_mem _ hx hy
  | add_right x y z _ _ _ hx hy => simpa only [mul_add] using Submodule.add_mem _ hx hy
  | smul_left c x y _ _ h => simpa only [smul_mul_assoc] using Submodule.smul_mem _ c h
  | smul_right c x y _ _ h => simpa only [mul_smul_comm] using Submodule.smul_mem _ c h

/-- Actual external-valued multiplicativity for arbitrary supported block
insertions, including odd and unbalanced integrated subwords. -/
theorem externalCovarianceFunctional_supported_mul {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (S T : Set (Fin n))
    (hcross : ∀ i ∈ S, ∀ j ∈ T, C i j = 0 ∧ C j i = 0)
    {F G : GaussianExternalAlgebra n d}
    (hF : F ∈ Submodule.span ℂ (gaussianExternalWordsOn S))
    (hG : G ∈ Submodule.span ℂ (gaussianExternalWordsOn T)) :
    externalCovarianceFunctional C (F * G) =
      externalCovarianceFunctional C F * externalCovarianceFunctional C G := by
  induction hF, hG using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨r, s, t, b, w, e, hb, hw, rfl⟩ := hx
    obtain ⟨u, v, a, b', w', e', hb', hw', rfl⟩ := hy
    exact externalCovarianceFunctional_words_independent C b w e b' w' e'
      (fun i j => (hcross (b i) (hb i) (w' j) (hw' j)).1)
      (fun i j => (hcross (w j) (hw j) (b' i) (hb' i)).2)
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ hx hy => simp only [add_mul, map_add, hx, hy]
  | add_right x y z _ _ _ hx hy => simp only [mul_add, map_add, hx, hy]
  | smul_left c x y _ _ h => simp only [smul_mul_assoc, map_smul, h]
  | smul_right c x y _ _ h => simp only [mul_smul_comm, map_smul, h]

/-- Finite products stay in their actual block exterior algebra. -/
theorem gaussianExternalWordsOn_list_prod {N d : ℕ} {A : Type*}
    (S : Set (Fin N)) (X : A → GaussianExternalAlgebra N d) (l : List A)
    (hX : ∀ i ∈ l, X i ∈ Submodule.span ℂ (gaussianExternalWordsOn S)) :
    (l.map X).prod ∈ Submodule.span ℂ (gaussianExternalWordsOn S) := by
  induction l with
  | nil => simpa using gaussianExternalWordsOn_one S
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact gaussianExternalWordsOn_mul S (hX i (by simp))
      (ih (fun j hj => hX j (by simp [hj])))

/-- Arbitrary independent-block families factor for the actual normalized
Berezin functional. The list ordering is retained, so this assertion does
not silently commute odd external coefficients or replace a cumulant by a
replica projection. -/
theorem externalCovarianceFunctional_independent_family {N d : ℕ} {A : Type*}
    (C : Matrix (Fin N) (Fin N) ℂ) (S : A → Set (Fin N))
    (X : A → GaussianExternalAlgebra N d) (l : List A)
    (hX : ∀ i ∈ l, X i ∈ Submodule.span ℂ (gaussianExternalWordsOn (S i)))
    (hcross : l.Pairwise (fun i j =>
      ∀ a ∈ S i, ∀ b ∈ S j, C a b = 0 ∧ C b a = 0)) :
    externalCovarianceFunctional C (l.map X).prod =
      (l.map fun i => externalCovarianceFunctional C (X i)).prod := by
  induction l with
  | nil =>
    have h := externalCovarianceFunctional_separated (d := d) C
      (1 : Algebra N) 1
    have h1 := gaussianCovarianceFunctional_pairWord C
      (Fin.elim0 : Fin 0 → Fin N) Fin.elim0
    simp only [List.ofFn_zero, List.prod_nil, Matrix.det_isEmpty] at h1
    simpa only [List.map_nil, List.prod_nil, map_one, one_mul, h1, one_smul] using h
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.mp hcross
    have htail : (l.map X).prod ∈ Submodule.span ℂ
        (gaussianExternalWordsOn {a | ∃ j ∈ l, a ∈ S j}) := by
      apply gaussianExternalWordsOn_list_prod
      intro j hj
      apply Submodule.span_mono (gaussianExternalWordsOn_mono (S := S j) _) (hX j (by simp [hj]))
      intro a ha
      exact ⟨j, hj, ha⟩
    simp only [List.map_cons, List.prod_cons]
    rw [externalCovarianceFunctional_supported_mul C (S i) _ (by
      rintro a ha b ⟨j, hj, hb⟩
      exact hi j hj a ha b hb) (hX i (by simp)) htail]
    rw [ih (fun j hj => hX j (by simp [hj])) hl]


end TiltedIsing.Impl.RG
