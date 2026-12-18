-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GrassmannGaussianAddition
import Mathlib.Tactic

/-! # Translation invariance of the fast Berezin coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

private noncomputable abbrev fastEmbedding (n d : ℕ) :
    Algebra n →ₐ[ℂ] GaussianExternalAlgebra n d :=
  ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d))

private noncomputable abbrev fieldEmbedding (n d : ℕ) :
    Algebra d →ₐ[ℂ] GaussianExternalAlgebra n d :=
  ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d))

private noncomputable def fastDegreeBelow (n d k : ℕ) :
    Submodule ℂ (GaussianExternalAlgebra n d) :=
  Submodule.span ℂ {x | ∃ (r t : ℕ) (v : Fin r → GeneratorSpace n)
    (w : Fin t → GeneratorSpace d), r < k ∧
      x = fastEmbedding n d (ExteriorAlgebra.ιMulti ℂ r v) *
        fieldEmbedding n d (ExteriorAlgebra.ιMulti ℂ t w)}

private theorem fastDegreeBelow_mono (n d : ℕ) {k l : ℕ} (h : k ≤ l) :
    fastDegreeBelow n d k ≤ fastDegreeBelow n d l := by
  apply Submodule.span_mono
  rintro x ⟨r,t,v,w,hr,rfl⟩
  exact ⟨r,t,v,w,hr.trans_le h,rfl⟩

private theorem fastDegreeBelow_fast_mul {n d k : ℕ}
    (v : GeneratorSpace n) {x : GaussianExternalAlgebra n d}
    (h : x ∈ fastDegreeBelow n d k) :
    fastEmbedding n d (ExteriorAlgebra.ι ℂ v) * x ∈ fastDegreeBelow n d (k+1) := by
  let L := LinearMap.mulLeft ℂ (fastEmbedding n d (ExteriorAlgebra.ι ℂ v))
  refine (show fastDegreeBelow n d k ≤ (fastDegreeBelow n d (k+1)).comap L from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨r,t,u,w,hr,rfl⟩
  change _ * (_ * _) ∈ fastDegreeBelow n d (k+1)
  rw [← mul_assoc, ← map_mul]
  have he : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ιMulti ℂ r u =
      ExteriorAlgebra.ιMulti ℂ (r+1) (Fin.cons v u) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rw [Fin.cons_zero]
    rfl
  rw [he]
  exact Submodule.subset_span ⟨r+1,t,Fin.cons v u,w,Nat.succ_lt_succ hr,rfl⟩

private theorem fastDegreeBelow_field_mul {n d k : ℕ}
    (v : GeneratorSpace d) {x : GaussianExternalAlgebra n d}
    (h : x ∈ fastDegreeBelow n d k) :
    fieldEmbedding n d (ExteriorAlgebra.ι ℂ v) * x ∈ fastDegreeBelow n d k := by
  let L := LinearMap.mulLeft ℂ (fieldEmbedding n d (ExteriorAlgebra.ι ℂ v))
  refine (show fastDegreeBelow n d k ≤ (fastDegreeBelow n d k).comap L from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨r,t,u,w,hr,rfl⟩
  have he : fieldEmbedding n d (ExteriorAlgebra.ι ℂ v) *
      fastEmbedding n d (ExteriorAlgebra.ιMulti ℂ r u) =
      ((-1 : ℤˣ)^r) • (fastEmbedding n d (ExteriorAlgebra.ιMulti ℂ r u) *
        fieldEmbedding n d (ExteriorAlgebra.ι ℂ v)) := by
    simp only [fastEmbedding, fieldEmbedding, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ιMulti]
    exact ExteriorAlgebra.ι_mul_ιMulti_anticomm ℂ _ _
  change _ * (_ * _) ∈ fastDegreeBelow n d k
  rw [← mul_assoc, he, smul_mul_assoc, mul_assoc, ← map_mul]
  have hw : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ιMulti ℂ t w =
      ExteriorAlgebra.ιMulti ℂ (t+1) (Fin.cons v w) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    rw [Fin.cons_zero]
    rfl
  rw [hw, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]
  exact (fastDegreeBelow n d k).smul_mem _
    (Submodule.subset_span ⟨r,t+1,u,Fin.cons v w,hr,rfl⟩)

private theorem fastDegreeBelow_right_field {n d k : ℕ} (A : Algebra d)
    {x : GaussianExternalAlgebra n d} (h : x ∈ fastDegreeBelow n d k) :
    x * fieldEmbedding n d A ∈ fastDegreeBelow n d k := by
  -- The second factor can be handled one exterior coordinate at a time.
  let R := LinearMap.mulRight ℂ (fieldEmbedding n d A)
  refine (show fastDegreeBelow n d k ≤ (fastDegreeBelow n d k).comap R from ?_) h
  apply Submodule.span_le.mpr
  rintro _ ⟨r,t,u,w,hr,rfl⟩
  change (_ * _) * _ ∈ fastDegreeBelow n d k
  rw [mul_assoc, ← map_mul]
  generalize ExteriorAlgebra.ιMulti ℂ t w * A = Y
  let L := (LinearMap.mulLeft ℂ (fastEmbedding n d (ExteriorAlgebra.ιMulti ℂ r u))).comp
    (fieldEmbedding n d).toLinearMap
  have htop : (⊤ : Submodule ℂ (Algebra d)) ≤ (fastDegreeBelow n d k).comap L := by
    rw [← gaussianColourWords_span d]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨u',w',b,c⟩,rfl⟩
    change _ * fieldEmbedding n d (gaussianColourWord b c) ∈ fastDegreeBelow n d k
    rw [gaussianColourWord, ExteriorAlgebra.ιMulti_mul_ιMulti]
    exact Submodule.subset_span ⟨r,u'+w',u,_,hr,rfl⟩
  exact htop (Submodule.mem_top (x := Y))

private theorem shifted_wedge_sub_mem_fastDegreeBelow {n d k : ℕ}
    (S : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (u : Fin k → GeneratorSpace n) :
    ExteriorAlgebra.map (LinearMap.id.prod S) (ExteriorAlgebra.ιMulti ℂ k u) -
      fastEmbedding n d (ExteriorAlgebra.ιMulti ℂ k u) ∈ fastDegreeBelow n d k := by
  induction k with
  | zero => simp
  | succ k ih =>
    let x := u 0
    let U := ExteriorAlgebra.ιMulti ℂ k (Matrix.vecTail u)
    let L := fastEmbedding n d
    let R := fieldEmbedding n d
    let M := ExteriorAlgebra.map (LinearMap.id.prod S)
    let a := L (ExteriorAlgebra.ι ℂ x)
    let b := R (ExteriorAlgebra.ι ℂ (S x))
    have hsplit : M (ExteriorAlgebra.ι ℂ x) = a + b := by
      simp only [M,a,b,L,R,ExteriorAlgebra.map_apply_ι]
      rw [← map_add]
      congr 1
      ext <;> simp
    have hd : M U - L U ∈ fastDegreeBelow n d k := ih (Matrix.vecTail u)
    have hU : L U ∈ fastDegreeBelow n d (k+1) := by
      have h : L U = L U * R (ExteriorAlgebra.ιMulti ℂ 0 Fin.elim0) := by simp
      exact Submodule.subset_span ⟨k,0,Matrix.vecTail u,Fin.elim0,Nat.lt_succ_self _,h⟩
    have h1 : a * (M U - L U) ∈ fastDegreeBelow n d (k+1) :=
      fastDegreeBelow_fast_mul x hd
    have h2 : b * (M U - L U) ∈ fastDegreeBelow n d (k+1) :=
      fastDegreeBelow_mono n d (Nat.le_succ k) (fastDegreeBelow_field_mul (S x) hd)
    have h3 : b * L U ∈ fastDegreeBelow n d (k+1) := fastDegreeBelow_field_mul (S x) hU
    rw [ExteriorAlgebra.ιMulti_succ_apply,map_mul,map_mul]
    change M (ExteriorAlgebra.ι ℂ x) * M U - a * L U ∈ _
    rw [hsplit, show (a+b) * M U - a * L U =
      a * (M U - L U) + b * (M U - L U) + b * L U by noncomm_ring]
    exact (fastDegreeBelow n d (k+1)).add_mem ((fastDegreeBelow n d (k+1)).add_mem h1 h2) h3

private theorem sectionBareBerezin_separated {n d : ℕ} (X : Algebra n) (A : Algebra d) :
    firstStepExternalUnnormalizedGaussian (0 : Matrix (Fin n) (Fin n) ℂ)
      (fastEmbedding n d X * fieldEmbedding n d A) = berezin n X • A := by
  rw [firstStepExternalUnnormalizedGaussian_separated]
  have h : bilinearExp n (0 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    simp only [bilinearExp, bilinearForm, Matrix.zero_apply, zero_smul, Finset.sum_const_zero]
    rw [finiteExp_stable (m := 1) (d := n+1) 0 (by simp) (by omega)]
    simp [finiteExp]
  rw [h,mul_one]

private theorem sectionBareBerezin_eq_zero_of_fastDegreeBelow {n d : ℕ}
    {x : GaussianExternalAlgebra n d} (hx : x ∈ fastDegreeBelow n d (2*n)) :
    firstStepExternalUnnormalizedGaussian (0 : Matrix (Fin n) (Fin n) ℂ) x = 0 := by
  let L := firstStepExternalUnnormalizedGaussian (d := d) (0 : Matrix (Fin n) (Fin n) ℂ)
  refine (show fastDegreeBelow n d (2*n) ≤ L.ker from ?_) hx
  apply Submodule.span_le.mpr
  rintro _ ⟨r,t,v,w,hr,rfl⟩
  change _ ∈ L.ker
  rw [LinearMap.mem_ker]
  change firstStepExternalUnnormalizedGaussian _ _ = _
  rw [sectionBareBerezin_separated, berezin_ιMulti_eq_zero _ (ne_of_lt hr),zero_smul]

/-- A linear translation of the fast generators by external
generators fixes the top fast Berezin coefficient. The external
generators are fixed by the translation. -/
theorem vacuumPlanarSpatial_externalBerezin_shift {n d : ℕ}
    (S : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (Z : GaussianExternalAlgebra n d) :
    let shift := (LinearMap.id.prod S) ∘ₗ LinearMap.fst ℂ (GeneratorSpace n) (GeneratorSpace d) +
      (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) ∘ₗ
        LinearMap.snd ℂ (GeneratorSpace n) (GeneratorSpace d)
    let L := firstStepExternalUnnormalizedGaussian (d := d) (0 : Matrix (Fin n) (Fin n) ℂ)
    L (ExteriorAlgebra.map shift Z) = L Z := by
  intro shift L
  have hFast : shift.comp (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.id.prod S := by
    apply LinearMap.ext
    intro v
    change (v, S v) + (0, (0 : GeneratorSpace d)) = (v, S v)
    exact add_zero _
  have hField : shift.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
      LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d) := by
    apply LinearMap.ext
    intro v
    simp only [shift, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.inr_apply,
      LinearMap.snd_apply, LinearMap.fst_apply, map_zero]
    exact zero_add (0, v)
  have h : L.comp (ExteriorAlgebra.map shift).toLinearMap = L := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
    rintro _ ⟨r,s,t,b,w,e,_,_,rfl⟩
    let u := Fin.append (blackVector ∘ b) (whiteVector ∘ w)
    let X := ExteriorAlgebra.ιMulti ℂ (r+s) u
    let Y := ExteriorAlgebra.ιMulti ℂ t e
    have hx : gaussianColourWord b w = X :=
      ExteriorAlgebra.ιMulti_mul_ιMulti _ _
    change L (ExteriorAlgebra.map shift (fastEmbedding n d (gaussianColourWord b w) *
      fieldEmbedding n d Y)) = L (fastEmbedding n d (gaussianColourWord b w) * fieldEmbedding n d Y)
    rw [hx,map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,hFast,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,hField]
    by_cases hk : r+s ≤ 2*n
    · have hmem := fastDegreeBelow_mono n d hk (shifted_wedge_sub_mem_fastDegreeBelow S u)
      have hz := sectionBareBerezin_eq_zero_of_fastDegreeBelow
        (fastDegreeBelow_right_field Y hmem)
      change L ((ExteriorAlgebra.map (LinearMap.id.prod S) X - fastEmbedding n d X) *
        fieldEmbedding n d Y) = 0 at hz
      rw [sub_mul,map_sub] at hz
      exact sub_eq_zero.mp hz
    · have hz : X = 0 := by
        rw [← hx, gaussianColourWord]
        by_cases hr : r ≤ n
        · have hcard : Fintype.card (Fin n) < Fintype.card (Fin s) := by
            simp only [Fintype.card_fin]
            omega
          obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard
          rw [ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
            (v := whiteVector ∘ w) (fun hinj => hne (hinj (congrArg whiteVector heq))), mul_zero]
        · have hcard : Fintype.card (Fin n) < Fintype.card (Fin r) := by
            simp only [Fintype.card_fin]
            omega
          obtain ⟨i,j,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt b hcard
          rw [ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
            (v := blackVector ∘ b) (fun hinj => hne (hinj (congrArg blackVector heq))), zero_mul]
      simp only [hz,map_zero,zero_mul]
  exact LinearMap.congr_fun h Z

end TiltedIsing.Impl.RG.Packet3

