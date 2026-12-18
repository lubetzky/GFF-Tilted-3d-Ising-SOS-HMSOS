-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalAbsorption
public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalBlocks
import TiltedIsing.Impl.RG.TruncatedExpectationExternalPartition

/-! # Absorption on products of independent diagonal mode insertions -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- Multiply each surviving black and white generator by the coefficient of its mode. -/
@[expose] noncomputable def physicalTorusFieldDiagonalScaling {n : ℕ}
    (d : Fin n → ℂ) : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n :=
  firstStepGaussianLinearGeneratorMap
    (fun i j => if i = j then d i else 0) (fun i j => if i = j then d i else 0)

private theorem physicalTorusFieldDiagonalScaling_black {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    physicalTorusFieldDiagonalScaling d (blackVector i) = d i • blackVector i := by
  rw [physicalTorusFieldDiagonalScaling, firstStepGaussianLinearGeneratorMap_black]
  simp [ite_smul]

private theorem physicalTorusFieldDiagonalScaling_white {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    physicalTorusFieldDiagonalScaling d (whiteVector i) = d i • whiteVector i := by
  rw [physicalTorusFieldDiagonalScaling, firstStepGaussianLinearGeneratorMap_white]
  simp [ite_smul]

private theorem shellMoment_diagonalScaling_onMode {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (i : Fin n)
    {X : Algebra n} (hX : X ∈ Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n)))) :
    finiteVolumeShellMoment C LinearMap.id (physicalTorusFieldDiagonalScaling d) X =
      finiteVolumeShellMoment C LinearMap.id (d i • LinearMap.id) X := by
  unfold finiteVolumeShellMoment
  congr 1
  induction hX using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨r,s,b,w,hb,hw,rfl⟩ := hF
    simp only [gaussianColourWord,map_mul,ExteriorAlgebra.map_apply_ιMulti]
    congr 1
    · congr 1
      funext j
      have hbj := Set.mem_singleton_iff.mp (hb j)
      simp only [Function.comp_apply,hbj,LinearMap.prod_apply,Function.prod,
        physicalTorusFieldDiagonalScaling_black,LinearMap.smul_apply,LinearMap.id_apply]
    · congr 1
      funext j
      have hwj := Set.mem_singleton_iff.mp (hw j)
      simp only [Function.comp_apply,hwj,LinearMap.prod_apply,Function.prod,
        physicalTorusFieldDiagonalScaling_white,LinearMap.smul_apply,LinearMap.id_apply]
  | zero => simp
  | add F G _ _ hf hg => simp only [map_add,hf,hg]
  | smul c F _ hf => simp only [map_smul,hf]

private theorem diagonalModeFactor_mem {n : ℕ} (a : ℂ) (i : Fin n) :
    (1 + a • pair i i) ∈ Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n))) := by
  apply Submodule.add_mem _ (gaussianColourWordsOn_one _)
  apply Submodule.smul_mem
  change ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i) ∈ _
  exact gaussianColourWordsOn_mul _
    (blackGenerator_mem_siteWords _ (Set.mem_singleton i))
    (whiteGenerator_mem_siteWords _ (Set.mem_singleton i))

private theorem diagonalModeFactor_commutes {n : ℕ} (a : ℂ) (i : Fin n) (X : Algebra n) :
    Commute (1 + a • pair i i) X :=
  (Commute.one_left X).add_left ((pair_commute i i X).smul_left a)

private theorem diagonalModeFactors_prod_mul {n : ℕ} (a : Fin n → ℂ)
    (X : Fin n → Algebra n) (modes : List (Fin n)) :
    (modes.map (fun i => (1 + a i • pair i i) * X i)).prod =
      (modes.map (fun i => 1 + a i • pair i i)).prod * (modes.map X).prod := by
  induction modes with
  | nil => simp
  | cons i modes ih =>
    let J := fun j => 1 + a j • pair j j
    have hc : Commute (X i) (modes.map J).prod := by
      apply Commute.list_prod_right
      intro F hF
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hF
      exact (diagonalModeFactor_commutes (a j) j (X i)).symm
    simp only [List.map_cons,List.prod_cons,ih]
    change (J i * X i) * ((modes.map J).prod * (modes.map X).prod) =
      (J i * (modes.map J).prod) * (X i * (modes.map X).prod)
    calc
      _ = J i * ((X i * (modes.map J).prod) * (modes.map X).prod) := by simp only [mul_assoc]
      _ = J i * (((modes.map J).prod * X i) * (modes.map X).prod) := by rw [hc.eq]
      _ = _ := by simp only [mul_assoc]

private theorem modeScalarFactors_prod {n : ℕ} (d : Fin n → ℂ)
    (X : Fin n → Algebra n) (modes : List (Fin n)) :
    (modes.map (fun i => d i • X i)).prod = (modes.map d).prod • (modes.map X).prod := by
  induction modes with
  | nil => simp
  | cons i modes ih =>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,smul_smul,
      mul_comm ((modes.map d).prod) (d i)]

private theorem diagonalBilinearExp_eq_modeFactors {n : ℕ} (a : Fin n → ℂ) :
    bilinearExp n (Matrix.diagonal a) =
      ((List.finRange n).map (fun i => 1 + a i • pair i i)).prod := by
  rw [bilinearExp_eq_prod_rows, ← List.ofFn_id, List.map_ofFn, Function.comp_id]
  simp [rowForm_eq_sum,Matrix.diagonal_apply]

/-- Absorb the compensating diagonal jet on a product of independent
mode insertions in canonical mode order. Odd blocks preserve their
relative order. The residual quadratic acts on the surviving algebra. -/
theorem physicalTorusField_shellMoment_diagonalModeProduct_absorb {n : ℕ}
    (g a : Fin n → ℂ) (hden : ∀ i, 1 + g i * a i ≠ 0)
    (X : Fin n → Algebra n)
    (hX : ∀ i, X i ∈ Submodule.span ℂ (gaussianColourWordsOn ({i} : Set (Fin n)))) :
    let den i := 1 + g i * a i
    let P := physicalTorusFieldDiagonalScaling fun i => (den i)⁻¹
    let Z := ((List.finRange n).map X).prod
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id LinearMap.id
      (Z * bilinearExp n (Matrix.diagonal a)) =
      (∏ i, den i) • (bilinearExp n (Matrix.diagonal fun i => a i / den i) *
        finiteVolumeShellMoment (Matrix.diagonal fun i => g i / den i) LinearMap.id P Z) := by
  intro den P Z
  let modes := List.finRange n
  let C := Matrix.diagonal g
  let Cp := Matrix.diagonal fun i => g i / den i
  let J (i : Fin n) : Algebra n := 1 + a i • pair i i
  let Jp (i : Fin n) : Algebra n := 1 + (a i / den i) • pair i i
  let Y i := finiteVolumeShellMoment Cp LinearMap.id P (X i)
  have hlocal (i : Fin n) :
      finiteVolumeShellMoment C LinearMap.id LinearMap.id (X i * J i) =
        den i • (Jp i * Y i) := by
    have h := physicalTorusField_shellMoment_diagonalMode_absorb g (a i) i (hden i) (X i) (hX i)
    let Cpi := Matrix.diagonal fun j => g j / (1 + g j * a i)
    let Pi := (den i)⁻¹ • (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n)
    change finiteVolumeShellMoment C LinearMap.id LinearMap.id (X i * J i) =
      den i • (Jp i * finiteVolumeShellMoment Cpi LinearMap.id Pi (X i)) at h
    have hc : finiteVolumeShellMoment Cpi LinearMap.id Pi (X i) =
        finiteVolumeShellMoment Cp LinearMap.id Pi (X i) := by
      unfold finiteVolumeShellMoment
      apply externalCovarianceFunctional_eq_of_supported Cpi Cp ({i} : Set (Fin n))
      · intro u hu v hv
        have hu' := Set.mem_singleton_iff.mp hu
        have hv' := Set.mem_singleton_iff.mp hv
        subst u
        subst v
        rfl
      · exact shellMoment_map_mem_siteSupport _ _ (hX i)
    rw [h,hc,← shellMoment_diagonalScaling_onMode Cp (fun j => (den j)⁻¹) i (hX i)]
  have hmode : modes.Nodup := List.nodup_finRange n
  rw [diagonalBilinearExp_eq_modeFactors,diagonalBilinearExp_eq_modeFactors]
  change finiteVolumeShellMoment C LinearMap.id LinearMap.id (Z * (modes.map J).prod) =
    (∏ i, den i) • ((modes.map Jp).prod * finiteVolumeShellMoment Cp LinearMap.id P Z)
  have hj : Commute (modes.map J).prod Z := by
    apply Commute.list_prod_left
    intro F hF
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hF
    exact diagonalModeFactor_commutes (a i) i Z
  have hJX (i : Fin n) : J i * X i = X i * J i :=
    (diagonalModeFactor_commutes (a i) i (X i)).eq
  unfold Z
  rw [← show Commute (modes.map J).prod (modes.map X).prod from hj |>.eq,
    ← diagonalModeFactors_prod_mul a X modes]
  rw [physicalTorusField_shellMoment_diagonal_blockProduct g _ modes hmode _
    (fun i _ => gaussianColourWordsOn_mul _ (diagonalModeFactor_mem (a i) i) (hX i)),
    physicalTorusField_shellMoment_diagonal_blockProduct (fun i => g i / den i) P modes hmode X
      (fun i _ => hX i)]
  change (modes.map (fun i => finiteVolumeShellMoment C LinearMap.id LinearMap.id
    (J i * X i))).prod = (∏ i, den i) • ((modes.map Jp).prod * (modes.map Y).prod)
  simp only [hJX,hlocal,modeScalarFactors_prod]
  rw [diagonalModeFactors_prod_mul (fun i => a i / den i) Y modes]
  have hfactor : (modes.map den).prod = ∏ i, den i := by
    simp only [modes, ← List.ofFn_id, List.map_ofFn, Function.comp_id, List.prod_ofFn]
  rw [hfactor]

end TiltedIsing.Impl.RG.Packet3

