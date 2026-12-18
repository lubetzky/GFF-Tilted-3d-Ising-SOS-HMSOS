-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeWickDeterminant
public import TiltedIsing.Impl.RG.TruncatedExpectationExternalSupport
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic

/-! # Exterior representation of the determinant Wick functional

The charged Gaussian used by the connected tree bound is the exterior
Wick map with the skew extension of its black-white covariance,
followed by the external projection. The identity also holds for a
singular covariance and retains the whole external algebra.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Restrict a charged generator vector to the first (d) coordinates. -/
@[expose] def blackCoordinates (d : ℕ) : GeneratorSpace d →ₗ[ℂ] (Fin d → ℂ) :=
  LinearMap.pi fun i => LinearMap.proj (i.castLE (by omega))

/-- Restrict a charged generator vector to the final (d) coordinates. -/
@[expose] def whiteCoordinates (d : ℕ) : GeneratorSpace d →ₗ[ℂ] (Fin d → ℂ) :=
  LinearMap.pi fun i => LinearMap.proj ⟨d + i.val, by have := i.isLt; omega⟩

private theorem blackCoordinates_black {d : ℕ} (i : Fin d) :
    blackCoordinates d (blackVector i) = Pi.single i 1 := by
  ext j
  simp [blackCoordinates, blackVector, Pi.single_apply, Fin.ext_iff]

private theorem blackCoordinates_white {d : ℕ} (i : Fin d) :
    blackCoordinates d (whiteVector i) = 0 := by
  ext j
  have hij : ¬d + i.val = j.val := by omega
  simp [blackCoordinates, whiteVector, Fin.ext_iff, hij]

private theorem whiteCoordinates_black {d : ℕ} (i : Fin d) :
    whiteCoordinates d (blackVector i) = 0 := by
  ext j
  have hij : ¬i.val = d + j.val := by omega
  simp [whiteCoordinates, blackVector, Fin.ext_iff, hij]

private theorem whiteCoordinates_white {d : ℕ} (i : Fin d) :
    whiteCoordinates d (whiteVector i) = Pi.single i 1 := by
  ext j
  simp [whiteCoordinates, whiteVector, Pi.single_apply, Fin.ext_iff]

/-- Skew extension of the charged matrix, with the displayed order
black, then white. -/
@[expose] noncomputable def chargedPairing {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.BilinForm ℂ (GeneratorSpace d) :=
  let cross := (Matrix.toBilin' C).compl₁₂ (blackCoordinates d) (whiteCoordinates d)
  cross - LinearMap.BilinForm.flipHom cross

theorem chargedPairing_apply {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (x y : GeneratorSpace d) :
    chargedPairing C x y =
      Matrix.toBilin' C (blackCoordinates d x) (whiteCoordinates d y) -
        Matrix.toBilin' C (blackCoordinates d y) (whiteCoordinates d x) := by
  simp only [chargedPairing, LinearMap.sub_apply, LinearMap.BilinForm.flip_apply,
    LinearMap.compl₁₂_apply]

theorem chargedPairing_self {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (x : GeneratorSpace d) :
    chargedPairing C x x = 0 := by rw [chargedPairing_apply, sub_self]

theorem chargedPairing_black_black {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    chargedPairing C (blackVector i) (blackVector j) = 0 := by
  simp [chargedPairing_apply, whiteCoordinates_black]

theorem chargedPairing_white_white {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    chargedPairing C (whiteVector i) (whiteVector j) = 0 := by
  simp [chargedPairing_apply, blackCoordinates_white]

theorem chargedPairing_black_white {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    chargedPairing C (blackVector i) (whiteVector j) = C i j := by
  simp [chargedPairing_apply, blackCoordinates_black, whiteCoordinates_white,
    blackCoordinates_white, Matrix.toBilin'_single]

theorem chargedPairing_white_black {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    chargedPairing C (whiteVector j) (blackVector i) = -C i j := by
  simp [chargedPairing_apply, blackCoordinates_black, whiteCoordinates_white,
    blackCoordinates_white, Matrix.toBilin'_single]

/-- The contracted scalar on the charged exterior algebra is exactly
the determinant Gaussian expectation used in the BBF formula. -/
theorem gaussianCovarianceFunctional_eq_exteriorWick {d : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (U : Algebra d) :
    gaussianCovarianceFunctional C U =
      ExteriorAlgebra.algebraMapInv (exteriorWick (chargedPairing C) (chargedPairing_self C) U) := by
  have he :
      gaussianCovarianceFunctional C =
        (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ).toLinearMap.comp
          (exteriorWick (chargedPairing C) (chargedPairing_self C)) := by
    apply LinearMap.ext_on (gaussianColourWords_span d)
    rintro _ ⟨⟨r, s, b, w⟩, rfl⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    by_cases h : r = s
    · subst s
      rw [gaussianCovarianceFunctional_colourWord, gaussianColourWord,
        scalarWick_grouped_det _ (chargedPairing_self C) (blackVector ∘ b) (whiteVector ∘ w)
          (fun i j => chargedPairing_black_black C (b i) (b j))]
      congr 2
      ext i j
      rw [Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, Function.comp_apply,
        chargedPairing_black_white]
    · rw [gaussianCovarianceFunctional_unbalanced C b w h, gaussianColourWord,
        scalarWick_grouped_unbalanced _ (chargedPairing_self C) (blackVector ∘ b) (whiteVector ∘ w)
          (fun i j => chargedPairing_black_black C (b i) (b j))
          (fun i j => chargedPairing_white_white C (w i) (w j)) h]
  exact LinearMap.congr_fun he U

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

private theorem contractLeft_map_eq_zero (F : N →ₗ[ℂ] M) (d : Module.Dual ℂ M)
    (hF : ∀ x, d (F x) = 0) (A : ExteriorAlgebra ℂ N) :
    CliffordAlgebra.contractLeft (Q := 0) d (ExteriorAlgebra.map F A) = 0 := by
  induction A using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes, CliffordAlgebra.contractLeft_algebraMap]
  | add U V hU hV => simp only [map_add, hU, hV, add_zero]
  | ι_mul U x hU =>
    rw [map_mul, ExteriorAlgebra.map_apply_ι, CliffordAlgebra.contractLeft_ι_mul, hF, hU,
      zero_smul, mul_zero, sub_zero]

private theorem contractLeft_mul_of_contractLeft_eq_zero
    (d : Module.Dual ℂ M) (U A : ExteriorAlgebra ℂ M)
    (hA : CliffordAlgebra.contractLeft (Q := 0) d A = 0) :
    CliffordAlgebra.contractLeft (Q := 0) d (U * A) =
      CliffordAlgebra.contractLeft (Q := 0) d U * A := by
  induction U using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap_mul, hA, CliffordAlgebra.contractLeft_algebraMap,
      mul_zero, zero_mul]
  | add U V hU hV => simp only [add_mul, map_add, hU, hV]
  | ι_mul U x hU =>
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι_mul, hU,
      sub_mul, smul_mul_assoc, mul_assoc]

private theorem exteriorWick_map_eq_map_of_pairing_zero
    (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    (F : N →ₗ[ℂ] M) (hF : ∀ x y, B (F x) (F y) = 0) (A : ExteriorAlgebra ℂ N) :
    exteriorWick B hB (ExteriorAlgebra.map F A) = ExteriorAlgebra.map F A := by
  induction A using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, exteriorWick_one]
  | add U V hU hV => simp only [map_add, hU, hV]
  | ι_mul U x hU =>
    rw [map_mul, ExteriorAlgebra.map_apply_ι, exteriorWick_ι_mul, hU,
      contractLeft_map_eq_zero F (B (F x)) (hF x) U, add_zero]

/-- Spectator fields on the right factor out with no reordering.
Their column in the pairing vanishes. -/
theorem exteriorWick_mul_map_of_pairing_zero (B : LinearMap.BilinForm ℂ M)
    (hB : ∀ x, B x x = 0) (F : N →ₗ[ℂ] M) (hF : ∀ x y, B x (F y) = 0)
    (U : ExteriorAlgebra ℂ M) (A : ExteriorAlgebra ℂ N) :
    exteriorWick B hB (U * ExteriorAlgebra.map F A) =
      exteriorWick B hB U * ExteriorAlgebra.map F A := by
  induction U using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      exteriorWick_one, exteriorWick_map_eq_map_of_pairing_zero B hB F
        (fun x y => hF (F x) y)]
  | add U V hU hV => simp only [add_mul, map_add, hU, hV]
  | ι_mul U x hU =>
    rw [mul_assoc, exteriorWick_ι_mul, exteriorWick_ι_mul, hU, add_mul, mul_assoc,
      contractLeft_mul_of_contractLeft_eq_zero _ _ _
        (contractLeft_map_eq_zero F (B x) (hF x) A)]

/-- The pair form on the integrated block, with independent external generators. -/
@[expose] noncomputable def chargedJointPairing {d e : ℕ} (C : Matrix (Fin d) (Fin d) ℂ) :
    LinearMap.BilinForm ℂ (GeneratorSpace d × GeneratorSpace e) :=
  (chargedPairing C).compl₁₂ (LinearMap.fst ℂ _ _) (LinearMap.fst ℂ _ _)

theorem chargedJointPairing_self {d e : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (x : GeneratorSpace d × GeneratorSpace e) : chargedJointPairing C x x = 0 :=
  chargedPairing_self C x.1

private theorem exterior_map_snd_inl {d e : ℕ} (U : Algebra d) :
    ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace d) (GeneratorSpace e))
      (ExteriorAlgebra.map (LinearMap.inl ℂ _ _) U) =
      algebraMap ℂ (Algebra e) (ExteriorAlgebra.algebraMapInv U) := by
  induction U using CliffordAlgebra.left_induction with
  | algebraMap r => simp [AlgHom.commutes]
  | add U V hU hV => simp [hU, hV, map_add]
  | ι_mul U x hU =>
    simp [ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.map_apply_ι, map_mul]

private theorem exterior_map_snd_inr {d e : ℕ} (A : Algebra e) :
    ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace d) (GeneratorSpace e))
      (ExteriorAlgebra.map (LinearMap.inr ℂ _ _) A) = A := by
  induction A using CliffordAlgebra.left_induction with
  | algebraMap r => simp [AlgHom.commutes]
  | add U V hU hV => simp [hU, hV, map_add]
  | ι_mul U x hU =>
    simp [hU, ExteriorAlgebra.map_apply_ι, map_mul]

/-- The charged Gaussian expectation with external fields is the
projection of the signed exterior contractions on the integrated block. -/
theorem externalCovarianceFunctional_eq_exteriorWick {d e : ℕ}
    (C : Matrix (Fin d) (Fin d) ℂ) (U : GaussianExternalAlgebra d e) :
    externalCovarianceFunctional C U =
      ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace d) (GeneratorSpace e))
        (exteriorWick (chargedJointPairing C) (chargedJointPairing_self C) U) := by
  let p := ExteriorAlgebra.map (LinearMap.snd ℂ (GeneratorSpace d) (GeneratorSpace e))
  let F := LinearMap.inl ℂ (GeneratorSpace d) (GeneratorSpace e)
  let G := LinearMap.inr ℂ (GeneratorSpace d) (GeneratorSpace e)
  let B := chargedJointPairing (e := e) C
  let hB := chargedJointPairing_self (e := e) C
  have hG : ∀ x y, B x (G y) = 0 := by
    simp [B, G, chargedJointPairing]
  have hF : ∀ x y, B (F x) (F y) = chargedPairing C x y := by
    intro x y
    rfl
  have he : externalCovarianceFunctional (d := e) C =
      p.toLinearMap.comp (exteriorWick B hB) := by
    apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span d e)
    rintro _ ⟨r, s, t, b, w, v, _, _, rfl⟩
    rw [gaussianExternalWord, externalCovarianceFunctional_separated]
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [exteriorWick_mul_map_of_pairing_zero B hB G hG,
      exteriorWick_natural_of_pairing F _ _ (chargedPairing_self C) hB hF]
    change _ = p (ExteriorAlgebra.map F _ * ExteriorAlgebra.map G _)
    rw [map_mul, exterior_map_snd_inl, exterior_map_snd_inr, ← Algebra.smul_def,
      ← gaussianCovarianceFunctional_eq_exteriorWick]
  exact LinearMap.congr_fun he U

end TiltedIsing.Impl.Reference.GMT17Native
