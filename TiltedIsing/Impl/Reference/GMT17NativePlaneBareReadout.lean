-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneLocalization
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import all TiltedIsing.Impl.Reference.GMT17NativeFixedPlacementLimit
import Mathlib.Tactic

/-! # The first readout on the native plane

Equation (6.50) is checked directly on the rooted plaquette. Each
row permutation has one placement after anchoring the first field.
The accepted finite-regulator determinant uses the same corner
matrix and ordered Majorana convention.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

private abbrev Placement := Position × Position × Position

private def placementWord (x : Placement) : Fin 4 → Position :=
  ![0, x.1, x.2.1, x.2.2]

private def plaquettePlacement (τ : Equiv.Perm (Fin 4)) : Placement :=
  (plaquetteOffset (τ 1) - plaquetteOffset (τ 0),
    plaquetteOffset (τ 2) - plaquetteOffset (τ 0),
    plaquetteOffset (τ 3) - plaquetteOffset (τ 0))

private noncomputable def plaquetteEvaluation (i : Fin 4) (x : Placement)
    (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c =>
    let p := plaquetteOffset r - plaquetteOffset i
    if p = placementWord x c then constantSiteVector p (σ c) else 0

private theorem phase_restored_bare_word (i : Fin 4) (x : Placement)
    (σ : Equiv.Perm (Fin 4)) :
    let w := localizedQuarticWord x.1 x.2.1 x.2.2 σ
    planeBareWordKernel (fun j => plaquetteOffset j - plaquetteOffset i) w *
        (∏ j, fermiPhase (w j).2 (w j).1) =
      (24 : ℂ)⁻¹ * (plaquetteEvaluation i x σ).det := by
  classical
  dsimp only
  rw [planeBareWordKernel, Finset.prod_inv_distrib]
  change ((((4 : ℕ).factorial : ℂ)⁻¹ *
      (∏ j, fermiPhase _ _)⁻¹) * (plaquetteEvaluation i x σ).det) * _ = _
  norm_num only [Nat.factorial]
  have hP : (∏ j : Fin 4, fermiPhase (σ j) (placementWord x j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => Complex.exp_ne_zero _)
  change (((1 : ℂ) / 24) * (∏ j : Fin 4, fermiPhase (σ j) (placementWord x j))⁻¹ *
    (plaquetteEvaluation i x σ).det) * (∏ j : Fin 4, fermiPhase (σ j) (placementWord x j)) = _
  field_simp

private theorem plaquettePlacement_iff (i : Fin 4) (x : Placement)
    (τ : Equiv.Perm (Fin 4)) :
    (∀ k, plaquetteOffset (τ k) - plaquetteOffset i = placementWord x k) ↔
      i = τ 0 ∧ x = plaquettePlacement τ := by
  constructor
  · intro h
    have hi : i = τ 0 := (show Function.Injective plaquetteOffset by decide)
      (sub_eq_zero.mp (h 0)).symm
    subst i
    exact ⟨rfl, Prod.ext (h 1).symm (Prod.ext (h 2).symm (h 3).symm)⟩
  · rintro ⟨rfl, rfl⟩ k
    fin_cases k <;> simp [placementWord, plaquettePlacement]

private theorem plaquetteEvaluation_product (i : Fin 4) (x : Placement)
    (τ σ : Equiv.Perm (Fin 4)) :
    (∏ k, plaquetteEvaluation i x σ (τ k) k) =
      if i = τ 0 ∧ x = plaquettePlacement τ then
        ∏ k, constantSiteVector (plaquetteOffset (τ k) - plaquetteOffset (τ 0)) (σ k)
      else 0 := by
  classical
  by_cases h : i = τ 0 ∧ x = plaquettePlacement τ
  · have hp := (plaquettePlacement_iff i x τ).2 h
    rw [ite_eq_left h]
    apply Finset.prod_congr rfl
    intro k _
    rw [plaquetteEvaluation, Matrix.of_apply, ite_eq_left (hp k), h.1]
  · rw [ite_eq_right h]
    obtain ⟨k, hk⟩ := not_forall.mp (fun hp => h ((plaquettePlacement_iff i x τ).1 hp))
    exact Finset.prod_eq_zero (Finset.mem_univ k)
      (by simp [plaquetteEvaluation, hk])

private theorem plaquetteEvaluation_sum (x : Placement) (σ : Equiv.Perm (Fin 4)) :
    (∑ i : Fin 4, (plaquetteEvaluation i x σ).det) =
      ∑ τ : Equiv.Perm (Fin 4), if x = plaquettePlacement τ then
        ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ k, constantSiteVector (plaquetteOffset (τ k) - plaquetteOffset (τ 0)) (σ k)
      else 0 := by
  classical
  simp_rw [Matrix.det_apply', plaquetteEvaluation_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hx : x = plaquettePlacement τ
  · simp [hx, mul_ite]
  · simp [hx]

private theorem shifted_plaquette_phase_product (τ σ : Equiv.Perm (Fin 4)) :
    (∏ k, constantSiteVector (plaquetteOffset (τ k) - plaquetteOffset (τ 0)) (σ k)) =
      ∏ k, constantSiteVector (plaquetteOffset (τ k)) (σ k) := by
  calc
    _ = ∏ k, constantSiteVector (plaquetteOffset (τ k)) (σ k) *
        fermiPhase (σ k) (-plaquetteOffset (τ 0)) := by
      apply Finset.prod_congr rfl
      intro k _
      rw [sub_eq_add_neg]
      simp only [constantSiteVector, fermiPhase_add, mul_assoc]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Fintype.prod_equiv σ _
        (fun k => fermiPhase k (-plaquetteOffset (τ 0))) (fun _ => rfl),
        fermiPhase_product, mul_one]

private theorem plane_plaquette_corner_det :
    (Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j).det = -16 := by
  have h : (Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j) =
      !![1, -Complex.I, Complex.I, 1;
         1, Complex.I, -Complex.I, 1;
         1, -Complex.I, -Complex.I, -1;
         1, Complex.I, Complex.I, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [constantSiteVector, plaquetteOffset, e₁, e₂, fermiPrefactor,
        fermiPhase, fermiPoint, positionCharacter, ← Complex.exp_add,
        Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
    rw [show ((Real.pi : ℂ) + Real.pi) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_two_pi_mul_I]
  rw [h, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Fin.predAbove]
  all_goals ring_nf
  all_goals rw [Complex.I_sq]; norm_num

private theorem shifted_plaquette_signed_sum (τ : Equiv.Perm (Fin 4)) :
    (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ k, constantSiteVector (plaquetteOffset (τ k) - plaquetteOffset (τ 0)) (σ k)) =
      ((Equiv.Perm.sign τ : ℤ) : ℂ) * (-16) := by
  simp_rw [shifted_plaquette_phase_product]
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => constantSiteVector (plaquetteOffset i) j
  calc
    _ = ((M.submatrix τ id).transpose).det := by
      rw [Matrix.det_apply']
      rfl
    _ = _ := by rw [Matrix.det_transpose, Matrix.det_permute, plane_plaquette_corner_det]

private theorem planeBareQuarticTerm_placements (a : ℝ) (x : Placement) :
    planeQuarticTerm (planeBare a) x =
      (2 * plaquetteActivity (bareCoordinate a) * (24 : ℂ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin 4), if x = plaquettePlacement τ then -16 else 0 := by
  classical
  let c := 2 * plaquetteActivity (bareCoordinate a)
  have ht (σ : Equiv.Perm (Fin 4)) :
      (let w := localizedQuarticWord x.1 x.2.1 x.2.2 σ
       ((Equiv.Perm.sign σ : ℤ) : ℂ) * planeBare a 1 w * ∏ i, fermiPhase (w i).2 (w i).1) =
        (c * (24 : ℂ)⁻¹) * (((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∑ i : Fin 4, (plaquetteEvaluation i x σ).det) := by
    dsimp only
    rw [planeBare, planeBareQuarticKernel]
    have hroot : (localizedQuarticWord x.1 x.2.1 x.2.2 σ 0).1 = 0 := rfl
    have hoff (i j : Fin 4) : 0 - plaquetteOffset i + plaquetteOffset j =
        plaquetteOffset j - plaquetteOffset i := by abel
    simp_rw [hroot, hoff]
    change ((Equiv.Perm.sign σ : ℤ) : ℂ) * (c * ∑ i : Fin 4, _) * _ = _
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    have hphase (i : Fin 4) := phase_restored_bare_word i x σ
    dsimp only at hphase
    simp_rw [hphase]
    rw [← Finset.mul_sum]
    ring
  unfold planeQuarticTerm
  simp_rw [ht]
  rw [← Finset.mul_sum]
  apply congrArg (fun y : ℂ => c * (24 : ℂ)⁻¹ * y)
  simp_rw [plaquetteEvaluation_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases hx : x = plaquettePlacement τ
  · simp only [hx, ite_true]
    have hsign : (((Equiv.Perm.sign τ : ℤ) : ℂ)) ^ 2 = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    calc
      _ = ((Equiv.Perm.sign τ : ℤ) : ℂ) * (∑ σ : Equiv.Perm (Fin 4),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k, constantSiteVector (plaquetteOffset (τ k) - plaquetteOffset (τ 0)) (σ k)) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = _ := by rw [shifted_plaquette_signed_sum, ← mul_assoc, ← pow_two, hsign, one_mul]
  · simp [hx]

/-- The signed ordered plane sum, including all permutations and the
two plaquette orientations, has exactly the value in (6.50). -/
theorem planeBare_hasSum_ell (a : ℝ) :
    HasSum (planeQuarticTerm (planeBare a)) (bareCoordinate a : ℂ) := by
  classical
  let F (τ : Equiv.Perm (Fin 4)) (x : Placement) : ℂ :=
    if x = plaquettePlacement τ then -16 else 0
  have hτ (τ : Equiv.Perm (Fin 4)) : HasSum (F τ) (-16 : ℂ) :=
    hasSum_ite_eq _ _
  have hsum : HasSum (fun x => ∑ τ, F τ x)
      (∑ _ : Equiv.Perm (Fin 4), (-16 : ℂ)) := hasSum_sum fun τ _ => hτ τ
  have h := hsum.mul_left (2 * plaquetteActivity (bareCoordinate a) * (24 : ℂ)⁻¹)
  convert h.congr_fun (planeBareQuarticTerm_placements a) using 1
  simp [plaquetteActivity, Fintype.card_perm]
  ring

theorem planeEll_bare (a : ℝ) : planeEll (planeBare a) = (bareCoordinate a : ℂ) :=
  (planeBare_hasSum_ell a).tsum_eq

theorem planeReadoutsSummable_bare (a : ℝ) : PlaneReadoutsSummable (planeBare a) := by
  refine ⟨(planeBare_hasSum_ell a).summable, fun γ => ⟨?_, ?_, ?_⟩⟩
  · exact summable_zero.congr (fun r => (planeRootedQuadratic_bare a γ r).symm)
  · exact summable_zero.congr (fun r => by simp [planeSineTerm])
  · exact summable_zero.congr (fun r => by simp [planeSineTerm])

theorem planePrepared_bare (a : ℝ) : planePrepared (planeBare a) = planeBare a := by
  funext m w
  have hA (γ : Fin 4) : planeKineticA (planeBare a) γ = 0 := by
    simp [planeKineticA, planeSineTerm]
  have hB (γ : Fin 4) : planeKineticB (planeBare a) γ = 0 := by
    simp [planeKineticB, planeSineTerm]
  cases m with
  | zero => simp [planePrepared, planeKineticKernel, hA, hB]
  | succ m => simp [planePrepared]

end TiltedIsing.Impl.Reference.GMT17Native
