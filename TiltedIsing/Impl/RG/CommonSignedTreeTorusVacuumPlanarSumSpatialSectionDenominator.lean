-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowCompensator
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMatrixAbsorption
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # The full colour and derivative matrix has the reduced site denominator -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Lozenge
open scoped Matrix

private theorem vacuumPlanarSpatial_blockDiagonal_inv
    {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    (D : F → Matrix I I ℂ) (hD : ∀ f, (D f).det ≠ 0) :
    (Matrix.blockDiagonal D)⁻¹ = Matrix.blockDiagonal (fun f => (D f)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.blockDiagonal_mul]
  have hi : (fun f => (D f)⁻¹ * D f) = (1 : F → Matrix I I ℂ) :=
    funext fun f => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hD f))
  rw [hi, Matrix.blockDiagonal_one]

private theorem vacuumPlanarSpatial_single_eq_insert_select {m : ℕ}
    (i k u v : Fin m) (q : ℂ) :
    Matrix.single i k q v u = (if u = k then q else 0) * (if v = i then 1 else 0) := by
  rw [Matrix.single_apply]
  by_cases hv : v = i
  · subst v
    by_cases hu : u = k
    · subst u
      simp
    · have hu' : k ≠ u := Ne.symm hu
      simp [hu, hu']
  · have hv' : i ≠ v := Ne.symm hv
    simp [hv, hv']

/-- When the unabsorbed covariance preserves flavour, the full mixed-jet
absorption equals the reduced resolvent on every undifferentiated pair.
The matrices are expressed in one fixed section enumeration. -/
theorem vacuumPlanarSpatial_sectionDenominator_absorbed
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (C : Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ (x y : V) (f g : Fin 2) (a : JetMultiIndex), f ≠ g →
      C (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x))
        (ix.symm ((jetWhiteLabel g,a),y)) = 0) :
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let w (x : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2,a),x.1)
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let A := 1 + J.transpose * C
    let D (f : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P f a *
        C (b (x,f)) (w (y,f) (a.elim JetMultiIndex.zero JetMultiIndex.unit)))
    (∀ f, (D f).det ≠ 0) →
    A.det ≠ 0 ∧ ∀ (x y : V × Fin 2),
      (C * A⁻¹) (b x) (w y JetMultiIndex.zero) =
        if x.2 = y.2 then
          ((D y.2)⁻¹ *ᵥ fun z : V => C (b (z,y.2)) (w y JetMultiIndex.zero)) x.1
        else 0 := by
  classical
  intro b w J A D hD
  let L : Matrix (V × Fin 2) (Fin m) ℂ := fun x u => if u = b x then 1 else 0
  let R : Matrix (Fin m) (V × Fin 2) ℂ := fun u x => ∑ a : Option (Fin 2),
    if u = w x (a.elim JetMultiIndex.zero JetMultiIndex.unit) then
      lastMode_compensatingJetCoefficient P x.2 a else 0
  have hL (H : Matrix (Fin m) (Fin m) ℂ) (x : V × Fin 2) (u : Fin m) :
      (L * H) x u = H (b x) u := by
    change (∑ i, L x i * H i u) = _
    simp [L, ite_mul]
  have hR (H : Matrix (V × Fin 2) (Fin m) ℂ) (x y : V × Fin 2) :
      (H * R) x y = ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P y.2 a *
        H x (w y (a.elim JetMultiIndex.zero JetMultiIndex.unit)) := by
    change (∑ i, H x i * R i y) = _
    simp only [R, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
  have hJ : J.transpose = R * L := by
    ext u v
    rw [Matrix.transpose_apply]
    change (vacuumPlanarSpatial_windowCompensator P V ix) v u = ∑ x, R u x * L x v
    simp only [vacuumPlanarSpatial_windowCompensator, Matrix.sum_apply, R, L, Finset.sum_mul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro a _
    exact vacuumPlanarSpatial_single_eq_insert_select (b (x,f))
      (w (x,f) (a.elim JetMultiIndex.zero JetMultiIndex.unit)) u v
      (lastMode_compensatingJetCoefficient P f a)
  have hBlock : (1 + (L * C) * R : Matrix (V × Fin 2) (V × Fin 2) ℂ) =
      Matrix.blockDiagonal D := by
    ext ⟨x,f⟩ ⟨y,g⟩
    rw [Matrix.add_apply, hR]
    simp only [hL, Matrix.blockDiagonal_apply]
    by_cases hfg : f = g
    · subst g
      simp [D, Matrix.one_apply, Matrix.of_apply]
    · have hxy : (x,f) ≠ (y,g) := fun h => hfg (congrArg Prod.snd h)
      have hz (a : JetMultiIndex) : C (b (x,f)) (w (y,g) a) = 0 := hC x y f g a hfg
      simp [hfg, hxy, hz]
  have hDet : (1 + (L * C) * R : Matrix (V × Fin 2) (V × Fin 2) ℂ).det ≠ 0 := by
    rw [hBlock, Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => hD f
  have hF := vacuumPlanarMatrixAbsorption_factored C L R hDet
  have hA : A = 1 + (R * L) * C := congrArg (fun M => 1 + M * C) hJ
  refine ⟨(congrArg Matrix.det hA).trans_ne (hF.1.trans_ne hDet), fun x y => ?_⟩
  rw [hA, ← hL (C * _) x _, hF.2, hBlock, vacuumPlanarSpatial_blockDiagonal_inv D hD]
  rcases x with ⟨x,f⟩
  rcases y with ⟨y,g⟩
  simp only [Matrix.mul_apply, hL, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  by_cases hfg : f = g
  · subst g
    rw [if_pos rfl]
    simp [Matrix.mulVec, dotProduct, ite_mul]
  · rw [if_neg hfg]
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : f = i
    · subst i
      rw [hC _ _ _ _ _ hfg, mul_zero]
    · simp [hi]

end TiltedIsing.Impl.RG.Packet3

