-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialWindowCompensator
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMatrixAbsorption
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionDenominator
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # The black zero-jet rows of the finite-section receiving resolvent

On a finite section the black receiving map is the resolvent `M = (1 + C Jᵀ)⁻¹`, where `C` is the
unabsorbed covariance matrix and `Jᵀ = R L` factors through the onsite black zero-jet slots. The
push-through identity `L M = D⁻¹ L`, with `D = 1 + L C R` block diagonal over the flavours, shows that
the black zero-jet rows of `M` have entries `(D f)⁻¹` on the black zero-jet columns and vanish on every
other column. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Lozenge
open scoped Matrix

/-- The push-through identity for `1 + N P` and `1 + P N`. -/
theorem uv_pushThrough {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (P : Matrix A I ℂ) (N : Matrix I A ℂ) (hD : (1 + P * N).det ≠ 0) :
    (1 + N * P).det ≠ 0 ∧ P * (1 + N * P)⁻¹ = (1 + P * N)⁻¹ * P := by
  have hdet : (1 + N * P).det = (1 + P * N).det := Matrix.det_one_add_mul_comm N P
  have hX : IsUnit (1 + N * P).det := isUnit_iff_ne_zero.mpr (hdet.trans_ne hD)
  have hu : IsUnit (1 + P * N).det := isUnit_iff_ne_zero.mpr hD
  refine ⟨hdet.trans_ne hD, ?_⟩
  have he : (1 + P * N) * P = P * (1 + N * P) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc
    P * (1 + N * P)⁻¹ = (1 + P * N)⁻¹ * ((1 + P * N) * P) * (1 + N * P)⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    _ = (1 + P * N)⁻¹ * (P * (1 + N * P) * (1 + N * P)⁻¹) := by
        rw [he, Matrix.mul_assoc]
    _ = (1 + P * N)⁻¹ * P := by
        rw [Matrix.mul_nonsing_inv_cancel_right _ _ hX]

/-- The black zero-jet rows of the receiving resolvent on a finite section. The entries on the black
zero-jet columns are the reduced flavour resolvents `(D f)⁻¹` and every other column vanishes. -/
theorem uvSection_blackReceive_entries
    {m : ℕ} (P : PhysicalDispersionSetup) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (C : Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ (x y : V) (f g : Fin 2) (a : JetMultiIndex), f ≠ g →
      C (ix.symm ((jetBlackLabel f,JetMultiIndex.zero),x))
        (ix.symm ((jetWhiteLabel g,a),y)) = 0) :
    let b (x : V × Fin 2) := ix.symm ((jetBlackLabel x.2,JetMultiIndex.zero),x.1)
    let w (x : V × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2,a),x.1)
    let J := vacuumPlanarSpatial_windowCompensator P V ix
    let D (f : Fin 2) : Matrix V V ℂ := 1 + Matrix.of (fun x y =>
      ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P f a *
        C (b (x,f)) (w (y,f) (a.elim JetMultiIndex.zero JetMultiIndex.unit)))
    (∀ f, (D f).det ≠ 0) →
    (∀ x y : V × Fin 2, (1 + C * J.transpose)⁻¹ (b x) (b y) =
      if x.2 = y.2 then (D y.2)⁻¹ x.1 y.1 else 0) ∧
    (∀ (x : V × Fin 2) (u : Fin m), (∀ y, u ≠ b y) → (1 + C * J.transpose)⁻¹ (b x) u = 0) := by
  classical
  intro b w J D hD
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
  have hDet : (1 + L * (C * R) : Matrix (V × Fin 2) (V × Fin 2) ℂ).det ≠ 0 := by
    rw [← Matrix.mul_assoc, hBlock, Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => hD f
  obtain ⟨_, hpt⟩ := uv_pushThrough L (C * R) hDet
  have hM : (1 + C * J.transpose) = 1 + (C * R) * L := by
    rw [hJ, Matrix.mul_assoc]
  have hDinv : (1 + L * (C * R) : Matrix (V × Fin 2) (V × Fin 2) ℂ)⁻¹ =
      Matrix.blockDiagonal (fun f => (D f)⁻¹) := by
    rw [← Matrix.mul_assoc, hBlock]
    exact vacuumPlanarSpatial_blockDiagonal_inv D hD
  have hrow (x : V × Fin 2) (u : Fin m) : (1 + C * J.transpose)⁻¹ (b x) u =
      ∑ y : V × Fin 2, Matrix.blockDiagonal (fun f => (D f)⁻¹) x y * L y u := by
    calc (1 + C * J.transpose)⁻¹ (b x) u = (L * (1 + C * J.transpose)⁻¹) x u := (hL _ x u).symm
      _ = ∑ y : V × Fin 2, Matrix.blockDiagonal (fun f => (D f)⁻¹) x y * L y u := by
        rw [hM, hpt, hDinv]
        rfl
  have hbinj : Function.Injective b := by
    intro x y h
    have h1 := ix.symm.injective h
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg (fun z : Fin 4 => z.val) h3
    have hf : x.2 = y.2 := by
      simp only [jetBlackLabel] at h4
      exact Fin.ext (by omega)
    have hv : x.1 = y.1 := congrArg Prod.snd h1
    exact Prod.ext hv hf
  refine ⟨fun x y => ?_, fun x u hu => ?_⟩
  · rw [hrow, Finset.sum_eq_single y]
    · rcases x with ⟨x₁, x₂⟩
      rcases y with ⟨y₁, y₂⟩
      by_cases h : x₂ = y₂
      · subst h
        simp [L, Matrix.blockDiagonal_apply]
      · simp [L, Matrix.blockDiagonal_apply, h]
    · intro z _ hz
      have : b y ≠ b z := fun h => hz (hbinj h).symm
      simp [L, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hrow]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [L, hu y]

end TiltedIsing.Impl.RG.Packet3

