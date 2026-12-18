-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionReceiveInverse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetDiagonal
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # The black zero-jet rows of the receiving resolvent on an arbitrary finite site set

The proof of `uvSection_blackReceive_entries` for a finite section carries over verbatim to any finite
site set `S`: if the compensator is the onsite sum `J = ∑ₓ ∑_f ∑_a coef f a · E[(black f, 0, x),
(white f, a, x)]` and the covariance `C` has no cross-flavour entries between black zero-jet rows and
white columns, then the black zero-jet rows of `(1 + C Jᵀ)⁻¹` are `(D f)⁻¹` on the black zero-jet
columns and vanish elsewhere, where `D f = 1 + [∑ₐ coef f a · C (b x f) (w y f a)]`. This is applied
below to the quotient section of the torus. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Lozenge
open scoped Matrix

private theorem uvGeneric_single_eq_insert_select {m : ℕ} (i k u v : Fin m) (q : ℂ) :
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

private theorem uvGeneric_blockDiagonal_inv
    {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    (D : F → Matrix I I ℂ) (hD : ∀ f, (D f).det ≠ 0) :
    (Matrix.blockDiagonal D)⁻¹ = Matrix.blockDiagonal (fun f => (D f)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.blockDiagonal_mul]
  have hi : (fun f => (D f)⁻¹ * D f) = (1 : F → Matrix I I ℂ) :=
    funext fun f => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hD f))
  rw [hi, Matrix.blockDiagonal_one]

/-- The black zero-jet rows of the receiving resolvent on an arbitrary finite site set `S`. -/
theorem uvBlackReceive_entries_generic
    {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ} (coef : Fin 2 → Option (Fin 2) → ℂ)
    (ix : Fin m ≃ JetLeg × S) (C J : Matrix (Fin m) (Fin m) ℂ)
    (hJ : J = ∑ f : Fin 2, ∑ a : Option (Fin 2), ∑ x : S,
      Matrix.single (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
        (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x)) (coef f a))
    (hC : ∀ (x y : S) (f g : Fin 2) (a : JetMultiIndex), f ≠ g →
      C (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
        (ix.symm ((jetWhiteLabel g, a), y)) = 0)
    (D : Fin 2 → Matrix S S ℂ)
    (hD : ∀ f, D f = 1 + Matrix.of (fun x y =>
      ∑ a : Option (Fin 2), coef f a *
        C (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x))
          (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))))
    (hdet : ∀ f, (D f).det ≠ 0) :
    (∀ x y : S × Fin 2,
      (1 + C * J.transpose)⁻¹ (ix.symm ((jetBlackLabel x.2, JetMultiIndex.zero), x.1))
        (ix.symm ((jetBlackLabel y.2, JetMultiIndex.zero), y.1)) =
        if x.2 = y.2 then (D y.2)⁻¹ x.1 y.1 else 0) ∧
    (∀ (x : S × Fin 2) (u : Fin m),
      (∀ y : S × Fin 2, u ≠ ix.symm ((jetBlackLabel y.2, JetMultiIndex.zero), y.1)) →
      (1 + C * J.transpose)⁻¹ (ix.symm ((jetBlackLabel x.2, JetMultiIndex.zero), x.1)) u = 0) := by
  classical
  let b (x : S × Fin 2) := ix.symm ((jetBlackLabel x.2, JetMultiIndex.zero), x.1)
  let w (x : S × Fin 2) (a : JetMultiIndex) := ix.symm ((jetWhiteLabel x.2, a), x.1)
  let L : Matrix (S × Fin 2) (Fin m) ℂ := fun x u => if u = b x then 1 else 0
  let R : Matrix (Fin m) (S × Fin 2) ℂ := fun u x => ∑ a : Option (Fin 2),
    if u = w x (a.elim JetMultiIndex.zero JetMultiIndex.unit) then coef x.2 a else 0
  have hL (H : Matrix (Fin m) (Fin m) ℂ) (x : S × Fin 2) (u : Fin m) :
      (L * H) x u = H (b x) u := by
    change (∑ i, L x i * H i u) = _
    simp [L, ite_mul]
  have hR (H : Matrix (S × Fin 2) (Fin m) ℂ) (x y : S × Fin 2) :
      (H * R) x y = ∑ a : Option (Fin 2), coef y.2 a *
        H x (w y (a.elim JetMultiIndex.zero JetMultiIndex.unit)) := by
    change (∑ i, H x i * R i y) = _
    simp only [R, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
  have hJT : J.transpose = R * L := by
    ext u v
    rw [Matrix.transpose_apply, hJ, Matrix.mul_apply]
    simp only [Matrix.sum_apply, R, L, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    rw [uvGeneric_single_eq_insert_select]
  have hBlock : (1 + (L * C) * R : Matrix (S × Fin 2) (S × Fin 2) ℂ) =
      Matrix.blockDiagonal D := by
    ext ⟨x, f⟩ ⟨y, g⟩
    rw [Matrix.add_apply, hR]
    simp only [hL, Matrix.blockDiagonal_apply]
    by_cases hfg : f = g
    · subst g
      simp [hD f, Matrix.one_apply, Matrix.of_apply, b, w]
    · have hxy : (x, f) ≠ (y, g) := fun h => hfg (congrArg Prod.snd h)
      have hz (a : JetMultiIndex) : C (b (x, f)) (w (y, g) a) = 0 := hC x y f g a hfg
      simp [hfg, hxy, hz]
  have hDet : (1 + L * (C * R) : Matrix (S × Fin 2) (S × Fin 2) ℂ).det ≠ 0 := by
    rw [← Matrix.mul_assoc, hBlock, Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => hdet f
  obtain ⟨_, hpt⟩ := uv_pushThrough L (C * R) hDet
  have hM : (1 + C * J.transpose) = 1 + (C * R) * L := by
    rw [hJT, Matrix.mul_assoc]
  have hDinv : (1 + L * (C * R) : Matrix (S × Fin 2) (S × Fin 2) ℂ)⁻¹ =
      Matrix.blockDiagonal (fun f => (D f)⁻¹) := by
    rw [← Matrix.mul_assoc, hBlock]
    exact uvGeneric_blockDiagonal_inv D hdet
  have hrow (x : S × Fin 2) (u : Fin m) : (1 + C * J.transpose)⁻¹ (b x) u =
      ∑ y : S × Fin 2, Matrix.blockDiagonal (fun f => (D f)⁻¹) x y * L y u := by
    calc (1 + C * J.transpose)⁻¹ (b x) u = (L * (1 + C * J.transpose)⁻¹) x u := (hL _ x u).symm
      _ = ∑ y : S × Fin 2, Matrix.blockDiagonal (fun f => (D f)⁻¹) x y * L y u := by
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
  · change (1 + C * J.transpose)⁻¹ (b x) (b y) = _
    rw [hrow, Finset.sum_eq_single y]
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
  · change (1 + C * J.transpose)⁻¹ (b x) u = 0
    rw [hrow]
    refine Finset.sum_eq_zero fun y _ => ?_
    have hy : L y u = 0 := by
      simp only [L]
      exact ite_eq_right_iff.mpr (fun h => absurd h (hu y))
    rw [hy, mul_zero]

end TiltedIsing.Impl.RG.Packet3

