-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionGenericReceive
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # The white receivers on an arbitrary finite site set

With `A = 1 + Jᵀ C`, `Jᵀ = R L`, and the block denominator `Dblk = 1 + L C R = blockDiagonal D`, one has
`A⁻¹ = 1 - R Dblk⁻¹ L C`. Hence the column of `A⁻¹` at a slot `u` (the receiving map of a white emitter
at `u`) has entries `δ(v,u) - coef f a · ∑_y (D f)⁻¹ x y · C (b (y,f)) u` at the white compensating
slots `v = (white f, a, x)` with `a ∈ {zero} ∪ {unit i}`, and `δ(v,u)` at every other slot. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer Lozenge
open scoped Matrix

theorem uvJetElim_injective : Function.Injective
    (fun a : Option (Fin 2) => a.elim JetMultiIndex.zero JetMultiIndex.unit) := by
  intro a₁ a₂ h
  rcases a₁ with _ | i <;> rcases a₂ with _ | j
  · rfl
  · exfalso
    have := congrArg (fun m : JetMultiIndex => m.val j) h
    fin_cases j <;> simp [JetMultiIndex.unit, JetMultiIndex.zero] at this
  · exfalso
    have := congrArg (fun m : JetMultiIndex => m.val i) h
    fin_cases i <;> simp [JetMultiIndex.unit, JetMultiIndex.zero] at this
  · have := congrArg (fun m : JetMultiIndex => m.val i) h
    simp only [Option.elim_some] at this
    have hij : i = j := by
      by_contra hne
      simp [JetMultiIndex.unit, hne] at this
    rw [hij]

theorem uvWhiteLabel_injective : Function.Injective jetWhiteLabel := by
  intro a b h
  have := congrArg Fin.val h
  simp only [jetWhiteLabel] at this
  exact Fin.ext (by omega)

private theorem uvWhite_single_eq_insert_select {m : ℕ} (i k u v : Fin m) (q : ℂ) :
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

private theorem uvWhite_blockDiagonal_inv
    {I F : Type*} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]
    (D : F → Matrix I I ℂ) (hD : ∀ f, (D f).det ≠ 0) :
    (Matrix.blockDiagonal D)⁻¹ = Matrix.blockDiagonal (fun f => (D f)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.blockDiagonal_mul]
  have hi : (fun f => (D f)⁻¹ * D f) = (1 : F → Matrix I I ℂ) :=
    funext fun f => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hD f))
  rw [hi, Matrix.blockDiagonal_one]

/-- The columns of the white receiving resolvent `(1 + Jᵀ C)⁻¹` on an arbitrary finite site set. -/
theorem uvWhiteReceive_entries_generic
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
    (∀ (u : Fin m) (x : S) (f : Fin 2) (a : Option (Fin 2)),
      (1 + J.transpose * C)⁻¹
        (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x)) u =
      (if ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x) = u
        then 1 else 0) -
      coef f a * ∑ y : S, (D f)⁻¹ x y * C (ix.symm ((jetBlackLabel f, JetMultiIndex.zero), y)) u) ∧
    (∀ (u v : Fin m),
      (∀ (x : S) (f : Fin 2) (a : Option (Fin 2)),
        v ≠ ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x)) →
      (1 + J.transpose * C)⁻¹ v u = if v = u then 1 else 0) := by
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
    rw [uvWhite_single_eq_insert_select]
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
  have hDblkDet : (Matrix.blockDiagonal D).det ≠ 0 := by
    rw [Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.mpr fun f _ => hdet f
  have hDinv : (Matrix.blockDiagonal D)⁻¹ = Matrix.blockDiagonal (fun f => (D f)⁻¹) :=
    uvWhite_blockDiagonal_inv D hdet
  have hDD : (1 + L * C * R : Matrix (S × Fin 2) (S × Fin 2) ℂ) *
      Matrix.blockDiagonal (fun f => (D f)⁻¹) = 1 := by
    rw [hBlock, ← hDinv]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDblkDet)
  have hX : (1 + J.transpose * C)⁻¹ =
      1 - R * (Matrix.blockDiagonal (fun f => (D f)⁻¹) * (L * C)) := by
    apply Matrix.inv_eq_right_inv
    rw [hJT]
    have h1 : (1 + R * L * C) * (R * (Matrix.blockDiagonal (fun f => (D f)⁻¹) * (L * C))) =
        R * ((1 + L * C * R) * Matrix.blockDiagonal (fun f => (D f)⁻¹)) * (L * C) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
        Matrix.mul_assoc]
    rw [hDD, Matrix.mul_one] at h1
    rw [Matrix.mul_sub, Matrix.mul_one, h1]
    simp only [Matrix.mul_assoc]
    abel
  have hrow (x : S × Fin 2) (u : Fin m) :
      (Matrix.blockDiagonal (fun f => (D f)⁻¹) * (L * C)) x u =
        ∑ y : S, (D x.2)⁻¹ x.1 y * C (b (y, x.2)) u := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type_right, Finset.sum_eq_single x.2]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [hL, Matrix.blockDiagonal_apply]
      simp
    · intro g _ hg
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [Matrix.blockDiagonal_apply]
      simp [Ne.symm hg]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwinj (x y : S × Fin 2) (a a' : JetMultiIndex) (h : w x a = w y a') : x = y ∧ a = a' := by
    have h1 := ix.symm.injective h
    have h2 : (jetWhiteLabel x.2, a) = (jetWhiteLabel y.2, a') := congrArg Prod.fst h1
    have h3 : jetWhiteLabel x.2 = jetWhiteLabel y.2 := congrArg Prod.fst h2
    have h4 := uvWhiteLabel_injective h3
    exact ⟨Prod.ext (congrArg Prod.snd h1) h4, congrArg Prod.snd h2⟩
  refine ⟨fun u x f a => ?_, fun u v hv => ?_⟩
  · rw [hX, Matrix.sub_apply, Matrix.mul_apply]
    have hRv (z : S × Fin 2) :
        R (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), x)) z =
        if z = (x, f) then coef f a else 0 := by
      change R (w (x, f) (a.elim JetMultiIndex.zero JetMultiIndex.unit)) z = _
      simp only [R]
      by_cases hz : z = (x, f)
      · subst hz
        rw [Finset.sum_eq_single a]
        · simp
        · intro a' _ ha'
          have : w (x, f) (a.elim JetMultiIndex.zero JetMultiIndex.unit) ≠
              w (x, f) (a'.elim JetMultiIndex.zero JetMultiIndex.unit) := fun h =>
            ha' (uvJetElim_injective (hwinj _ _ _ _ h).2).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hz, ite_false]
        refine Finset.sum_eq_zero fun a' _ => ?_
        have : w (x, f) (a.elim JetMultiIndex.zero JetMultiIndex.unit) ≠
            w z (a'.elim JetMultiIndex.zero JetMultiIndex.unit) := fun h =>
          hz (hwinj _ _ _ _ h).1.symm
        simp [this]
    simp only [hRv, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hrow,
      Matrix.one_apply]
    rfl
  · rw [hX, Matrix.sub_apply, Matrix.mul_apply]
    have hRv (z : S × Fin 2) : R v z = 0 := by
      refine Finset.sum_eq_zero fun a' _ => ?_
      have : v ≠ w z (a'.elim JetMultiIndex.zero JetMultiIndex.unit) := hv z.1 z.2 a'
      simp [this]
    simp [hRv, Matrix.one_apply]

end TiltedIsing.Impl.RG.Packet3

