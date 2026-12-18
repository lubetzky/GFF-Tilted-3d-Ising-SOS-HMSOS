-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCarrier
public import TiltedIsing.Impl.RG.JetKernelNorm
import Mathlib.Tactic

/-!
# Alternating projection in the full weighted lattice norm

 Both jet words and relative positions are
reindexed. Moving the pinned leg uses a lattice translation; it does
not require symmetry of the ordered input or introduce a degree factor.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Permuting occurrences and restoring the norm's first anchor is a
bijection on the full label/relative-position carrier. -/
@[expose] def jetKernelOneStepAnchoredPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ((Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) ≃
      ((Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) where
  toFun u := (u.1 ∘ π, ⟨fun i => u.2.val (π i) - u.2.val (π 0), sub_self _⟩)
  invFun u := (u.1 ∘ π.symm,
    ⟨fun i => u.2.val (π.symm i) - u.2.val (π.symm 0), sub_self _⟩)
  left_inv u := by
    apply Prod.ext
    · funext i; simp
    · apply Subtype.ext
      funext i
      simp [u.2.property]
  right_inv u := by
    apply Prod.ext
    · funext i; simp
    · apply Subtype.ext
      funext i
      simp [u.2.property]

/-- The actual diameter weight is independent of the occurrence order. -/
theorem jetKernelOneStep_weight_perm {n : ℕ} (κ s : ℝ)
    (x : Fin n → ℤ × ℤ) (π : Equiv.Perm (Fin n)) :
    jetPositionWeight κ s (x ∘ π) = jetPositionWeight κ s x := by
  have hd : jetPositionDiameter (x ∘ π) = jetPositionDiameter x := by
    apply le_antisymm (jetPositionDiameter_comap_le x π)
    have h := jetPositionDiameter_comap_le (x ∘ π) π.symm
    simpa only [Function.comp_def, π.apply_symm_apply] using h
  simp only [jetPositionWeight, hd]

/-- The actual diameter weight is unchanged by restoring any pinned leg. -/
theorem jetKernelOneStep_weight_sub {n : ℕ} (κ s : ℝ)
    (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ) :
    jetPositionWeight κ s (fun i => x i - z) = jetPositionWeight κ s x := by
  simp only [sub_eq_add_neg, jetPositionWeight, jetPositionDiameter_translate]

/-- Full sector mass of an ordered kernel, prior to antisymmetrization.
It includes every derivative label and relative lattice position. -/
@[expose] noncomputable def jetKernelOneStepOrderedMass {n : ℕ}
    (F : (Fin (n + 1) → JetLeg) → (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (κ s : ℝ) : ENNReal :=
  ∑' u : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n,
    ENNReal.ofReal (‖F u.1 u.2.val‖ *
      (s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val))

/-- `hF` is modulus translation invariance of the
ordered signed kernel; `π` is any occurrence permutation. The full
weighted mass is exactly unchanged, even when it is infinite. -/
theorem jetKernelOneStep_orderedMass_perm {n : ℕ}
    (F : (Fin (n + 1) → JetLeg) → (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (hF : ∀ a x z, ‖F a (fun i => x i + z)‖ = ‖F a x‖)
    (κ s : ℝ) (π : Equiv.Perm (Fin (n + 1))) :
    jetKernelOneStepOrderedMass (fun a x => F (a ∘ π) (x ∘ π)) κ s =
      jetKernelOneStepOrderedMass F κ s := by
  unfold jetKernelOneStepOrderedMass
  conv_rhs => rw [← (jetKernelOneStepAnchoredPerm π).tsum_eq]
  apply tsum_congr
  intro u
  have ho : jetWordOrder (u.1 ∘ π) = jetWordOrder u.1 :=
    Equiv.sum_comp π (fun i => (u.1 i).2.order)
  have hn := hF (u.1 ∘ π) (u.2.val ∘ π) (-u.2.val (π 0))
  have hw : jetPositionWeight κ s (fun i => u.2.val (π i) - u.2.val (π 0)) =
      jetPositionWeight κ s u.2.val := by
    rw [jetKernelOneStep_weight_sub]
    exact jetKernelOneStep_weight_perm κ s u.2.val π
  change ENNReal.ofReal (‖F (u.1 ∘ π) (u.2.val ∘ π)‖ * _) =
    ENNReal.ofReal (‖F (u.1 ∘ π) (fun i => u.2.val (π i) - u.2.val (π 0))‖ * _)
  dsimp only [jetKernelOneStepAnchoredPerm, Equiv.coe_fn_mk]
  rw [ho, hw]
  simpa only [sub_eq_add_neg, Function.comp_apply] using congrArg
    (fun t => ENNReal.ofReal (t *
      (s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val))) hn.symm

/-- The alternating projection is an average of actual ordered
coefficients. The permutation signs have modulus one. -/
theorem jetKernelOneStep_alternating_pointwise {n : ℕ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ‖jetKernelOneStepAlternating F a x‖ ≤
      (n.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin n), ‖F (a ∘ π) (x ∘ π)‖ := by
  unfold jetKernelOneStepAlternating
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_sum_le _ _).trans_eq
  apply Finset.sum_congr rfl
  intro π _
  rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]

/-- Normalized antisymmetrization costs exactly one
in the full weighted norm. `hF` follows from the shell and input carrier
laws; `s≥0` makes the jet weights nonnegative. No finiteness premise or
output norm bound is supplied. This is the concrete signed-to-ordered
mass bridge, retaining all occurrence permutations. -/
theorem jetKernelOneStep_alternating_mass_le {n : ℕ}
    (F : (Fin (n + 1) → JetLeg) → (Fin (n + 1) → ℤ × ℤ) → ℂ)
    (hF : ∀ a x z, ‖F a (fun i => x i + z)‖ = ‖F a x‖)
    (κ s : ℝ) (hs : 0 ≤ s) :
    jetKernelOneStepOrderedMass (jetKernelOneStepAlternating F) κ s ≤
      jetKernelOneStepOrderedMass F κ s := by
  have hp (u : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :
      ENNReal.ofReal (‖jetKernelOneStepAlternating F u.1 u.2.val‖ *
        (s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val)) ≤
      (Nat.factorial (n + 1) : ENNReal)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)),
          ENNReal.ofReal (‖F (u.1 ∘ π) (u.2.val ∘ π)‖ *
            (s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val)) := by
    have hw : 0 ≤ s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val :=
      mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le
    apply (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (jetKernelOneStep_alternating_pointwise F u.1 u.2.val) hw)).trans_eq
    rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
    intro π _
    exact mul_nonneg (norm_nonneg _) hw
  apply (ENNReal.tsum_le_tsum hp).trans_eq
  rw [ENNReal.tsum_mul_left]
  have hex : (∑' u : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n,
      ∑ π : Equiv.Perm (Fin (n + 1)),
        ENNReal.ofReal (‖F (u.1 ∘ π) (u.2.val ∘ π)‖ *
          (s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val))) =
      ∑ π : Equiv.Perm (Fin (n + 1)),
        jetKernelOneStepOrderedMass (fun a x => F (a ∘ π) (x ∘ π)) κ s := by
    simpa only [jetKernelOneStepOrderedMass, tsum_fintype] using
      (ENNReal.tsum_comm (f := fun
        (u : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n)
        (π : Equiv.Perm (Fin (n + 1))) =>
        ENNReal.ofReal (‖F (u.1 ∘ π) (u.2.val ∘ π)‖ *
          (s ^ jetWordOrder u.1 * jetPositionWeight κ s u.2.val))))
  rw [hex]
  simp_rw [jetKernelOneStep_orderedMass_perm F hF]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

end TiltedIsing.Impl.RG
