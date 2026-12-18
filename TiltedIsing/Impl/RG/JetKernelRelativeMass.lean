-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import Mathlib.Tactic

/-!
# Relative mass under exterior projection

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Permuting occurrences changes
the fixed leg of a relative tuple. Re-anchoring is a bijection, and
preserves both the diameter and the total derivative order.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Permute an anchored tuple and move its new first point to zero. -/
@[expose] def jetRelativePermute {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    RGAnchoredPositionTuple n ≃ RGAnchoredPositionTuple n where
  toFun z := ⟨fun i => z.val (π i) - z.val (π 0), sub_self _⟩
  invFun z := ⟨fun i => z.val (π.symm i) - z.val (π.symm 0), sub_self _⟩
  left_inv z := by
    apply Subtype.ext
    funext i
    simp [z.property]
  right_inv z := by
    apply Subtype.ext
    funext i
    simp [z.property]

/-- Changing the fixed occurrence does not change the diameter. -/
theorem jetRelativePermute_diameter {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) (z : RGAnchoredPositionTuple n) :
    jetPositionDiameter (jetRelativePermute π z).val = jetPositionDiameter z.val := by
  have he : (jetRelativePermute π z).val =
      fun i => (z.val ∘ π) i + (-z.val (π 0)) := by
    funext i
    simp [jetRelativePermute, sub_eq_add_neg]
  rw [he, jetPositionDiameter_translate]
  apply le_antisymm
  · exact jetPositionDiameter_comap_le z.val π
  · have hh := jetPositionDiameter_comap_le (z.val ∘ π) π.symm
    simpa [Function.comp_def] using hh

/-- The derivative and spatial weight is invariant under re-anchoring. -/
theorem jetRelativePermute_weight {n : ℕ} (κ s : ℝ)
    (a : Fin (n + 1) → JetLeg) (π : Equiv.Perm (Fin (n + 1)))
    (z : RGAnchoredPositionTuple n) :
    s ^ jetWordOrder (a ∘ π) *
        jetPositionWeight κ s (jetRelativePermute π z).val =
      s ^ jetWordOrder a * jetPositionWeight κ s z.val := by
  rw [jetWordOrder_comp]
  simp only [jetPositionWeight, jetRelativePermute_diameter]

/-- Ordered relative coefficients retain their convergence information
in an extended nonnegative mass, before the factorial normalization. -/
@[expose] noncomputable def jetRelativeMass
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (n : ℕ) : ENNReal :=
  ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
    ‖f n a z‖ₑ * ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val)

/-- Each permutation contributes exactly the same total ordered mass,
including repeated labels and the full position sum. -/
theorem jetRelativeMass_permute
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    (∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
      ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) =
      jetRelativeMass f κ s n := by
  have hh (a : Fin (n + 1) → JetLeg) :
      (∑' z : RGAnchoredPositionTuple n,
        ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) =
      ∑' z : RGAnchoredPositionTuple n, ‖f n (a ∘ π) z‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder (a ∘ π) * jetPositionWeight κ s z.val) := by
    calc
      _ = ∑' z : RGAnchoredPositionTuple n,
          ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ * ENNReal.ofReal
            (s ^ jetWordOrder (a ∘ π) *
              jetPositionWeight κ s (jetRelativePermute π z).val) := by
        apply tsum_congr
        intro z
        rw [jetRelativePermute_weight]
      _ = _ := (jetRelativePermute π).tsum_eq
        (fun z => ‖f n (a ∘ π) z‖ₑ * ENNReal.ofReal
          (s ^ jetWordOrder (a ∘ π) * jetPositionWeight κ s z.val))
  simp_rw [hh]
  exact (jetOccurrencePermute (A := JetLeg) π).tsum_eq
    (fun a => ∑' z : RGAnchoredPositionTuple n, ‖f n a z‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val))

/-- The normalized signed average is bounded by the normalized
unsigned average, with exactly the same factorial. -/
theorem jetAntisymmetrize_enorm_le (f : JetCoefficients) (n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    ‖jetAntisymmetrize f n a x‖ₑ ≤ (n.factorial : ENNReal)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), ‖f n (a ∘ π) (x ∘ π)‖ₑ := by
  have hc : ‖((n.factorial : ℂ)⁻¹)‖ₑ = (n.factorial : ENNReal)⁻¹ := by
    rw [enorm_inv (by exact_mod_cast Nat.factorial_ne_zero n)]
    simp [enorm]
  have hsign (π : Equiv.Perm (Fin n)) : ‖(Equiv.Perm.sign π : ℂ)‖ₑ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  unfold jetAntisymmetrize
  rw [enorm_mul, hc]
  apply mul_le_mul_right
  simpa only [enorm_mul, hsign, one_mul] using enorm_sum_le
    Finset.univ (fun π : Equiv.Perm (Fin n) =>
      (Equiv.Perm.sign π : ℂ) * f n (a ∘ π) (x ∘ π))

/-- Restoring the character has modulus one; the carrier support
selection can only decrease the absolute coefficient. -/
theorem jetRestoreRelative_enorm_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ) :
    ‖jetRestoreRelative p f (n + 1) a x‖ₑ ≤
      ‖f n a ⟨fun i => x i - x 0, sub_self _⟩‖ₑ := by
  simp only [jetRestoreRelative]
  split_ifs
  · rw [enorm_mul]
    have hc : ‖renormalizedLatticeCharacter (jetWordMomentum p a) (x 0)‖ₑ = 1 := by
      simp [enorm, renormalizedLatticeCharacter, Complex.norm_exp]
    rw [hc, mul_one]
  · simp

/-- The restored exterior projection is bounded pointwise by the
average of re-anchored input coefficients. -/
theorem JetKernel.ofRelative_enorm_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) :
    ‖(JetKernel.ofRelative p f).value (n + 1) a z.val‖ₑ ≤
      ((n + 1).factorial : ENNReal)⁻¹ *
        ∑ π : Equiv.Perm (Fin (n + 1)), ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ := by
  apply (jetAntisymmetrize_enorm_le (jetRestoreRelative p f) _ a z.val).trans
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro π _
  exact jetRestoreRelative_enorm_le p f n (a ∘ π) (z.val ∘ π)

/-- Exterior projection of restored relative coefficients costs one
in the complete weighted mass. No finiteness premise is needed. -/
theorem JetKernel.ofRelative_mass_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (n : ℕ) :
    (∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
      ‖(JetKernel.ofRelative p f).value (n + 1) a z.val‖ₑ *
        ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val)) ≤
      jetRelativeMass f κ s n := by
  let c : ENNReal := ((n + 1).factorial : ENNReal)⁻¹
  let F := fun (π : Equiv.Perm (Fin (n + 1)))
      (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n) =>
    ‖f n (a ∘ π) (jetRelativePermute π z)‖ₑ *
      ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val)
  calc
    _ ≤ ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n,
        c * ∑ π : Equiv.Perm (Fin (n + 1)), F π a z := by
      apply ENNReal.tsum_le_tsum
      intro a
      apply ENNReal.tsum_le_tsum
      intro z
      have hh := mul_le_mul_left (JetKernel.ofRelative_enorm_le p f n a z)
        (ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val))
      simpa only [F, c, mul_assoc, Finset.sum_mul] using hh
    _ = c * ∑ π : Equiv.Perm (Fin (n + 1)),
        ∑' a : Fin (n + 1) → JetLeg, ∑' z : RGAnchoredPositionTuple n, F π a z := by
      simp_rw [ENNReal.tsum_mul_left]
      congr 1
      calc
        _ = ∑' a : Fin (n + 1) → JetLeg,
            ∑' π : Equiv.Perm (Fin (n + 1)), ∑' z, F π a z := by
          apply tsum_congr
          intro a
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun z π => F π a z))
        _ = _ := by
          simpa only [tsum_fintype] using
            (ENNReal.tsum_comm (f := fun a π => ∑' z, F π a z))
    _ = c * ∑ _π : Equiv.Perm (Fin (n + 1)), jetRelativeMass f κ s n := by
      congr 1
      apply Finset.sum_congr rfl
      intro π _
      exact jetRelativeMass_permute f κ s n π
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      rw [ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp), one_mul]

/-- The actual factorial-normalized degree norm is controlled by the
ordered relative mass with precisely its original normalization. -/
theorem JetKernel.ofRelative_degreeNorm_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ s : ℝ) (n : ℕ) :
    (JetKernel.ofRelative p f).degreeNorm κ s n ≤
      ((n + 2).factorial : ENNReal)⁻¹ * jetRelativeMass f κ s (n + 1) := by
  unfold degreeNorm
  apply mul_le_mul_right
  calc
    _ = ∑' a : Fin (n + 2) → JetLeg, ∑' z : RGAnchoredPositionTuple (n + 1),
        ‖(JetKernel.ofRelative p f).value (n + 2) a z.val‖ₑ *
          ENNReal.ofReal (s ^ jetWordOrder a * jetPositionWeight κ s z.val) := by
      apply tsum_congr
      intro a
      rw [(JetKernel.ofRelative p f).sectorNorm_eq_at κ s (n + 1) a 0]
      apply tsum_congr
      intro z
      simp only [add_zero, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    _ ≤ _ := JetKernel.ofRelative_mass_le p f κ s (n + 1)

/-- The complete dimensionless norm of the restored exterior projection
has the ordered relative majorant, without any constant per leg. -/
theorem JetKernel.ofRelative_normAt_le (p : Fin 2 → ℝ × ℝ)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (κ ρ s : ℝ) :
    (JetKernel.ofRelative p f).normAt κ ρ s ≤
      ∑' n : ℕ, ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        (((n + 2).factorial : ENNReal)⁻¹ * jetRelativeMass f κ s (n + 1)) := by
  apply ENNReal.tsum_le_tsum
  intro n
  exact mul_le_mul_right (JetKernel.ofRelative_degreeNorm_le p f κ s n) _

end TiltedIsing.Impl.RG
