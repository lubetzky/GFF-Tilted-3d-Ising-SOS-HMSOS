-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceContractionPairing
import TiltedIsing.Impl.RG.JetKernelOneStepWickAlternatedForm
import Mathlib.Tactic

/-! # Low tests of signed physical source contractions -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The signed exterior average preserves a common bound on the ordered
forms after permuting the low fields. Dividing by the output factorial
leaves precisely the normalization of the low form
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingPairing_norm_le_of_ordered
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (F : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (φ : JetLowFamily R n) {B : ℝ}
    (hs : ∀ (π : Equiv.Perm (Fin n)) (α : Fin n → JetLeg),
      Summable (fun x => F α x *
        ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)))
    (hB : ∀ π : Equiv.Perm (Fin n),
      ‖∑ α : Fin n → JetLeg, ∑' x, F α x *
        ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)‖ ≤ B) :
    ‖(n.factorial : ℂ)⁻¹ *
      ∑ α : Fin n → JetLeg, ∑' x,
        jetKernelOneStepAlternating F α x * ∏ i, φ.jetValue i (α i) (x i)‖ ≤
      B / (n.factorial : ℝ) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  subst n
  rw [jetWickAlternatedForm_eq_ordered_tests F φ hs]
  let P (π : Equiv.Perm (Fin (k + 2))) :=
    ∑ α : Fin (k + 2) → JetLeg, ∑' x, F α x *
      ∏ i, JetLowFamily.jetValue (fun j => φ (π j)) i (α i) (x i)
  let m := ((k + 2).factorial : ℝ)
  have hm : 0 < m := by
    dsimp only [m]
    exact_mod_cast Nat.factorial_pos (k + 2)
  have hsign (π : Equiv.Perm (Fin (k + 2))) :
      ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]
  have hsum : ‖∑ π, (Equiv.Perm.sign π : ℂ) * P π‖ ≤ m * B := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _π : Equiv.Perm (Fin (k + 2)), B := Finset.sum_le_sum fun π _ => by
        rw [norm_mul, hsign, one_mul]
        exact hB π
      _ = m * B := by simp [m, Fintype.card_perm]
  simp only [norm_mul, norm_inv, Complex.norm_natCast]
  change m⁻¹ * (m⁻¹ * ‖∑ π, (Equiv.Perm.sign π : ℂ) * P π‖) ≤ B / m
  calc
    _ ≤ m⁻¹ * (m⁻¹ * (m * B)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
    _ = _ := by field_simp

end TiltedIsing.Impl.RG
