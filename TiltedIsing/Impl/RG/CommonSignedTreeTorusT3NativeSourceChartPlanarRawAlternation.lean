-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
import Mathlib.Tactic

/-! # Exterior averaging of a complete raw contraction -/

public section

namespace TiltedIsing.Impl.RG

/-- Exterior averaging fixes a word coefficient with the exterior
permutation law. -/
theorem jetKernelOneStepAlternating_eq_of_perm {L X : Type*} {n : ℕ}
    (F : (Fin n → L) → (Fin n → X) → ℂ) (a : Fin n → L) (x : Fin n → X)
    (h : ∀ π : Equiv.Perm (Fin n), F (a ∘ π) (x ∘ π) = (π.sign : ℂ) * F a x) :
    jetKernelOneStepAlternating F a x = F a x := by
  unfold jetKernelOneStepAlternating
  have hTerm (π : Equiv.Perm (Fin n)) :
      (π.sign : ℂ) * F (a ∘ π) (x ∘ π) = F a x := by
    rw [h]
    rcases Int.isUnit_iff.mp π.sign.isUnit with hsign | hsign <;> simp [hsign]
  simp only [hTerm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]

/-- Every selected contraction transforms with the exterior sign, also
on words outside the datum's retained degree where its value is zero. -/
theorem sourceRGRawColorContraction_comp {p : Fin 2 → ℝ × ℝ} {r n : ℕ}
    (G : JetKernelOneStepPairingData p) (d : JetKernelOneStepColorDatum r)
    (K : Fin r → SourceRGRawKernel) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ)
    (π : Equiv.Perm (Fin n)) :
    sourceRGRawColorContraction G r d K n (a ∘ π) (x ∘ π) =
      (π.sign : ℂ) * sourceRGRawColorContraction G r d K n a x := by
  unfold sourceRGRawColorContraction sourceRGRawSector
  split
  next h =>
    subst n
    simp only [dif_pos rfl, jetKernelOneStepAlternatingContraction]
    exact jetKernelOneStepAlternating_comp _ a x π
  next h => simp only [dif_neg h, mul_zero]

end TiltedIsing.Impl.RG
