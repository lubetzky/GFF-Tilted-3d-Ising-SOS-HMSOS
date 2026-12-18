-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedReadout
import Mathlib.Tactic

/-! # The two orientations of the marked bilinear -/

public section

namespace TiltedIsing.Impl.RG

open scoped Classical

/-- The local subtraction is defined by a complete position sum and is
unchanged by the ordering used to name the two marked slots. -/
theorem sourceBilinearLocal_comp_slotEquiv {m : ℕ}
    (b : Fin 2 ≃ Fin m) (K : (Fin m → ℤ × ℤ) → ℂ)
    (x : Fin m → ℤ × ℤ) :
    sourceBilinearLocal (fun y => K (y ∘ b.symm)) (x ∘ b) =
      if x = 0 then ∑' y, K y else 0 := by
  let E := b.arrowCongr (Equiv.refl (ℤ × ℤ))
  have hx : x ∘ b = 0 ↔ x = 0 := by
    constructor
    · intro h
      funext i
      simpa [Function.comp_def] using congrFun h (b.symm i)
    · rintro rfl
      rfl
  have ht : (∑' y : Fin 2 → ℤ × ℤ, K (y ∘ b.symm)) = ∑' y, K y :=
    E.tsum_eq K
  unfold sourceBilinearLocal
  by_cases h : x = 0
  · rw [ite_eq_left (hx.mpr h), ite_eq_left h]
    exact ht
  · rw [ite_eq_right (mt hx.mp h), ite_eq_right h]

/-- On the marked word, the admissible orderings are disjoint and their
sum gives the masked local subtraction for every mixed-color label word.
This is a pointwise identity before Gaussian contraction, so it keeps
the original occurrence order and its Grassmann sign
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem sourceRGRawLocalizedBilinearInput_root_swap_add
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length) (U : Fin (r + 1) → SourceRGRawKernel)
    (α : Fin (d.family.words root).length → JetLeg)
    (x : Fin (d.family.words root).length → ℤ × ℤ) :
    let K := sourceRGRawMaskedInput d.family d.mask U root α
    sourceRGRawLocalizedBilinearInput d root b U root α x +
      sourceRGRawLocalizedBilinearInput d root ((Equiv.swap 0 1).trans b) U root α x =
      if (((α (b 0)).1.val % 2 = 0) ≠ ((α (b 1)).1.val % 2 = 0)) ∧ d.mask root α then
        K x - (if x = 0 then ∑' y, K y else 0)
      else 0 := by
  intro K
  have hone (e : Fin 2 ≃ Fin (d.family.words root).length) :
      sourceRGRawLocalizedBilinearInput d root e U root α x =
      if (α (e 0)).1.val % 2 = 0 ∧ (α (e 1)).1.val % 2 ≠ 0 ∧ d.mask root α then
        K x - (if x = 0 then ∑' y, K y else 0)
      else 0 := by
    unfold sourceRGRawLocalizedBilinearInput
    rw [Function.update_self]
    split
    · change K ((x ∘ e) ∘ e.symm) - sourceBilinearLocal (fun y => K (y ∘ e.symm)) (x ∘ e) = _
      rw [sourceBilinearLocal_comp_slotEquiv e K x]
      congr 1
      exact congrArg K (funext fun j => by simp [Function.comp_def])
    · rfl
  rw [hone b, hone ((Equiv.swap 0 1).trans b)]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases h₀ : (α (b 0)).1.val % 2 = 0 <;>
    by_cases h₁ : (α (b 1)).1.val % 2 = 0 <;>
    simp [h₀, h₁]

end TiltedIsing.Impl.RG
