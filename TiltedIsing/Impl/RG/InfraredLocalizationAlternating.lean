-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredLocalizationClassification
import Mathlib.Tactic

/-! # Alternating local Fourier values

The anchoring of the first position does not lose exterior antisymmetry.
Reindexing an ordered tuple must reanchor it as well (§5.4.1 [`sec:infrared-scales`]).
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Reorder an anchored tuple and then put its new first position at zero.
The inverse reorders by the inverse permutation and reanchors again. -/
@[expose] def infraredAnchoredReindex {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    RGAnchoredPositionTuple k ≃ RGAnchoredPositionTuple k where
  toFun x := ⟨fun i => x.1 (σ i) - x.1 (σ 0), sub_self _⟩
  invFun x := ⟨fun i => x.1 (σ.symm i) - x.1 (σ.symm 0), sub_self _⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    dsimp
    simp only [Equiv.apply_symm_apply, x.2]
    abel
  right_inv x := by
    apply Subtype.ext
    funext i
    dsimp
    simp only [Equiv.symm_apply_apply, x.2]
    abel

/-- The actual Fourier value at zero is alternating in its ordered labels,
even for permutations moving the anchored root (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredFermiValue_swap (W : RGTranslationInvariantOrderedKernel)
    (k : ℕ) (α : Fin (k + 1) → Fin 4) (i j : Fin (k + 1)) (hij : i ≠ j) :
    rgOrderedKernelFourier W k (α ∘ Equiv.swap i j) (fun _ => (0, 0)) =
      -rgOrderedKernelFourier W k α (fun _ => (0, 0)) := by
  simp only [rgOrderedKernelFourier_at_Fermi_eq_tsum]
  rw [← (infraredAnchoredReindex (Equiv.swap i j)).tsum_eq]
  have hterm (x : RGAnchoredPositionTuple k) :
      W.coefficient (k + 1) (α ∘ Equiv.swap i j)
          (infraredAnchoredReindex (Equiv.swap i j) x).1 =
        -W.coefficient (k + 1) α x.1 := by
    have ht := W.translation_invariant (k + 1) (α ∘ Equiv.swap i j)
      (x.1 ∘ Equiv.swap i j) (-x.1 (Equiv.swap i j 0))
    change W.coefficient (k + 1) (α ∘ Equiv.swap i j)
      (fun a => x.1 (Equiv.swap i j a) - x.1 (Equiv.swap i j 0)) = _
    rw [show (fun a => x.1 (Equiv.swap i j a) - x.1 (Equiv.swap i j 0)) =
      (fun a => (x.1 ∘ Equiv.swap i j) a + -x.1 (Equiv.swap i j 0)) by rfl, ht]
    exact W.alternating (k + 1) i j hij α x.1
  simp_rw [hterm]
  exact tsum_neg

/-- In particular a repeated local label has zero zero-momentum coefficient,
not merely a zero exterior monomial (§5.4.1 [`sec:infrared-scales`]). -/
theorem infraredFermiValue_repeated (W : RGTranslationInvariantOrderedKernel)
    (k : ℕ) (α : Fin (k + 1) → Fin 4)
    (i j : Fin (k + 1)) (hij : i ≠ j) (heq : α i = α j) :
    rgOrderedKernelFourier W k α (fun _ => (0, 0)) = 0 := by
  have hlabels : α ∘ Equiv.swap i j = α := by
    funext a
    by_cases hi : a = i
    · subst a
      simpa using heq.symm
    · by_cases hj : a = j
      · subst a
        simpa using heq
      · simp [Function.comp_def, Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := infraredFermiValue_swap W k α i j hij
  rw [hlabels] at h
  linear_combination h / 2

end TiltedIsing.Impl.RG
