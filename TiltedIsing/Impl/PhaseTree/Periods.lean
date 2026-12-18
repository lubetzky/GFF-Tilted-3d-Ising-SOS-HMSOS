-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.SameSpinComponent
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic

/-!
# Period translations and spin components
-/

public section

namespace TiltedIsing.Impl

/-- The prescribed two periods imply invariance under the whole period lattice. -/
theorem spin_eq_of_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) {c d : ℤ × ℤ × ℤ}
    (h : InPeriodLattice n Θ₁ Θ₂ (d - c)) : σ c = σ d := by
  have h₁ : Function.Periodic σ (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) := by
    intro x
    change σ (x.1 + ((n : ℕ) : ℤ), x.2.1 + 0, x.2.2 + -((Θ₁ : ℕ) : ℤ)) = σ x
    simpa only [add_zero, sub_eq_add_neg] using hσ.1 x |>.1
  have h₂ : Function.Periodic σ (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) := by
    intro x
    change σ (x.1 + 0, x.2.1 + ((n : ℕ) : ℤ), x.2.2 + -((Θ₂ : ℕ) : ℤ)) = σ x
    simpa only [add_zero, sub_eq_add_neg] using hσ.1 x |>.2
  obtain ⟨a, b, hab⟩ := h
  have hp := (h₁.zsmul a).add_period (h₂.zsmul b)
  have hv : a • (((n : ℕ) : ℤ), 0, -((Θ₁ : ℕ) : ℤ)) +
      b • (0, ((n : ℕ) : ℤ), -((Θ₂ : ℕ) : ℤ)) = d - c := by
    rw [hab]
    ext <;> simp [mul_neg, sub_eq_add_neg]
  rw [hv] at hp
  simpa only [add_sub_cancel] using (hp c).symm

/-- Spin is constant along the defining chains of a spin component. -/
theorem sameSpinComponent_spin (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    {c d : ℤ × ℤ × ℤ} (h : SameSpinComponent n Θ₁ Θ₂ σ c d) : σ c = σ d := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.1

/-- Reversing a spin-component chain again gives a spin-component chain. -/
theorem sameSpinComponent_symm (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    {c d : ℤ × ℤ × ℤ} (h : SameSpinComponent n Θ₁ Θ₂ σ c d) :
    SameSpinComponent n Θ₁ Θ₂ σ d c := by
  induction h with
  | refl => exact .refl
  | @tail u v _ h ih =>
    apply Relation.ReflTransGen.head _ ih
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨hne, hd⟩ | ⟨a, b, hp⟩
    · left
      refine ⟨hne.symm, ?_⟩
      nlinarith only [hd]
    · right
      refine ⟨-a, -b, ?_⟩
      have he : u - v = -(v - u) := by abel
      rw [he, hp]
      ext <;> simp
      ring

/-- Any period translation connects cubes of the same configuration component. -/
theorem sameSpinComponent_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    {c d : ℤ × ℤ × ℤ} (h : InPeriodLattice n Θ₁ Θ₂ (d - c)) :
    SameSpinComponent n Θ₁ Θ₂ σ c d :=
  .single ⟨spin_eq_of_period n Θ₁ Θ₂ M σ hσ h, Or.inr h⟩

end TiltedIsing.Impl
