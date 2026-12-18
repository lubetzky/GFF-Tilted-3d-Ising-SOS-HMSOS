-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.IsingErasure
public import TiltedIsing.Frozen.Defs.IsErasureBond

/-!
# Provider for `TiltedIsing.isingErasure_spec`

The characterization follows from `Classical.choose_spec` on the proved
`TiltedIsing.erasure_existsUnique`.
-/

public section

namespace TiltedIsing.Impl

open TiltedIsing

/-- Characterization of the surface erasure (`def:ising-erasure`): `isingErasure n Θ₁ Θ₂ M σ` is
periodic, its disagreement set is exactly `F_*`, it is occupied at the lower end, and it is the only
configuration with these three properties. -/
theorem isingErasure_spec (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : tiltedConfigs n Θ₁ Θ₂ M) :
    ((∀ c : ℤ × ℤ × ℤ,
        isingErasure n Θ₁ Θ₂ M σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
            isingErasure n Θ₁ Θ₂ M σ c ∧
          isingErasure n Θ₁ Θ₂ M σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
            isingErasure n Θ₁ Θ₂ M σ c) ∧
      (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
        isingErasure n Θ₁ Θ₂ M σ b'.1 ≠ isingErasure n Θ₁ Θ₂ M σ (b'.1 + unitVec b'.2) ↔
          IsErasureBond n Θ₁ Θ₂ M σ b') ∧
      isingErasure n Θ₁ Θ₂ M σ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) ∧
    ∀ τ : ℤ × ℤ × ℤ → Bool,
      ((∀ c : ℤ × ℤ × ℤ,
          τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
            τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
          τ b'.1 ≠ τ (b'.1 + unitVec b'.2) ↔ IsErasureBond n Θ₁ Θ₂ M σ b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) →
      τ = isingErasure n Θ₁ Θ₂ M σ :=
  ⟨(Classical.choose_spec (erasure_existsUnique n Θ₁ Θ₂ M σ)).1,
    fun τ hτ ↦ (Classical.choose_spec (erasure_existsUnique n Θ₁ Θ₂ M σ)).2 τ hτ⟩

end TiltedIsing.Impl

end
