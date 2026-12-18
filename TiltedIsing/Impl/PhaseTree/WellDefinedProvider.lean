-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Finiteness
public import TiltedIsing.Impl.PhaseTree.Tree

/-!
# Provider for `TiltedIsing.phaseTree_wellDefined`

The component marks integrate on the lattice cover, are periodic by comparison
inside the bottom slab, and descend to spin components. Their two values show
that every phase-graph edge is a bridge and identify plaquette components from
their incident vertex pairs. Together with slab connectivity, finiteness and
odd walk parity, this proves the exact frozen well-definedness statement.

The frozen anchor `TiltedIsing.phaseTree_wellDefined` is sealed by this theorem.
-/

public section

namespace TiltedIsing.Impl

/-- The phase-tree well-definedness statement with the exact frozen type. -/
theorem phaseTree_wellDefined (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) :
    (∀ c, InBottomSlab n Θ₁ Θ₂ M c →
      SameSpinComponent n Θ₁ Θ₂ σ c (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)) ∧
    (∀ c, InTopSlab n Θ₁ Θ₂ M c → SameSpinComponent n Θ₁ Θ₂ σ c (0, 0, (M : ℤ) + 1)) ∧
    (phaseGraph n Θ₁ Θ₂ σ).IsTree ∧ Finite (Quot (SameSpinComponent n Θ₁ Θ₂ σ)) ∧
    (∀ b b' : (ℤ × ℤ × ℤ) × Fin 3,
      σ b.1 ≠ σ (b.1 + unitVec b.2) → σ b'.1 ≠ σ (b'.1 + unitVec b'.2) →
      SamePlaquetteComponent n Θ₁ Θ₂ σ b b' →
      (σ b.1 = σ b'.1 →
        SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) (b'.1 + unitVec b'.2)) ∧
      (σ b.1 ≠ σ b'.1 →
        SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + unitVec b'.2) ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) b'.1)) ∧
    (∀ b b' : (ℤ × ℤ × ℤ) × Fin 3,
      σ b.1 ≠ σ (b.1 + unitVec b.2) → σ b'.1 ≠ σ (b'.1 + unitVec b'.2) →
      ((SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) (b'.1 + unitVec b'.2)) ∨
        (SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + unitVec b'.2) ∧
          SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) b'.1)) →
      SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
    (∀ p : (phaseGraph n Θ₁ Θ₂ σ).Walk
        (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
        (Quot.mk _ (0, 0, (M : ℤ) + 1)),
      p.IsPath → Odd p.length) ∧
    (∀ b : (ℤ × ℤ × ℤ) × Fin 3, σ b.1 ≠ σ (b.1 + unitVec b.2) →
      ∃! τ : ℤ × ℤ × ℤ → Bool,
        (∀ c : ℤ × ℤ × ℤ,
          τ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = τ c ∧
            τ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = τ c) ∧
        (∀ b' : (ℤ × ℤ × ℤ) × Fin 3,
          τ b'.1 ≠ τ (b'.1 + unitVec b'.2) ↔ SamePlaquetteComponent n Θ₁ Θ₂ σ b b') ∧
        τ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) = true) :=
by
  exact ⟨phaseTree_bottom n Θ₁ Θ₂ M σ hσ,
    phaseTree_top n Θ₁ Θ₂ M σ hσ,
    phaseTree_isTree n Θ₁ Θ₂ M σ hσ,
    phaseTree_finite n Θ₁ Θ₂ M σ hσ,
    phaseTree_incidence n Θ₁ Θ₂ M σ hσ,
    phaseTree_noMulti n Θ₁ Θ₂ M σ hσ,
    (fun p _ ↦ phaseTree_odd_walk n Θ₁ Θ₂ M σ hσ p),
    phaseTree_configuration n Θ₁ Θ₂ M σ hσ⟩

end TiltedIsing.Impl
