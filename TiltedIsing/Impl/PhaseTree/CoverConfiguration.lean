-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Integration
import Mathlib.Tactic

/-!
# The normalized binary configuration on the lattice cover

The square condition integrates to a unique binary function with the specified
disagreement bonds and one fixed occupied cube. Periodicity is a separate step.
-/

public section

namespace TiltedIsing.Impl

/-- The canonical integral of a plaquette component, normalized at `c₀`. -/
@[expose] noncomputable def coverConfiguration (n Θ₁ Θ₂ : ℕ+)
    (σ : ℤ × ℤ × ℤ → Bool) (b : (ℤ × ℤ × ℤ) × Fin 3)
    (c₀ c : ℤ × ℤ × ℤ) : Bool :=
  (true ^^ staircaseIntegral (fun c i ↦ componentMark n Θ₁ Θ₂ σ b (c, i)) c₀) ^^
    staircaseIntegral (fun c i ↦ componentMark n Θ₁ Θ₂ σ b (c, i)) c

/-- Normalization of the integral at its reference cube. -/
theorem coverConfiguration_base (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (c₀ : ℤ × ℤ × ℤ) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ c₀ = true := by
  simp only [coverConfiguration, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Face increments of the normalized cover configuration. -/
theorem coverConfiguration_step (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ c : ℤ × ℤ × ℤ) (i : Fin 3) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ (c + unitVec i) =
      (coverConfiguration n Θ₁ Θ₂ σ b c₀ c ^^ componentMark n Θ₁ Θ₂ σ b (c, i)) := by
  unfold coverConfiguration
  rw [staircaseIntegral_step _ (componentMark_square n Θ₁ Θ₂ σ b hb)]
  exact (Bool.xor_assoc _ _ _).symm

/-- Its disagreement set is exactly the lifted plaquette component. -/
theorem coverConfiguration_disagreement (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ : ℤ × ℤ × ℤ) (a : (ℤ × ℤ × ℤ) × Fin 3) :
    coverConfiguration n Θ₁ Θ₂ σ b c₀ a.1 ≠
        coverConfiguration n Θ₁ Θ₂ σ b c₀ (a.1 + unitVec a.2) ↔
      SamePlaquetteComponent n Θ₁ Θ₂ σ b a := by
  classical
  rw [coverConfiguration_step n Θ₁ Θ₂ σ b hb]
  have he : (a.1, a.2) = a := rfl
  rw [he]
  unfold componentMark
  cases coverConfiguration n Θ₁ Θ₂ σ b c₀ a.1 <;>
    by_cases ha : SamePlaquetteComponent n Θ₁ Θ₂ σ b a <;> simp [ha]

/-- Existence and uniqueness on the cover, before proving period invariance. -/
theorem existsUnique_coverConfiguration (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (c₀ : ℤ × ℤ × ℤ) :
    ∃! τ : ℤ × ℤ × ℤ → Bool,
      (∀ a : (ℤ × ℤ × ℤ) × Fin 3,
        τ a.1 ≠ τ (a.1 + unitVec a.2) ↔ SamePlaquetteComponent n Θ₁ Θ₂ σ b a) ∧
      τ c₀ = true := by
  refine ⟨coverConfiguration n Θ₁ Θ₂ σ b c₀,
    ⟨coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀,
      coverConfiguration_base n Θ₁ Θ₂ σ b c₀⟩, ?_⟩
  intro τ hτ
  refine binary_eq_of_same_disagreements τ _ ?_ c₀ ?_
  · intro c i
    exact (hτ.1 (c, i)).trans (coverConfiguration_disagreement n Θ₁ Θ₂ σ b hb c₀ (c, i)).symm
  · exact hτ.2.trans (coverConfiguration_base n Θ₁ Θ₂ σ b c₀).symm

end TiltedIsing.Impl
