-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Geometry
public import TiltedIsing.Impl.PhaseTree.Periods
public import TiltedIsing.Frozen.Defs.SamePlaquetteComponent
import Mathlib.Tactic

/-!
# Incidence of plaquette components

Following a chain of disagreement plaquettes preserves the spin component of
the endpoint with each specified sign.
-/

public section

namespace TiltedIsing.Impl

/-- The endpoint of a disagreement bond carrying the specified spin. -/
@[expose] def spinEndpoint (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (s : Bool) : ℤ × ℤ × ℤ :=
  if σ b.1 = s then b.1 else b.1 + unitVec b.2

/-- The selected endpoint has the requested spin. -/
theorem spinEndpoint_spin (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (hb : σ b.1 ≠ σ (b.1 + unitVec b.2)) (s : Bool) :
    σ (spinEndpoint σ b s) = s := by
  unfold spinEndpoint
  cases hs : σ b.1 <;> cases ht : σ (b.1 + unitVec b.2) <;> cases s <;>
    simp_all only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]

/-- The sign-selected endpoint belongs to the square whenever the bond does. -/
theorem spinEndpoint_square (σ : ℤ × ℤ × ℤ → Bool)
    (b : (ℤ × ℤ × ℤ) × Fin 3) (s : Bool) (c : ℤ × ℤ × ℤ) (i j : Fin 3)
    (hb : SquareVertex c i j b.1 ∧ SquareVertex c i j (b.1 + unitVec b.2)) :
    SquareVertex c i j (spinEndpoint σ b s) := by
  unfold spinEndpoint
  split
  · exact hb.1
  · exact hb.2

/-- Adjacent disagreement plaquettes have incident cubes in the same components. -/
theorem spinEndpoint_adj (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    (b b' : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + unitVec b'.2)) (h : PlaquetteAdj b b') (s : Bool) :
    SameSpinComponent n Θ₁ Θ₂ σ (spinEndpoint σ b s) (spinEndpoint σ b' s) := by
  obtain ⟨_, c, i, j, hij, hbi, hb'i⟩ := h
  exact sameSpinComponent_square n Θ₁ Θ₂ σ c i j hij
    (spinEndpoint_square σ b s c i j (squareBond_endpoints c i j hbi))
    (spinEndpoint_square σ b' s c i j (squareBond_endpoints c i j hb'i))
    ((spinEndpoint_spin σ b hb s).trans (spinEndpoint_spin σ b' hb' s).symm)

/-- A period shift of disagreement plaquettes preserves endpoint components. -/
theorem spinEndpoint_period (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b b' : (ℤ × ℤ × ℤ) × Fin 3) (hi : b'.2 = b.2)
    (hp : InPeriodLattice n Θ₁ Θ₂ (b'.1 - b.1)) (s : Bool) :
    SameSpinComponent n Θ₁ Θ₂ σ (spinEndpoint σ b s) (spinEndpoint σ b' s) := by
  have hs := spin_eq_of_period n Θ₁ Θ₂ M σ hσ hp
  apply sameSpinComponent_period n Θ₁ Θ₂ M σ hσ
  unfold spinEndpoint
  rw [← hs]
  split
  · exact hp
  · simpa only [hi, add_sub_add_right_eq_sub] using hp

/-- Each sign has a fixed incident spin component along a plaquette component. -/
theorem spinEndpoint_component (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    {b b' : (ℤ × ℤ × ℤ) × Fin 3} (h : SamePlaquetteComponent n Θ₁ Θ₂ σ b b')
    (s : Bool) :
    SameSpinComponent n Θ₁ Θ₂ σ (spinEndpoint σ b s) (spinEndpoint σ b' s) := by
  induction h with
  | refl => exact .refl
  | @tail b' b'' _ h ih =>
    apply ih.trans
    rcases h.2.2 with ha | ⟨hi, hp⟩
    · exact spinEndpoint_adj n Θ₁ Θ₂ σ b' b'' h.1 h.2.1 ha s
    · exact spinEndpoint_period n Θ₁ Θ₂ M σ hσ b' b'' hi hp s

/-- The incidence conjunct of the frozen phase-tree statement. -/
theorem phaseTree_incidence (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (b b' : (ℤ × ℤ × ℤ) × Fin 3)
    (hb : σ b.1 ≠ σ (b.1 + unitVec b.2))
    (hb' : σ b'.1 ≠ σ (b'.1 + unitVec b'.2))
    (h : SamePlaquetteComponent n Θ₁ Θ₂ σ b b') :
    (σ b.1 = σ b'.1 →
      SameSpinComponent n Θ₁ Θ₂ σ b.1 b'.1 ∧
        SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) (b'.1 + unitVec b'.2)) ∧
    (σ b.1 ≠ σ b'.1 →
      SameSpinComponent n Θ₁ Θ₂ σ b.1 (b'.1 + unitVec b'.2) ∧
        SameSpinComponent n Θ₁ Θ₂ σ (b.1 + unitVec b.2) b'.1) := by
  have ht := spinEndpoint_component n Θ₁ Θ₂ M σ hσ h true
  have hf := spinEndpoint_component n Θ₁ Θ₂ M σ hσ h false
  cases h₀ : σ b.1 <;> cases h₁ : σ (b.1 + unitVec b.2) <;>
    cases h₂ : σ b'.1 <;> cases h₃ : σ (b'.1 + unitVec b'.2) <;>
    simp_all [spinEndpoint]

end TiltedIsing.Impl
