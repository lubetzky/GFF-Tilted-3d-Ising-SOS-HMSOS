-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Periods
public import TiltedIsing.Frozen.Defs.PhaseGraph
import Mathlib.Tactic

/-!
# Spin coloring and odd walks between the ends
-/

public section

namespace TiltedIsing.Impl

/-- The spin carried by a spin-component vertex. -/
@[expose] def componentSpin (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool) :
    Quot (SameSpinComponent n Θ₁ Θ₂ σ) → Bool :=
  Quot.lift σ (fun _ _ h ↦ sameSpinComponent_spin n Θ₁ Θ₂ σ h)

/-- Adjacent vertices of the phase graph carry opposite spins. -/
theorem phaseGraph_adj_spin (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    {C D : Quot (SameSpinComponent n Θ₁ Θ₂ σ)}
    (h : (phaseGraph n Θ₁ Θ₂ σ).Adj C D) :
    componentSpin n Θ₁ Θ₂ σ C ≠ componentSpin n Θ₁ Θ₂ σ D := by
  rcases h.2 with ⟨c, i, hi, rfl, rfl⟩ | ⟨c, i, hi, rfl, rfl⟩
  · exact hi
  · exact hi.symm

/-- The parity of a walk is determined by its endpoint spins. -/
theorem phaseGraph_walk_parity (n Θ₁ Θ₂ : ℕ+) (σ : ℤ × ℤ × ℤ → Bool)
    {C D : Quot (SameSpinComponent n Θ₁ Θ₂ σ)} (p : (phaseGraph n Θ₁ Θ₂ σ).Walk C D) :
    p.length % 2 = if componentSpin n Θ₁ Θ₂ σ C = componentSpin n Θ₁ Θ₂ σ D then 0 else 1 := by
  induction p with
  | nil => simp only [SimpleGraph.Walk.length_nil, Nat.zero_mod, ite_true]
  | @cons C E D h p ih =>
    have hn := phaseGraph_adj_spin n Θ₁ Θ₂ σ h
    rw [SimpleGraph.Walk.length_cons]
    cases hC : componentSpin n Θ₁ Θ₂ σ C <;>
      cases hE : componentSpin n Θ₁ Θ₂ σ E <;>
      cases hD : componentSpin n Θ₁ Θ₂ σ D <;>
      simp_all [Nat.add_mod]

/-- The fixed lower-end representative lies in the bottom slab. -/
theorem lowerEnd_inBottomSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    InBottomSlab n Θ₁ Θ₂ M
      (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1) := by
  have hn : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) := by positivity
  have ht₂ : (0 : ℝ) ≤ ((Θ₂ : ℕ) : ℝ) := by positivity
  have hd : (((Θ₁ : ℕ) : ℝ) * (1 / 2) + ((Θ₂ : ℕ) : ℝ) * (1 / 2)) /
      ((n : ℕ) : ℝ) ≤ ((Θ₁ : ℕ) : ℝ) * (1 / 2) + ((Θ₂ : ℕ) : ℝ) * (1 / 2) :=
    div_le_self (by positivity) hn
  unfold InBottomSlab
  push_cast
  norm_num only [Int.cast_zero, zero_add]
  linarith

/-- The fixed upper-end representative lies in the top slab. -/
theorem upperEnd_inTopSlab (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    InTopSlab n Θ₁ Θ₂ M (0, 0, (M : ℤ) + 1) := by
  have hd : (0 : ℝ) ≤
      (((Θ₁ : ℕ) : ℝ) * (1 / 2) + ((Θ₂ : ℕ) : ℝ) * (1 / 2)) / ((n : ℕ) : ℝ) :=
    by positivity
  unfold InTopSlab
  push_cast
  norm_num only [Int.cast_zero, zero_add]
  linarith

/-- Every walk from the lower end to the upper end has odd length. -/
theorem phaseTree_odd_walk (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (p : (phaseGraph n Θ₁ Θ₂ σ).Walk
      (Quot.mk _ (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1))
      (Quot.mk _ (0, 0, (M : ℤ) + 1))) : Odd p.length := by
  have hl := hσ.2.1 _ (lowerEnd_inBottomSlab n Θ₁ Θ₂ M)
  have hu := hσ.2.2 _ (upperEnd_inTopSlab n Θ₁ Θ₂ M)
  have hp := phaseGraph_walk_parity n Θ₁ Θ₂ σ p
  change p.length % 2 = if σ _ = σ _ then 0 else 1 at hp
  rw [hl, hu] at hp
  exact Nat.odd_iff.mpr hp

end TiltedIsing.Impl
