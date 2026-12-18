-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.TranslateBoundary
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Tactic

/-! # Vertical crossings used to count band translates

The two prescribed ends convert the boundary-height range into bounds on all occupied
and vacant cube centres (the proof of Proposition 6.19 [`prop:physical-interface-law`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

/-- A vertical translation raises the periodic tilted height by its integer displacement. -/
theorem interfaceTiltedHeight_vertical (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) (k : ℤ) :
    interfaceTiltedHeight n Θ₁ Θ₂ (c + (0, 0, k)) =
      interfaceTiltedHeight n Θ₁ Θ₂ c + k := by
  simp [interfaceTiltedHeight]
  ring

/-- Above any occupied cube there is an occupied-to-vacant vertical crossing. -/
theorem occupied_vertical_crossing (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (c : ℤ × ℤ × ℤ) (hc : σ c = true) :
    ∃ d : ℤ × ℤ × ℤ, σ d = true ∧ σ (d + TiltedIsing.unitVec 2) = false ∧
      interfaceTiltedHeight n Θ₁ Θ₂ c ≤ interfaceTiltedHeight n Θ₁ Θ₂ d := by
  let p : ℕ → Prop := fun k => σ (c + (0, 0, (k : ℤ))) = false
  have hzero : ¬ p 0 := by simpa [p, Prod.add_def] using hc
  have hex : ∃ k, p k := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((N : ℝ) - interfaceTiltedHeight n Θ₁ Θ₂ c)
    refine ⟨k, hσ.2.2 _ ?_⟩
    rw [inTopSlab_iff_interfaceTiltedHeight, interfaceTiltedHeight_vertical]
    push_cast
    linarith
  obtain ⟨k, hk, hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hzero hex
  refine ⟨c + (0, 0, (k : ℤ)), Bool.eq_true_of_not_eq_false hk, ?_, ?_⟩
  · convert hk' using 1
    simp [TiltedIsing.unitVec, add_assoc]
  · rw [interfaceTiltedHeight_vertical]
    exact le_add_of_nonneg_right (by positivity)

/-- Below any vacant cube there is an occupied-to-vacant vertical crossing. -/
theorem vacant_vertical_crossing (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (c : ℤ × ℤ × ℤ) (hc : σ c = false) :
    ∃ d : ℤ × ℤ × ℤ, σ d = true ∧ σ (d + TiltedIsing.unitVec 2) = false ∧
      interfaceTiltedHeight n Θ₁ Θ₂ (d + TiltedIsing.unitVec 2) ≤
        interfaceTiltedHeight n Θ₁ Θ₂ c := by
  let p : ℕ → Prop := fun k => σ (c + (0, 0, -(k : ℤ))) = true
  have hzero : ¬ p 0 := by simpa [p, Prod.add_def] using hc
  have hex : ∃ k, p k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (interfaceTiltedHeight n Θ₁ Θ₂ c + (N : ℝ))
    refine ⟨k, hσ.2.1 _ ?_⟩
    rw [inBottomSlab_iff_interfaceTiltedHeight, interfaceTiltedHeight_vertical]
    push_cast
    linarith
  obtain ⟨k, hk, hk'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hzero hex
  have heq : c + (0, 0, -((k + 1 : ℕ) : ℤ)) + TiltedIsing.unitVec 2 =
      c + (0, 0, -(k : ℤ)) := by
    simp [TiltedIsing.unitVec, Prod.add_def]
    ring
  refine ⟨c + (0, 0, -((k + 1 : ℕ) : ℤ)), hk', ?_, ?_⟩
  · rw [heq]
    exact Bool.eq_false_of_not_eq_true hk
  · rw [heq, interfaceTiltedHeight_vertical]
    push_cast
    linarith [show (0 : ℝ) ≤ k by positivity]

/-- There is at least one vertical crossing in an interface with the prescribed ends. -/
theorem exists_vertical_crossing (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N) :
    ∃ d : ℤ × ℤ × ℤ, σ d = true ∧ σ (d + TiltedIsing.unitVec 2) = false := by
  obtain ⟨k, hk⟩ := exists_nat_gt (interfaceTiltedHeight n Θ₁ Θ₂ (0, 0, 0) + (N : ℝ))
  have hc : σ ((0, 0, 0) + (0, 0, -(k : ℤ))) = true := by
    apply hσ.2.1
    rw [inBottomSlab_iff_interfaceTiltedHeight, interfaceTiltedHeight_vertical]
    push_cast
    linarith
  obtain ⟨d, hd, hd', _⟩ := occupied_vertical_crossing n Θ₁ Θ₂ N σ hσ _ hc
  exact ⟨d, hd, hd'⟩

/-- An anchor crossing bounds every occupied and vacant centre in terms of the area. -/
theorem interface_spin_height_bounds (n Θ₁ Θ₂ : ℕ+) (N : ℕ)
    (σ : (ℤ × ℤ × ℤ) → Bool) (hσ : σ ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ N)
    (hNB : TiltedIsing.IsBubbleFree n Θ₁ Θ₂ N σ)
    (d : ℤ × ℤ × ℤ) (hd : σ d = true) (hd' : σ (d + TiltedIsing.unitVec 2) = false) :
    let a := interfaceTiltedHeight n Θ₁ Θ₂ d
    let w := (1 + ((Θ₁ : ℕ) : ℝ) / (n : ℕ) + ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) *
      (TiltedIsing.isingEnergy n σ : ℝ)
    (∀ c, σ c = true → interfaceTiltedHeight n Θ₁ Θ₂ c ≤ a + w) ∧
      (∀ c, σ c = false → a - w ≤ interfaceTiltedHeight n Θ₁ Θ₂ c) := by
  dsimp only
  have hdiff : σ d ≠ σ (d + TiltedIsing.unitVec 2) := by simp [hd, hd']
  constructor
  · intro c hc
    obtain ⟨e, he, he', hce⟩ := occupied_vertical_crossing n Θ₁ Θ₂ N σ hσ c hc
    have hediff : σ e ≠ σ (e + TiltedIsing.unitVec 2) := by simp [he, he']
    have h := (abs_le.mp (interfaceBoundaryHeight_range n Θ₁ Θ₂ N σ hσ hNB
      (e, 2) (d, 2) hediff hdiff)).2
    dsimp only at h
    linarith
  · intro c hc
    obtain ⟨e, he, he', hec⟩ := vacant_vertical_crossing n Θ₁ Θ₂ N σ hσ c hc
    have hediff : σ e ≠ σ (e + TiltedIsing.unitVec 2) := by simp [he, he']
    have h := (abs_le.mp (interfaceBoundaryHeight_range n Θ₁ Θ₂ N σ hσ hNB
      (e, 2) (d, 2) hediff hdiff)).1
    rw [interfaceTiltedHeight_unit] at hec
    norm_num at hec
    dsimp only at h
    linarith

end TiltedIsing.Impl.Interface

end
