-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalPalmWeights

/-! # Positive Palm density on compact physical slope ranges
§6.2.3 [`sec:hmsos-rooting`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The horizontal-face probabilities stay uniformly positive on any compact
positive physical slope range, §6.2.3 [`sec:hmsos-rooting`]. The bound is independent
of β, the integer periods, and their rational approximations. -/
theorem physicalPalm_probability_lowerBound (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, 0 < β → ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ)/(n : ℕ),((Θ₂ : ℕ) : ℝ)/(n : ℕ)) ∈ K →
      δ ≤ physicalPalmProbability β n Θ₁ Θ₂ := by
  obtain ⟨c,C,_hc,_hc1,hC,hbounds⟩ := compactPositiveSlopes_bounds K hK
  refine ⟨1/(1+2*C),by positivity,?_⟩
  intro β hβ n Θ₁ Θ₂ hslope
  rw [(physicalPalm_probability β hβ n Θ₁ Θ₂).1]
  obtain ⟨_,h₁,h₂⟩ := hbounds _ hslope
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℝ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have ht₂ : (0 : ℝ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  have h₁' : ((Θ₁ : ℕ) : ℝ) ≤ C * (n : ℕ) := (div_le_iff₀ hn).mp h₁
  have h₂' : ((Θ₂ : ℕ) : ℝ) ≤ C * (n : ℕ) := (div_le_iff₀ hn).mp h₂
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h₁' h₂') hn.le
  simp only [physicalHmsosVerticalVolumePeriod,physicalHmsosDiagonalVolumePeriod,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_add]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 1+2*C)
    (by positivity : (0 : ℝ) < (n : ℕ)*((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)))]
  nlinarith

end
end TiltedIsing.Impl.Transfer
