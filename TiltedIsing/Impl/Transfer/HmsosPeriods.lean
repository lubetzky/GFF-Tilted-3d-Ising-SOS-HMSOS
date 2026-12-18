-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Data.PNat.Basic
public import TiltedIsing.Frozen.Defs.HmsosLaw

/-!
# Physical periodic HMSOS heights

Formalization of `eq:physical-hmsos-periods` and its two following sentences,
§6.2.3 [`sec:hmsos-rooting`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

/-- The unrooted class `H_Γ` of integer HMSOS heights with periods `n e₁`, `n e₂`,
windings `Θ₁`, `Θ₂`, and nonincreasing second-coordinate heights
(`eq:physical-hmsos-periods`, §6.2.3 [`sec:hmsos-rooting`]). The frozen `sosHeights` and `hmsosLaw`
are rooted for their probability-law interfaces; this source class has no root condition. -/
def physicalHmsosHeights (n Θ₁ Θ₂ : ℕ+) : Set (ℤ × ℤ → ℤ) :=
  {H | ∀ x : ℤ × ℤ,
    H (x.1 + ((n : ℕ) : ℤ), x.2) = H x - ((Θ₁ : ℕ) : ℤ) ∧
    H (x.1, x.2 + ((n : ℕ) : ℤ)) = H x - ((Θ₂ : ℕ) : ℤ) ∧
    H (x.1, x.2 + 1) ≤ H x}

/-- The occupied-cube configuration associated to an integer height: a cube with lower corner
`x` is occupied precisely when `x₃ < H(x₁,x₂)` (`eq:physical-hmsos-periods`, §6.2.3 [`sec:hmsos-rooting`]). -/
def occupiedCubeConfiguration (H : ℤ × ℤ → ℤ) : ℤ × ℤ × ℤ → Bool :=
  fun x => decide (x.2.2 < H (x.1, x.2.1))

/-- The graph class of periodic physical HMSOS height configurations, with occupied cubes given by
`occupiedCubeConfiguration` (Definition 1.1 [`def:3dIsing`], and `eq:physical-hmsos-periods`,
§6.2.3 [`sec:hmsos-rooting`]). This auxiliary class records the source's column-cut and monotonicity conditions
on the occupied-cube realization. -/
def physicalHmsosConfigurations (n Θ₁ Θ₂ : ℕ+) : Set (ℤ × ℤ × ℤ → Bool) :=
  {σ |
    (∀ c : ℤ × ℤ × ℤ,
      σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = σ c ∧
      σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = σ c) ∧
    ∃ H : ℤ × ℤ → ℤ,
      (∀ x : ℤ × ℤ, ∀ z : ℤ, σ (x.1, x.2, z) = decide (z < H x)) ∧
      (∀ x : ℤ × ℤ, ∀ z : ℤ,
        σ (x.1, x.2 + 1, z) = true → σ (x.1, x.2, z) = true)}

/-- The unrooted periodic and monotone physical height class from `eq:physical-hmsos-periods`,
§6.2.3 [`sec:hmsos-rooting`], identifies after vertical rerooting with the frozen support of
`TiltedIsing.hmsosLaw`. -/
theorem physical_hmsos_periods (n Θ₁ Θ₂ : ℕ+) :
    ∀ H : ℤ × ℤ → ℤ,
      H ∈ physicalHmsosHeights n Θ₁ Θ₂ ↔
        (fun x : ℤ × ℤ => H x - H (0, 0)) ∈
          {h | h ∈ TiltedIsing.sosHeights n Θ₁ Θ₂ ∧
            ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x} := by
  intro H
  constructor
  · intro hH
    constructor
    · constructor
      · simp
      · intro x
        obtain ⟨h₁, h₂, _⟩ := hH x
        constructor <;> dsimp <;> omega
    · intro x
      have hmono := (hH x).2.2
      dsimp
      omega
  · intro hroot
    intro x
    have hperiod := hroot.1.2 x
    have hmono := hroot.2 x
    constructor
    · dsimp at hperiod ⊢
      omega
    constructor
    · dsimp at hperiod ⊢
      omega
    · dsimp at hmono ⊢
      omega

/-- A height is determined by the occupied initial segment in each vertical column. -/
private theorem height_eq_of_cut_eq {a b : ℤ}
    (h : ∀ z : ℤ, decide (z < a) = decide (z < b)) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · have := h a
    simp [hab] at this
  · have := h b
    simp [hba] at this

/-- The period and monotonicity relations of `H_Γ` make its occupied-cube realization an HMSOS
configuration, and every periodic HMSOS height with these windings is represented this way
(`eq:physical-hmsos-periods`, §6.2.3 [`sec:hmsos-rooting`]). -/
theorem physical_hmsos_occupied_configuration (n Θ₁ Θ₂ : ℕ+) :
    ∀ H : ℤ × ℤ → ℤ,
      H ∈ physicalHmsosHeights n Θ₁ Θ₂ ↔
        occupiedCubeConfiguration H ∈ physicalHmsosConfigurations n Θ₁ Θ₂ := by
  classical
  intro H
  constructor
  · intro hH
    refine ⟨?_, H, ?_, ?_⟩
    · intro c
      have hper₁ := (hH (c.1, c.2.1)).1
      have hper₂ := (hH (c.1, c.2.1)).2.1
      constructor
      · change decide (c.2.2 - ((Θ₁ : ℕ) : ℤ) <
          H (c.1 + ((n : ℕ) : ℤ), c.2.1)) =
            decide (c.2.2 < H (c.1, c.2.1))
        rw [hper₁]
        have hprop : c.2.2 - ((Θ₁ : ℕ) : ℤ) <
            H (c.1, c.2.1) - ((Θ₁ : ℕ) : ℤ) ↔
            c.2.2 < H (c.1, c.2.1) := by omega
        exact Bool.decide_congr hprop
      · change decide (c.2.2 - ((Θ₂ : ℕ) : ℤ) <
          H (c.1, c.2.1 + ((n : ℕ) : ℤ))) =
            decide (c.2.2 < H (c.1, c.2.1))
        rw [hper₂]
        have hprop : c.2.2 - ((Θ₂ : ℕ) : ℤ) <
            H (c.1, c.2.1) - ((Θ₂ : ℕ) : ℤ) ↔
            c.2.2 < H (c.1, c.2.1) := by omega
        exact Bool.decide_congr hprop
    · intro x z
      rfl
    · intro x z hz
      simp only [occupiedCubeConfiguration, decide_eq_true_eq] at hz ⊢
      have hmono := (hH x).2.2
      exact lt_of_lt_of_le hz hmono
  · rintro ⟨hperiod, G, hgraph, hmono⟩
    have hgraph' (x : ℤ × ℤ) (z : ℤ) :
        decide (z < H x) = decide (z < G x) := by
      simpa [occupiedCubeConfiguration] using hgraph x z
    have hHG : H = G := by
      funext x
      exact height_eq_of_cut_eq (hgraph' x)
    have hper₁ : ∀ x : ℤ × ℤ,
        G (x.1 + ((n : ℕ) : ℤ), x.2) = G x - ((Θ₁ : ℕ) : ℤ) := by
      intro x
      apply height_eq_of_cut_eq
      intro z
      have hp := (hperiod (x.1, x.2, z + ((Θ₁ : ℕ) : ℤ))).1
      have hp' : occupiedCubeConfiguration H (x.1 + ((n : ℕ) : ℤ), x.2, z) =
          occupiedCubeConfiguration H (x.1, x.2, z + ((Θ₁ : ℕ) : ℤ)) := by
        simpa only [add_sub_cancel_right] using hp
      have hp'' : decide (z < H (x.1 + ((n : ℕ) : ℤ), x.2)) =
          decide (z + ((Θ₁ : ℕ) : ℤ) < H x) := by
        simpa [occupiedCubeConfiguration] using hp'
      rw [hgraph' (x.1 + ((n : ℕ) : ℤ), x.2) z,
        hgraph' x (z + ((Θ₁ : ℕ) : ℤ))] at hp''
      have hcut : (z + ((Θ₁ : ℕ) : ℤ) < G x) =
          (z < G x - ((Θ₁ : ℕ) : ℤ)) := propext (by omega)
      simpa [hcut] using hp''
    have hper₂ : ∀ x : ℤ × ℤ,
        G (x.1, x.2 + ((n : ℕ) : ℤ)) = G x - ((Θ₂ : ℕ) : ℤ) := by
      intro x
      apply height_eq_of_cut_eq
      intro z
      have hp := (hperiod (x.1, x.2, z + ((Θ₂ : ℕ) : ℤ))).2
      have hp' : occupiedCubeConfiguration H (x.1, x.2 + ((n : ℕ) : ℤ), z) =
          occupiedCubeConfiguration H (x.1, x.2, z + ((Θ₂ : ℕ) : ℤ)) := by
        simpa only [add_sub_cancel_right] using hp
      have hp'' : decide (z < H (x.1, x.2 + ((n : ℕ) : ℤ))) =
          decide (z + ((Θ₂ : ℕ) : ℤ) < H x) := by
        simpa [occupiedCubeConfiguration] using hp'
      rw [hgraph' (x.1, x.2 + ((n : ℕ) : ℤ)) z,
        hgraph' x (z + ((Θ₂ : ℕ) : ℤ))] at hp''
      have hcut : (z + ((Θ₂ : ℕ) : ℤ) < G x) =
          (z < G x - ((Θ₂ : ℕ) : ℤ)) := propext (by omega)
      simpa [hcut] using hp''
    have hmonoG : ∀ x : ℤ × ℤ, G (x.1, x.2 + 1) ≤ G x := by
      intro x
      by_contra hnot
      have hlt : G x < G (x.1, x.2 + 1) := by omega
      have hnext : occupiedCubeConfiguration H (x.1, x.2 + 1, G x) = true := by
        rw [hgraph (x.1, x.2 + 1) (G x)]
        simp [hlt]
      have hbase := hmono x (G x) hnext
      rw [hgraph x (G x)] at hbase
      simp at hbase
    subst G
    intro x
    exact ⟨hper₁ x, hper₂ x, hmonoG x⟩

end TiltedIsing.Impl.Transfer

end
