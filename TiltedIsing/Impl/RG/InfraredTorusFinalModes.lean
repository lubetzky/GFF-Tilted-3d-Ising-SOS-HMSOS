-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredTorusBasisGram
public import TiltedIsing.Impl.Grassmann.Berezin
import Mathlib.Tactic

/-! # The finite unnormalized infrared integral

Corollary 5.35 [`cor:infrared-torus`]; the proof of Corollary 5.35 [`cor:infrared-torus`]. The actual two-flavor shifted spectrum
has bounded cardinality at the stopping radius. Its Berezin integral is
a finite polynomial identity valid even when some eigenvalues vanish.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The actual remaining two-flavor spectral modes are bounded at the
stopping radius, uniformly in both shifted boundary characters. -/
theorem infraredTorus_basis_final_two_flavor_modes
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (P : InfraredTorusPeriodBasis Γ) (B n r a : ℝ)
    (hB : 0 ≤ B) (hn : 0 ≤ n) (hr : 0 ≤ r) (hstop : n * r ≤ a)
    (hupper : ∀ x, momentumNorm (P.linear x) ≤ B * n * momentumNorm x)
    (η : Fin 2 → AddChar Γ ℂ)
    (S : Finset (Fin 2 × AddChar ((ℤ × ℤ) ⧸ Γ) ℂ))
    (hS : ∀ z ∈ S, momentumNorm (infraredCharacterMomentum
      (infraredShiftedCharacter Γ (infraredTorusBoundaryExtension P (η z.1)) z.2)) ≤ r) :
    (S.card : ℝ) ≤ 2 * (B * a / Real.pi + 1) ^ 2 := by
  let S₀ := (S.filter (fun z => z.1 = 0)).image Prod.snd
  let S₁ := (S.filter (fun z => z.1 = 1)).image Prod.snd
  have h₀ := infraredTorus_basis_final_modes Γ P B n r a hB hn hr hstop hupper (η 0) S₀ (by
    intro χ hχ
    obtain ⟨⟨flavor, ψ⟩, hz, he⟩ := Finset.mem_image.mp hχ
    have hfl := (Finset.mem_filter.mp hz).2
    have hb := hS (flavor, ψ) (Finset.mem_filter.mp hz).1
    change flavor = 0 at hfl
    change ψ = χ at he
    subst flavor
    subst χ
    exact hb)
  have h₁ := infraredTorus_basis_final_modes Γ P B n r a hB hn hr hstop hupper (η 1) S₁ (by
    intro χ hχ
    obtain ⟨⟨flavor, ψ⟩, hz, he⟩ := Finset.mem_image.mp hχ
    have hfl := (Finset.mem_filter.mp hz).2
    have hb := hS (flavor, ψ) (Finset.mem_filter.mp hz).1
    change flavor = 1 at hfl
    change ψ = χ at he
    subst flavor
    subst χ
    exact hb)
  have hsub : S ⊆ ({0} ×ˢ S₀) ∪ ({1} ×ˢ S₁) := by
    intro z hz
    have hfl : z.1 = 0 ∨ z.1 = 1 := by omega
    rcases hfl with h | h
    · apply Finset.mem_union_left
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h,
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩, rfl⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h,
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, h⟩, rfl⟩⟩
  have hc := Nat.cast_le (α := ℝ).mpr
    ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _))
  simp only [Finset.card_product, Finset.card_singleton, one_mul, Nat.cast_add] at hc
  linarith

/-- The final eigenmodes can be integrated without dividing by their
eigenvalues. This identity holds for all eigenvalues, including zero. -/
theorem infraredTorus_final_unnormalized_integral (N : ℕ) (μ : Fin N → ℂ) :
    Grassmann.berezin N (Grassmann.bilinearExp N (Matrix.diagonal μ)) = ∏ i, μ i := by
  rw [Grassmann.berezin_exp_bilinear, Matrix.det_diagonal]

end TiltedIsing.Impl.RG
