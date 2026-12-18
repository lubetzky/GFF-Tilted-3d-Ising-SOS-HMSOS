-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarCharacterExtension
public import TiltedIsing.Impl.RG.ReferencePlanarPeriodizedMarks

/-! # Periodization for subgroup characters

The torus boundary character is specified on the period subgroup.  An ambient
extension exists without choosing a period basis, and the bulk norm controls
the resulting quotient chart uniformly in that character.
-/

public section
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Extend a unit boundary character and apply the planar periodization bound. -/
theorem referencePlanar_periodize_subgroup_character_norm_le
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (χ : AddChar Γ ℂ) (hχ : ∀ x, ‖χ x‖ = 1)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hV : V.FiniteAt κ ρ s) :
    ∃ (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1),
      (∀ x : Γ, θ x = χ x) ∧
      ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κ ρ s hκ hρ hs hV‖ ≤
        V.normAt κ ρ s := by
  obtain ⟨θ, hθ, hext⟩ := referencePlanar_unit_character_extend Γ χ hχ
  exact ⟨θ, hθ, hext, referencePlanar_periodize_norm_le V Γ θ hθ κ ρ s hκ hρ hs hV⟩

end TiltedIsing.Impl.RG
