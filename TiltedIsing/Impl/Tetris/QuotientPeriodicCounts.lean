-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientCorrectCount

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- A quotient-periodic configuration has translated columns, with their vertical coordinate
shifted by the prescribed height offset (Lemma 2.15 [`lem:quotient-one-step`]). -/
theorem quotientConfig_column_period (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods) (x : Square) (z : ℤ) :
    column σ (x + (p.1 : Square)) (z + Q.heightOffset p) = column σ x z := by
  change σ (x.1 + p.1.1, x.2 + p.1.2, z + Q.heightOffset p) = σ (x.1, x.2, z)
  exact hσ p (x.1, x.2, z)

/-- Translating by a physical quotient period shifts all dot levels by one common integer, so
the number of dots on a column is independent of its lift. -/
theorem quotientConfig_dots_period (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods) (x : Square) :
    dots σ (x + (p.1 : Square)) = dots σ x := by
  have hlevels : dotLevels σ (x + (p.1 : Square)) =
      (fun z : ℤ => z + Q.heightOffset p) '' dotLevels σ x := by
    ext z
    constructor
    · intro hz
      refine ⟨z - Q.heightOffset p, ?_, ?_⟩
      · change column σ x (z - Q.heightOffset p) ≠
          column σ x (z - Q.heightOffset p + 1)
        have h0 := quotientConfig_column_period Q σ hσ p x (z - Q.heightOffset p)
        have h1 := quotientConfig_column_period Q σ hσ p x
          (z - Q.heightOffset p + 1)
        have hz0 : z - Q.heightOffset p + Q.heightOffset p = z := by omega
        have hz1 : z - Q.heightOffset p + 1 + Q.heightOffset p = z + 1 := by omega
        change column σ (x + (p.1 : Square)) z ≠
          column σ (x + (p.1 : Square)) (z + 1) at hz
        rw [hz0] at h0
        rw [hz1] at h1
        rw [h0, h1] at hz
        exact hz
      · change z - Q.heightOffset p + Q.heightOffset p = z
        omega
    · rintro ⟨w, hw, rfl⟩
      change column σ (x + (p.1 : Square)) (w + Q.heightOffset p) ≠
        column σ (x + (p.1 : Square)) (w + Q.heightOffset p + 1)
      have h0 := quotientConfig_column_period Q σ hσ p x w
      have h1 := quotientConfig_column_period Q σ hσ p x (w + 1)
      have hlevel : w + Q.heightOffset p + 1 = w + 1 + Q.heightOffset p := by omega
      rw [h0, hlevel, h1]
      simpa [dotLevels] using hw
  unfold dots
  rw [hlevels, Set.ncard_image_of_injective _ (by
    intro a b hab
    exact add_right_cancel hab)]

/-- The two arrow-level sets translate together under a physical quotient period. -/
theorem quotientConfig_arrowLevels_period (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods) (x y : Square) :
    arrowLevels σ (x + (p.1 : Square)) (y + (p.1 : Square)) =
      (fun z : ℤ => z + Q.heightOffset p) '' arrowLevels σ x y := by
  have hcolX := quotientConfig_column_period Q σ hσ p x
  have hcolY := quotientConfig_column_period Q σ hσ p y
  ext z
  constructor
  · intro hz
    refine ⟨z - Q.heightOffset p, ?_, ?_⟩
    · change column σ x (z - Q.heightOffset p) = false ∧
        column σ y (z - Q.heightOffset p) = true
      have hx := hcolX (z - Q.heightOffset p)
      have hy := hcolY (z - Q.heightOffset p)
      have hz0 : z - Q.heightOffset p + Q.heightOffset p = z := by omega
      rw [hz0] at hx hy
      change column σ (x + (p.1 : Square)) z = false ∧
        column σ (y + (p.1 : Square)) z = true at hz
      constructor
      · rw [← hx]
        exact hz.1
      · rw [← hy]
        exact hz.2
    · change z - Q.heightOffset p + Q.heightOffset p = z
      omega
  · rintro ⟨w, hw, rfl⟩
    change column σ (x + (p.1 : Square)) (w + Q.heightOffset p) = false ∧
      column σ (y + (p.1 : Square)) (w + Q.heightOffset p) = true
    rw [hcolX w, hcolY w]
    exact hw

/-- Arrow multiplicities are independent of the chosen lift of a quotient edge orbit. -/
theorem quotientConfig_arrows_period (Q : FiniteTransverseQuotient) (σ : Cube → Bool)
    (hσ : IsQuotientPeriodicConfig Q σ) (p : Q.periods) (x y : Square) :
    arrows σ (x + (p.1 : Square)) (y + (p.1 : Square)) = arrows σ x y := by
  unfold arrows
  rw [quotientConfig_arrowLevels_period Q σ hσ p x y,
    Set.ncard_image_of_injective _ (by
      intro a b hab
      exact add_right_cancel hab)]

end TiltedIsing.Impl.Tetris

end
