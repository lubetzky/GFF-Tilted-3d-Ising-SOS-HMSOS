-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorComparison

/-! # Cofinality for the canonical law in the central sector -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter

/-- Every sufficiently cold slice of an admissible family with a nonempty
slope set supplies a cofinal sequence of tori for the canonical local limit
in the proof of Theorem 5.39 [`thm:canonical-local-limit`]. -/
theorem coefficientRgCentralSector_cofinal_of_admissible
    (F : Family) (hF : Admissible F) (hK : F.K.Nonempty) :
    ∀ᶠ β : ℝ in atTop, ∃ T : ℕ+ → RGTorusShape,
      (∀ k, T k ∈ (F.D.slice β).tori) ∧
      Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop := by
  obtain ⟨⟨x, y⟩, hxy⟩ := hK
  obtain ⟨hx, hy⟩ := hF.1.2 (x, y) hxy
  filter_upwards [coefficientRgSelectedSectorSequence_nonempty_of_containsDiagonalTori hF.2.2.2]
    with β hβ
  obtain ⟨S⟩ := hβ hxy hx hy
  let D := F.D.slice β
  choose T hT hscale _ using fun k =>
    D.contains_diagonal (S.period k, S.firstWinding k, S.secondWinding k) (S.member k)
  exact ⟨T, hT, by simpa only [hscale] using S.cofinal⟩

end TiltedIsing.Impl.RG.Weak51
