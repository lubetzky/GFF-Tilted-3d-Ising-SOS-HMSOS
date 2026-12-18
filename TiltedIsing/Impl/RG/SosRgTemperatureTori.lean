-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgBoundedShape
public import TiltedIsing.Impl.Sos.EnlargedScalesUniformInstance

/-! # Admitted diagonal tori for the SOS provider

§4 [`sec:model-grassmann`]. The physical period basis is shared with HMSOS.
The SOS coefficient scales determine a temperature-dependent
collection within the given compact slope range.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Filter

/-- The diagonal period data for which the native SOS coefficient
scales are available. The lower cutoff also covers the small-pattern
agreement in the native SOS input. -/
def sosRgTemperatureDiagonalTori (K : Set (ℝ × ℝ)) (β : ℝ) (cutoff : ℕ) :
    Set (ℕ+ × ℕ+ × ℕ+) :=
  {p | max 1000 cutoff ≤ (p.1 : ℕ) ∧
    ((p.2.1 : ℝ) / (p.1 : ℝ), (p.2.2 : ℝ) / (p.1 : ℝ)) ∈ K ∧
    Nonempty (SosEnlargedCoefficientScales p.1 p.2.1 p.2.2 β)}

/-- The same collection as generic RG shapes. -/
def sosRgTemperatureTori (K : Set (ℝ × ℝ)) (β : ℝ) (cutoff : ℕ) : Set RGTorusShape :=
  (fun p : ℕ+ × ℕ+ × ℕ+ => hmsosRgTorusShape p.1 p.2.1 p.2.2) ''
    sosRgTemperatureDiagonalTori K β cutoff

/-- The admitted shapes have a bound fixed before the temperature. -/
theorem sosRgTemperatureTori_bounded (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ C : ℝ, 0 < C ∧ ∀ β cutoff T, T ∈ sosRgTemperatureTori K β cutoff → rgTorusShapeNorm T ≤ C := by
  obtain ⟨C, hC, hb⟩ := hmsosRgTorusShape_bounded K hK
  refine ⟨C, hC, ?_⟩
  intro β cutoff T hT
  rcases hT with ⟨⟨n, a, b⟩, h, rfl⟩
  exact hb n a b h.2.1

/-- Every diagonal period in the SOS collection has its shape and its
actual period lattice in the admitted shape collection. -/
theorem sosRgTemperatureTori_contains_diagonal (K : Set (ℝ × ℝ)) (β : ℝ)
    (cutoff : ℕ) (p : ℕ+ × ℕ+ × ℕ+) (hp : p ∈ sosRgTemperatureDiagonalTori K β cutoff) :
    ∃ T ∈ sosRgTemperatureTori K β cutoff,
      T.scale = p.1 ∧ rgPeriodLattice T.basis = diagonalLattice p.1 p.2.1 p.2.2 :=
  ⟨hmsosRgTorusShape p.1 p.2.1 p.2.2, ⟨p, hp, rfl⟩, rfl,
    hmsosRgPeriodBasis_lattice p.1 p.2.1 p.2.2⟩

/-- At every sufficiently large temperature, all sufficiently large
diagonal tori in the compact slope range admit native SOS scales. -/
theorem sosRgTemperatureDiagonalTori_eventually (K : Set (ℝ × ℝ)) (cutoff : ℝ → ℕ) :
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n a b : ℕ+, n₀ ≤ (n : ℕ) →
      ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K →
      (n, a, b) ∈ sosRgTemperatureDiagonalTori K β (cutoff β) := by
  filter_upwards [sosEnlargedScales_eventually_uniform] with β hβ
  obtain ⟨N, hN⟩ := hβ
  refine ⟨max (max 1000 (cutoff β)) N, fun n a b hn hs => ?_⟩
  exact ⟨(le_max_left _ _).trans hn, hs, hN n a b ((le_max_right _ _).trans hn)⟩

/-- A shape admitted at this temperature has a physical presentation
with the scale certificate required by the native SOS coefficients. -/
theorem sosRgTemperatureTori_nativeScales (K : Set (ℝ × ℝ)) (β : ℝ)
    (cutoff : ℕ) (T : RGTorusShape) (hT : T ∈ sosRgTemperatureTori K β cutoff) :
    ∃ n a b : ℕ+, ∃ _B : SosEnlargedCoefficientScales n a b β,
      max 1000 cutoff ≤ (n : ℕ) ∧
      ((a : ℝ) / (n : ℝ), (b : ℝ) / (n : ℝ)) ∈ K ∧
      T.scale = n ∧ rgPeriodLattice T.basis = diagonalLattice n a b := by
  rcases hT with ⟨⟨n, a, b⟩, ⟨hn, hs, ⟨B⟩⟩, rfl⟩
  exact ⟨n, a, b, B, hn, hs, rfl, hmsosRgPeriodBasis_lattice n a b⟩

end TiltedIsing.Impl.RG
