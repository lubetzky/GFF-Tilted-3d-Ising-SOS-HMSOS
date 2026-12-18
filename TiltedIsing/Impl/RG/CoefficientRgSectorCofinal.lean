-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsLocalLimit
public import TiltedIsing.Impl.RG.CoefficientRgStatementsWitnesses
import Mathlib.Tactic

/-! # Applying the prescribed-sector limit on an eventual diagonal family -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter Topology Transfer
open scoped Classical

/-- The diagonal-family premise gives eventual membership for every winding
sequence converging to the fixed compact slope set, including sequences
whose ratios are outside the compact set (Definition 4.3 [`def:rg-admissible`]; Theorem 5.1 [`thm:coefficient-rg`]). -/
theorem coefficientRgEventuallyDiagonal_of_containsDiagonalTori
    {F : TemperatureIndexedFamily (ℝ × ℝ)} {K : Set (ℝ × ℝ)}
    (hF : CoefficientRgContainsDiagonalTori F K) :
    ∀ᶠ β : ℝ in atTop, ∀ {θ₁ θ₂ : ℝ}, (θ₁, θ₂) ∈ K →
      ∀ (n Θ₁ Θ₂ : ℕ+ → ℕ+), Tendsto (fun k => (n k : ℕ)) atTop atTop →
      CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
      ∀ᶠ k in atTop, (n k, Θ₁ k, Θ₂ k) ∈ (F.slice β).diagonalTori := by
  obtain ⟨U, hU, h⟩ := hF
  filter_upwards [h] with β hβ
  intro θ₁ θ₂ hθ n Θ₁ Θ₂ hn hΘ
  obtain ⟨n₀, ht⟩ := hβ
  have hUθ : U ∈ 𝓝 (θ₁, θ₂) := mem_nhdsSet_iff_forall.mp hU _ hθ
  have hratio := (hΘ.1.prodMk_nhds hΘ.2).eventually hUθ
  filter_upwards [hn.eventually_ge_atTop n₀, hratio] with k hk hrat
  exact ht (n k) (Θ₁ k) (Θ₂ k) hk hrat

/-- A diagonal sector limit on sequences of member tori applies to a
sequence that agrees with the sector laws eventually. The finite initial
indices can be replaced by one member torus without affecting the limit
(Theorem 5.1 [`thm:coefficient-rg`]; Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgSectorLocalLimit_of_eventualDiagonal
    (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
    {θ₁ θ₂ : ℝ} (hξ : (θ₁, θ₂) ∈ F.parameterRange)
    (ν : StationaryErgodicLozengeLaw)
    (hlim : CoefficientRgPrescribedSectorLocalLimit F hβ θ₁ θ₂ hξ ν)
    (n Θ₁ Θ₂ : ℕ+ → ℕ+)
    (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hΘ : CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (hdiag : ∀ᶠ k in atTop, (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori)
    (P : ℕ+ → Measure (ℤ × ℤ → ℤ))
    (hP : ∀ᶠ k in atTop,
      ∀ (hd : (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori)
        (hk : ∃ M : RGTorusPerfectEdgeMatching
            (coefficientRgSelectedDiagonalTorus F (n k) (Θ₁ k) (Θ₂ k) hd),
          rgTorusPerfectMatchingOrientationCounts M =
            coefficientRgDiagonalCounts (n k) (Θ₁ k) (Θ₂ k)),
        P k = coefficientRgSelectedDiagonalSectorHeightMeasure F hβ hξ
          (n k) (Θ₁ k) (Θ₂ k) hd hk) :
    TiltedIsing.ConvergesLocally P (hmsosDiagonalHeightLaw ν : Measure (ℤ × ℤ → ℤ)) := by
  obtain ⟨a, ha⟩ := hdiag.exists
  let k' (k : ℕ+) := if (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori then k else a
  have hmember (k) : (n (k' k), Θ₁ (k' k), Θ₂ (k' k)) ∈ F.diagonalTori := by
    by_cases hk : (n k, Θ₁ k, Θ₂ k) ∈ F.diagonalTori <;> simp [k', hk, ha]
  have hsame : ∀ᶠ k in atTop, k' k = k :=
    hdiag.mono fun k hk => if_pos hk
  have hcofinal : Tendsto k' atTop atTop := tendsto_id.congr' (hsame.mono fun _ hk => hk.symm)
  obtain ⟨hk, hl⟩ := hlim (n ∘ k') (Θ₁ ∘ k') (Θ₂ ∘ k') hmember (hn.comp hcofinal)
      ⟨hΘ.1.comp hcofinal, hΘ.2.comp hcofinal⟩
  intro A η
  apply (hl A η).congr'
  filter_upwards [hsame, hP] with k hsamek hPk
  have hreplace (j : ℕ+) (hj : j = k)
      (hd : (n j, Θ₁ j, Θ₂ j) ∈ F.diagonalTori)
      (hw : ∃ M : RGTorusPerfectEdgeMatching
          (coefficientRgSelectedDiagonalTorus F (n j) (Θ₁ j) (Θ₂ j) hd),
        rgTorusPerfectMatchingOrientationCounts M =
          coefficientRgDiagonalCounts (n j) (Θ₁ j) (Θ₂ j)) :
      P k = coefficientRgSelectedDiagonalSectorHeightMeasure F hβ hξ
        (n j) (Θ₁ j) (Θ₂ j) hd hw := by
    subst j
    exact hPk hd hw
  rw [hreplace (k' k) hsamek (hmember k) (hk k)]
  rfl

/-! ## Statement

The diagonal-family premise supplies a neighbourhood of the compact slope
set, a large-temperature regime and a lower period threshold. The limit
slope is in that neighbourhood, so the convergent ratio pair and diverging
period eventually meet both constraints. The second helper applies the
exact prescribed-sector limit to the same sequence of large tori, with the
finite initial portion filled from the same family. The eventual identity
of the actual height laws is its remaining physical input.
-/

end TiltedIsing.Impl.RG
