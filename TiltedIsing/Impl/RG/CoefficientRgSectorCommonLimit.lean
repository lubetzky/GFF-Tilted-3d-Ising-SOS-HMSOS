-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorSubsequence
public import TiltedIsing.Impl.RG.CoefficientRgStatementCarriers
import Mathlib.Tactic

/-! # Independence of the prescribed-sector limit from the winding sequence -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology MeasureTheory Lozenge Transfer

/-- With one pressure-law chart and the same limiting density, every
allowed winding sequence has the same canonical limit (Theorem 5.44 [`thm:fixed-sector-limit`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). The limit is selected once before the sequence parameter. -/
theorem coefficientRgSectorCommonLimit_of_subsequenceInputs
    {ι : Type*} (i₀ : ι)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {U : Set (ℝ × ℝ)} {NP : ℕ}
    {data : CoefficientRgCanonicalPressureTailData F hβ hξ U NP}
    {u : ι → ℕ+ → ℝ × ℝ} {P : ι → ℕ+ → Measure PlaneHoneycombMatching}
    {density : Fin 3 → ℝ}
    (h : ∀ i, CoefficientRgSectorSubsequenceInputs data (u i) (P i) density) :
    ∃ (v : ℝ × ℝ) (hv : v ∈ U),
      (∀ k, lozengeOrientationDensity (data.law v hv) k = density k) ∧
      HmsosMixingLozengeLaw (data.law v hv) ∧
      ∀ i, TiltedIsing.ConvergesLocally (fun n => (P i n).map matchingHeight)
        ((data.law v hv).measure.map matchingHeight) := by
  obtain ⟨v, hv, hd, hmix, _⟩ := coefficientRgSectorLocalLimit_of_subsequenceInputs (h i₀)
  refine ⟨v, hv, hd, hmix, fun i => ?_⟩
  obtain ⟨w, hw, hwd, _, hlocal⟩ := coefficientRgSectorLocalLimit_of_subsequenceInputs (h i)
  have hl := (h i₀).equalDensity w v hw hv fun k => (hwd k).trans (hd k).symm
  exact hl ▸ hlocal

/-- The actual pressure volume on a diagonal torus is the site count in
the prescribed-sector theorem (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgCanonicalVolume_eq_torusArea
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hT : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    coefficientRgCanonicalVolume T = (torusArea n Θ₁ Θ₂ : ℝ) := by
  rw [coefficientRgCanonicalVolume, hT]
  exact_mod_cast diagonalTorus_card n Θ₁ Θ₂

/-- The prescribed count divided by the diagonal-torus volume is the
density at the finite winding slopes (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgDiagonalCount_div_volume (n Θ₁ Θ₂ : ℕ+) (i : Fin 3) :
    (coefficientRgDiagonalCounts n Θ₁ Θ₂ i : ℝ) / (torusArea n Θ₁ Θ₂ : ℝ) =
      coefficientRgDensity (((Θ₁ : ℕ) : ℝ) / (n : ℕ)) (((Θ₂ : ℕ) : ℝ) / (n : ℕ)) i := by
  have hn : 0 < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hsum : 0 < (1 : ℝ) + (Θ₁ : ℕ) / (n : ℕ) + (Θ₂ : ℕ) / (n : ℕ) := by positivity
  have hv : 0 < ((n : ℕ) : ℝ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) := by positivity
  fin_cases i <;> simp [coefficientRgDiagonalCounts, coefficientRgDensity, torusArea] <;>
    field_simp [hn.ne', hsum.ne', hv.ne']

/-- Along any positive winding limit, the exact finite orientation counts
per site tend to the prescribed density (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem coefficientRgDiagonalCount_div_volume_tendsto {n Θ₁ Θ₂ : ℕ+ → ℕ+}
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (h : CoefficientRgWindingsConverge n Θ₁ Θ₂ θ₁ θ₂) (i : Fin 3) :
    Tendsto (fun k : ℕ+ => (coefficientRgDiagonalCounts (n k) (Θ₁ k) (Θ₂ k) i : ℝ) /
      (torusArea (n k) (Θ₁ k) (Θ₂ k) : ℝ)) atTop (𝓝 (coefficientRgDensity θ₁ θ₂ i)) := by
  simp only [coefficientRgDiagonalCount_div_volume]
  have hne : (1 : ℝ) + θ₁ + θ₂ ≠ 0 := (by positivity : 0 < 1 + θ₁ + θ₂).ne'
  have hden := ((tendsto_const_nhds (x := (1 : ℝ))).add h.1).add h.2
  fin_cases i
  · exact h.1.div hden hne
  · exact h.2.div hden hne
  · exact tendsto_const_nhds.div hden hne

/-! ## Statement

The index denotes the winding sequence. A single canonical pressure
chart contains the eventual tuned weights of all sequences, and all
sequences have one limiting density. Each sequence yields a cluster law
of that density. Uniqueness within the common chart identifies those
laws and places the limit before the sequence quantifier. The physical
selection of the chart and the central-sector comparison remain inputs.
-/

end TiltedIsing.Impl.RG
