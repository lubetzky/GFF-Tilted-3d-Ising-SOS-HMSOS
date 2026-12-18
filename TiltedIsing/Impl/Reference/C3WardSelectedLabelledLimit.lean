-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSelectedMixedZeroStop
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters

/-! # The selected C.3 zero-stop bridge with independent chirality labels -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Both chirality labels use the same guarded zero-stop carrier and
the same punctured Fourier tests. The two evaluated Ward symbols
correspond to equal and opposite labels. One radius precedes both
labels and the test profiles. This is the full UV-first limit on the
right of the tested shell comparison in the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]. -/
theorem packet7C3WardSelectedZeroStop_labelledTestedNestedLimit
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (P : GMT20WardTorusParameters) :
    let V := referenceLatticeWardWithGaussianWidth P 1 zero_lt_one
    let A := packet7C3Parameters G
    ∃ ε > (0 : ℝ), ∀ (g : ℝ), ‖(g : ℂ) / (A.discriminant : ℂ)‖ < ε →
      ∀ (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ),
        let φ p := Jhat₁ (A.chart (-p)) * Jhat₂ (A.chart p)
        Continuous φ → HasCompactSupport φ → φ 0 = 0 →
        let W (L : Set.Ici (1 : ℝ)) (N : ℕ) :=
          packet7C3WardZeroStopWeights G g L.val N ω₁ ω₂ Jhat₁ Jhat₂
        let Δ := (A.discriminant : ℂ)
        let n₁ := packet7C3WardInitialDensity G g ω₁
        let n₂ := packet7C3WardInitialDensity G g ω₂
        let b := ((4 * Real.pi : ℝ) : ℂ)
        let τ := -(g : ℂ) / (b * Δ)
        let d p := A.dispersion ω₁ (A.chart p)
        let m p :=
          let v := V.adaptedPotentialFourier p
          if ω₁ = ω₂ then
            (b * Δ * n₁ ^ 2)⁻¹ / (1 - τ ^ 2 * v ^ 2) * (star (d p) / d p)
          else -(τ * v) / ((b * Δ * n₁ * n₂) * (1 - τ ^ 2 * v ^ 2))
        ∃ U : Set.Ici (1 : ℝ) → ℂ,
          (∀ᶠ L in atTop, Tendsto
            (fun N => scalarPart (W L N).1.mixedLog + scalarPart (W L N).2.mixedLog) atTop (𝓝 (U L))) ∧
          Tendsto U atTop (𝓝 ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, φ p * m p)) := by
  intro V A
  obtain ⟨ε₁,hε₁,H₁⟩ := packet7C3WardSelectedZeroStop_testedNestedLimit G hχ P
  obtain ⟨ε₂,hε₂,H₂⟩ := packet7C3WardSelectedZeroStop_mixedTestedNestedLimit G hχ P
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro g hg ω₁ ω₂ Jhat₁ Jhat₂ φ hφ hc hzero W Δ n₁ n₂ b τ d m
  by_cases h : ω₁ = ω₂
  · obtain ⟨U,hUV,hPlane⟩ := H₁ (g : ℂ) (hg.trans_le (min_le_left _ _)) ω₁ Jhat₁ Jhat₂ hφ hc hzero
    refine ⟨U, ?_, ?_⟩
    · simpa only [W, ← h] using hUV
    · simpa only [m, ite_eq_left h] using hPlane
  · have ho : ω₁ = -ω₂ := by
      rcases Int.units_eq_one_or ω₁ with h₁ | h₁ <;> rcases Int.units_eq_one_or ω₂ with h₂ | h₂
      · exact (h (h₁.trans h₂.symm)).elim
      · simp [h₁,h₂]
      · simp [h₁,h₂]
      · exact (h (h₁.trans h₂.symm)).elim
    obtain ⟨U,hUV,hPlane⟩ := H₂ g (hg.trans_le (min_le_right _ _)) ω₂ Jhat₁ Jhat₂ hφ hc hzero
    refine ⟨U, ?_, ?_⟩
    · simpa only [W, ho] using hUV
    · dsimp only [m]
      simp_rw [ite_eq_right h]
      simpa only [n₁, ho] using hPlane

end TiltedIsing.Impl.Reference
