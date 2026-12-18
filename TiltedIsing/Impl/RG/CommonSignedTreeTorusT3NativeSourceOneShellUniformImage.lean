-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellDecay
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingBound
import TiltedIsing.Impl.RG.JetKernelTaylorJetAddition
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import TiltedIsing.Impl.RG.FirstIntegrationFastMajorant
import Mathlib.Tactic

/-! # Uniform image constants for the physical mixed chart comparison -/

public section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Pointwise shell decay with the constants chosen from an inverse-chart cap.
The sampling radius itself is still chosen on the actual chart. -/
theorem sourceRGShellBounds_pointwise_uniform_of_inverseCap
    (I κ : ℝ) (hI : 1 ≤ I) (hκ : 0 < κ) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (k : ℕ) (c₁ cΓ : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
      ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
      SourceRGShellBounds D k κ c₁ cΓ g →
      ∀ (w : Fin 2) (m m' : JetMultiIndex) (x : ℝ × ℝ),
      let s := infraredScale D.shell k
      ‖shellInverseFourierInterpolation (jetShellJetSymbol w (g w) m m') x‖ ≤
        (A * c₁) * s ^ (1 + m.order + m'.order) *
          Real.exp (-a * Real.sqrt (s * momentumNorm x)) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := jetCircularSampling_decay
  let a := min (κ / 2) c
  have ha : 0 < a := lt_min (by positivity) hc
  have haκ : 2 * a ≤ κ := by linarith [min_le_left (κ / 2) c]
  refine ⟨C * (2 * I) ^ 2, a, by positivity, ha, ?_⟩
  intro D hD k c₁ cΓ g hmargin hg w m m' x s
  let L := max 1 ‖jetAdaptedMomentumInverse D‖
  have hL : 1 ≤ L := le_max_left _ _
  have hp : 0 < L := by linarith
  have hLI : L ≤ I := max_le hI hD
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let d := jetEnlargedSamplingRadius D k
  obtain ⟨hd, hchart⟩ := jetEnlargedSamplingRadius_chart D k hmargin
  have he : d = 2 * L * s := by dsimp [d, L, s, jetEnlargedSamplingRadius]; ring
  have hsd : s ≤ d := by
    rw [he]
    exact le_mul_of_one_le_left hs.le (by linarith)
  let f := jetShellJetSymbol w (g w) m m'
  have hf : Continuous f := (((jetLegMultiplier_contDiff _ _).mul
    (jetLegMultiplier_contDiff _ _)).mul (contDiff_infty.mpr (hg.2 w))).continuous
  have hsupport (q : ℂ) (hq : f (q.re, q.im) ≠ 0) : ‖q‖ ≤ d := by
    have hqg : g w (q.re, q.im) ≠ 0 := by
      intro hz
      exact hq (by simp [f, jetShellJetSymbol, hz])
    exact (jetShell_adaptedAnnulus_le_lowRadius D le_rfl q (hg.1.1 w hqg)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨φ, hφ⟩ := jetShell_symbol_lowFunction d f hf hsupport
  have hl (y : ℤ × ℤ) :
      (sourceRGShellPairing D g).value ((jetBlackLabel w, m), y) ((jetWhiteLabel w, m'), 0) =
        φ.value (jetShellSite y) := by
    have hf' : (sourceRGShellPairing D g).value ((jetBlackLabel w, m), y)
        ((jetWhiteLabel w, m'), 0) =
        jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w y := by
      fin_cases w <;> simp [sourceRGShellPairing, jetKernelOneStepShellPairingData,
        jetKernelOneStepShellPairing, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
    rw [hf', jetShellJetSymbol_inverse]
    exact (hφ (y.1, y.2)).symm
  have hsum := S.line_summable (jetBlackLabel w, m) (jetWhiteLabel w, m')
  have hbound : (∑' y : ℤ × ℤ, ‖φ.value (jetShellSite y)‖ *
      jetKernelOneStepLineWeight κ s y) ≤ c₁ * s ^ (m.order + m'.order) / s := by
    simpa only [hl] using S.line_bound (jetBlackLabel w, m) (jetWhiteLabel w, m')
  simp_rw [hl] at hsum
  let z : ℂ := ⟨x.1, x.2⟩
  have h := φ.norm_value_le_weighted_lattice d s κ a C c hd hs hsd le_rfl hchart
    ha.le haκ (min_le_right _ _) hC.le (hdec d hd) hsum z
  rw [show φ.value z = shellInverseFourierInterpolation f x from hφ x] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_)
  calc
    _ = (C * (2 * L) ^ 2 * c₁) * s ^ (1 + m.order + m'.order) *
        Real.exp (-a * Real.sqrt (s * momentumNorm x)) := by
      rw [he, ← jetKernelOneStep_momentumNorm z]
      rw [show 1 + m.order + m'.order = (m.order + m'.order) + 1 by omega, pow_succ]
      field_simp
      ring
    _ ≤ _ := by gcongr

/-- The actual differentiated running shell has a short-lift image
defect with the original scale prefactor and uniform positive reserve. -/
theorem sourceRGShellBounds_shortImage_uniform_of_inverseCap
    (I κ b cstar : ℝ) (hI : 1 ≤ I)
    (hκ : 0 < κ) (hb : 0 < b) (hc : 0 < cstar) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖jetAdaptedMomentumInverse D‖ ≤ I →
    ∀ (Γ : AddSubgroup (ℤ × ℤ)) (P : InfraredTorusPeriodBasis Γ) (N : ℝ), 0 < N →
      (∀ u, b * N * momentumNorm u ≤ momentumNorm (P.linear u)) →
      ∀ (τ : AddChar (ℤ × ℤ) ℂ), (∀ z, ‖τ z‖ = 1) →
      ∀ (k : ℕ) (c₁ cΓ : ℝ) (g : Fin 2 → (ℝ × ℝ) → ℂ),
        ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell k) < Real.pi →
        SourceRGShellBounds D k κ c₁ cΓ g →
        cstar ≤ N * infraredScale D.shell k →
        ∀ (w : Fin 2) (m m' : JetMultiIndex) (x : ℤ × ℤ),
          momentumNorm (x.1, x.2) ≤ b * N / 4 →
          let s := infraredScale D.shell k
          let f := jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (g u)) m m' w
          ‖infraredTorusImageCovariance Γ τ f x - f x‖ ≤
            A * c₁ * s ^ (1 + m.order + m'.order) * Real.exp (-a * Real.sqrt (N * s)) := by
  obtain ⟨C, c, hC, hc', hdec⟩ := sourceRGShellBounds_pointwise_uniform_of_inverseCap I κ hI hκ
  obtain ⟨K, hK, himage⟩ := infraredTorus_short_image_difference_le c b cstar hc' hb hc
  refine ⟨K * C, c / 2 * Real.sqrt (3 * b / 4), mul_pos hK hC, by positivity, ?_⟩
  intro D hD Γ P N hN hlower τ hτ k c₁ cΓ g hm hg hstop w m m' x hx s f
  obtain ⟨S⟩ := hg.1.2
  have hs : 0 < s := S.scale_pos
  have hc₁ : 0 < c₁ := S.line_pos
  let F := shellInverseFourierInterpolation (jetShellJetSymbol w (g w) m m')
  have hf : f = fun z => F (z.1, z.2) := funext (jetShellJetSymbol_inverse g w m m')
  rw [hf]
  exact (himage Γ P N s ((C * c₁) * s ^ (1 + m.order + m'.order))
    hN hs (by positivity) hstop hlower τ hτ F (hdec D hD k c₁ cΓ g hm hg w m m') x hx).trans_eq
    (by ring)

end TiltedIsing.Impl.RG
