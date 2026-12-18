-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondComparisonTheorem
import TiltedIsing.Impl.Reference.GMT17PrintedSecondTaylorOutgoing
import TiltedIsing.Impl.Reference.GMT17NativeChartOutgoingDivisor
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceReadoutBound
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import Mathlib.Tactic

/-! # Transport of the second checkerboard quartic to the canonical readout -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem canonicalReferenceRawQuartic_eq_complex (D : AdaptedInfraredCutoffData)
    (u z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    canonicalReferenceRawQuartic D u z j =
      criticalComplexPrescribedQuartic D (fun k => (u k : ℂ)) (fun k => (z k : ℂ)) j := by
  simp only [canonicalReferenceRawQuartic, criticalComplexPrescribedQuartic,
    sourceRGAction_localPart_mk, criticalCanonicalReferenceUnrescaled_eq_complex D u z hz j]

private theorem canonicalTaylorShells_on_disc (D : AdaptedInfraredCutoffData) :
    ∃ (C : JetFlowConstants) (b : ℝ), 0 < b ∧ b ≤ 1 / 96 ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ (z : ℕ → ℝ), z 0 = 0 →
      ∀ j, (∀ k ≤ j, |z k| ≤ b) →
        ∀ k ≤ j, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun n => (z n : ℂ)) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ) := by
  obtain ⟨ε, κ, c₁, cΓ, hε, hκ, hc₁, hcΓ, Hshell⟩ :=
    criticalCausalShells_sourceRGShellBounds D
  obtain ⟨c, hc, Hchoose⟩ := @jetFlow_choose_calculus_constants coefficientRgReferenceSampler
  obtain ⟨C, hCκ, hC₁, hCΓ, hC⟩ :=
    Hchoose ⟨min c κ, lt_min hc hκ⟩ (min_le_left c κ) c₁ cΓ hc₁ hcΓ
  refine ⟨C, min ε (1 / 96), lt_min hε (by norm_num), min_le_right _ _, hC, ?_⟩
  intro z hz j hsmall k hk
  rw [← criticalCanonicalReferencePairing_eq_complex D z hz, hC₁, hCΓ]
  have hZ (n : ℕ) : criticalCumulativeNormalization z (n + 1) =
      criticalCumulativeNormalization z n * (1 + z (n + 1)) := rfl
  obtain ⟨T⟩ := (Hshell z (criticalCumulativeNormalization z) hz rfl hZ true j
    (fun n hn => (hsmall n hn).trans (min_le_left _ _)) k hk).1.2
  exact coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le
    (hCκ.trans_le (min_le_right c κ))

private theorem canonicalTaylorRatio_le_disc (D : AdaptedInfraredCutoffData)
    (b : ℝ) (hb : 0 < b) :
    ∃ r > 0, ∀ (j : ℕ) (u : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
      (∀ k ≤ j, |u k| ≤ η) → ∀ k ≤ j + 1,
      |(criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z k| ≤ b := by
  obtain ⟨r₀, A, hr₀, hA, Hratio⟩ := canonicalTaylorRatio_quadratic_prefix D
  let r := min r₀ (min 1 (b / (1 + A)))
  refine ⟨r, lt_min hr₀ (lt_min one_pos (by positivity)), ?_⟩
  intro j u η hη hηr hu k hk
  have hη₁ : η ≤ 1 := hηr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηb : (1 + A) * η ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 1 + A)).mp
      (hηr.trans ((min_le_right _ _).trans (min_le_right _ _)))
  calc
    _ ≤ A * η ^ 2 := Hratio j u η hη (hηr.trans (min_le_left _ _)) hu k hk
    _ ≤ A * η := mul_le_mul_of_nonneg_left (by nlinarith only [mul_nonneg hη (sub_nonneg.mpr hη₁)]) hA
    _ ≤ (1 + A) * η := mul_le_mul_of_nonneg_right (by linarith) hη
    _ ≤ _ := hηb

/-- The raw Taylor readout differs from the terminal prescribed
quartic by a uniformly quadratic error on each fixed chart. -/
theorem canonicalTaylorRawQuartic_sub_le (D : AdaptedInfraredCutoffData) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (j : ℕ) (u : ℕ → ℝ) (η : ℝ), 0 ≤ η → η ≤ r →
        (∀ k ≤ j, |u k| ≤ η) →
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
        ‖canonicalReferenceRawQuartic D u ρ j - (u j : ℂ)‖ ≤ K * η ^ 2 := by
  obtain ⟨C, b, hb, hb', hC, Hshell⟩ := canonicalTaylorShells_on_disc D
  obtain ⟨K, hK, Hread⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C hC
  obtain ⟨r₀, hr₀, Hratio⟩ := canonicalTaylorRatio_le_disc D b hb
  refine ⟨min r₀ C.ε₀, K, lt_min hr₀ C.epsilon_pos, hK.le, ?_⟩
  intro j u η hη hηr hu
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D u)
  have hR k (hk : k ≤ j) : |R.z k| ≤ b :=
    Hratio j u η hη (hηr.trans (min_le_left _ _)) hu k (hk.trans (Nat.le_succ _))
  have hηC : η ≤ C.ε₀ := hηr.trans (min_le_right _ _)
  have huc (k : ℕ) (hk : k ≤ j) : ‖(u k : ℂ)‖ ≤ η := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hu k hk
  have hzc (k : ℕ) (hk : k ≤ j) : ‖(R.z k : ℂ)‖ ≤ 1 / 96 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (hR k hk).trans hb'
  have hQ := (Hread D (fun k => (u k : ℂ)) (fun k => (R.z k : ℂ)) j η
    hη hηC huc hzc (Hshell R.z R.z_zero j hR)).2
  rw [← canonicalReferenceRawQuartic_eq_complex D u R.z R.z_zero j] at hQ
  exact hQ

/-- At shell one the cell quartic, divided by two, and the canonical
Taylor raw quartic differ by at most `K * η ^ 2` on the same quartic prefix. The increment
error is at most four times that bound after the outgoing divisor. -/
theorem chartCalibratedSecond_quartic_transport (D : AdaptedInfraredCutoffData) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
      ∀ (a : ℝ) (h : Hist 1) (u : ℕ → ℝ) (η : ℝ),
        0 ≤ η → η ≤ r → |bareCoordinate a| / 4 ≤ η →
        (∀ k ≤ 1, |u k| ≤ η) → ‖KernelChart.z h‖ ≤ 1 / 2 →
        (∀ ω, ‖(h (Fin.last 1)).1.1 ω‖ ≤ η) →
        (∀ ω k, ‖(h (Fin.last 1)).1.2.1 ω k‖ ≤ η) →
        (h (Fin.last 1)).1.2.2 = 2 * (u 1 : ℂ) →
        let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z
        let L := chartCalibratedSecondCellQuartic D.shell a h
        let Q := canonicalReferenceRawQuartic D u ρ 1
        ‖L / 2 - Q‖ ≤ K * η ^ 2 ∧
        ‖quarticIncrement L (ρ 2 : ℂ) (h (Fin.last 1)).1.2.2 / 2 -
          quarticIncrement Q (ρ 2 : ℂ) (u 1 : ℂ)‖ ≤ 4 * K * η ^ 2 := by
  obtain ⟨r₁, J, hr₁, hJ, Hchart⟩ := chartCalibratedSecond_rawQuartic_le D.shell
  obtain ⟨r₂, T, hr₂, hT, Hcanon⟩ := canonicalTaylorRawQuartic_sub_le D
  obtain ⟨r₃, hr₃, Hratio⟩ := canonicalTaylorRatio_le_disc D (1 / 2) (by norm_num)
  refine ⟨min r₁ (min r₂ r₃), J + T, lt_min hr₁ (lt_min hr₂ hr₃), add_nonneg hJ hT, ?_⟩
  intro a h u η hη hηr ha hu hz hν hv hlast ρ L Q
  have hr₂' := (hηr.trans (min_le_right r₁ _)).trans (min_le_left r₂ r₃)
  have hr₃' := (hηr.trans (min_le_right r₁ _)).trans (min_le_right r₂ r₃)
  have hlastBound : ‖(h (Fin.last 1)).1.2.2‖ ≤ 2 * η := by
    rw [hlast, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hu 1 le_rfl) (by norm_num)
  have hc := Hchart a h η hη (hηr.trans (min_le_left _ _)) ha hz hν hv hlastBound
  rw [hlast, mul_comm (2 : ℂ), mul_div_cancel_right₀ _ (by norm_num)] at hc
  have ht := Hcanon 1 u η hη hr₂' hu
  have hraw : ‖L / 2 - Q‖ ≤ (J + T) * η ^ 2 := calc
    _ ≤ ‖L / 2 - (u 1 : ℂ)‖ + ‖Q - (u 1 : ℂ)‖ := by
          rw [norm_sub_rev Q (u 1 : ℂ)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ J * η ^ 2 + T * η ^ 2 := add_le_add hc ht
    _ = (J + T) * η ^ 2 := by ring
  have hρ : ‖(ρ 2 : ℂ)‖ ≤ 1 / 2 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using Hratio 1 u η hη hr₃' hu 2 le_rfl
  have he : quarticIncrement L (ρ 2 : ℂ) (h (Fin.last 1)).1.2.2 / 2 =
      quarticIncrement (L / 2) (ρ 2 : ℂ) (u 1 : ℂ) := by
    rw [hlast]
    unfold quarticIncrement
    ring
  refine ⟨hraw, ?_⟩
  rw [he]
  have hnorm := chartQuarticIncrement_sub_le_of_outgoingRatios
    (L / 2) Q (ρ 2 : ℂ) (ρ 2 : ℂ) (u 1 : ℂ) hρ hρ
  rw [sub_self, norm_zero, mul_zero, add_zero] at hnorm
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hraw (by norm_num)).trans_eq (by ring))

end TiltedIsing.Impl.Reference.GMT17Printed
