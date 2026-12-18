-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVMomentPlanePairing
public import TiltedIsing.Impl.RG.UVScalarSupportedCompact
public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsOn
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.RG.GaussianUVYNativeBoundCompact
import TiltedIsing.Impl.RG.GaussianUVYNativeLimits
import TiltedIsing.Impl.RG.GaussianUVYNativeCharacterComposition
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Common measured UV discs on the selection -/

public section

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open Filter Set TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped NNReal Topology

/-- The common majorant and finite-cutoff vacuum give the disc clause. Its radius also supports cutoff interchange for every supported pair. -/
theorem selectedUVDiscs_of_compactVacuum {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hVacuum : ∀ {lo hi d₀ : ℝ}, 0 < lo → 0 < d₀ →
      ∃ δ > 0, ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ Icc lo hi →
        d₀ ≤ (packet7C3Parameters D).discriminant → Packet8UVVacuumZeroFree D δ) :
    ∃ R : ℝ≥0, 0 < R ∧ ∀ i (g : ℝ), ‖(g : ℂ)‖₊ < R →
      let D := packet7C3SelectedChart P.hRun.selection.P i
      Nonempty (Disc D g) ∧
      ∀ {cap : ℝ} (J : Fin 2 → Bool → Profile), Packet9FourierSupportedIn cap J →
        ∀ᶠ L in atTop, Tendsto (packet9UVScalarDFAt D g J L) atTop
          (𝓝 (packet9UVScalarAt D g J L)) := by
  let S := P.hRun.selection
  let lo := S.s.val / (4 * (1 + S.b * S.s.val))
  have hlo : 0 < lo :=
    div_pos S.s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg S.P.hb.le S.s.property.le)))
  have hd : 0 < S.s.val ^ 2 := pow_pos S.s.property 2
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg 1000]
  obtain ⟨c, γ, C, hc, hγ, hC, hBound⟩ :=
    packet8UVYBoundAt_on_compact (hi := 1 / 2) hlo hd ε hε hsmall
  obtain ⟨δ, hδ, hVac⟩ := hVacuum (hi := 1 / 2) hlo hd
  obtain ⟨Ruv, hRuv, hUV⟩ :=
    packet9UVScalar_supported_on_compact (hi := 1 / 2) hlo hd ε hε hsmall
  let Rdisc : ℝ≥0 := ⟨min γ δ, (lt_min hγ hδ).le⟩
  have hRdisc : 0 < Rdisc := NNReal.coe_pos.mp (lt_min hγ hδ)
  refine ⟨min Rdisc Ruv, lt_min hRdisc hRuv, ?_⟩
  intro i g hg D
  have hWidth : packet7InitialRadius D / 2 ∈ Icc lo (1 / 2) :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact S.P i).2
  have hΔ : S.s.val ^ 2 ≤ (packet7C3Parameters D).discriminant :=
    packet7W4_selectedChart_discriminant_ge S.P i
  have hg' : ‖(g : ℂ)‖ < min γ δ :=
    NNReal.coe_lt_coe.mpr (hg.trans_le (min_le_left _ _))
  rw [Complex.norm_real, Real.norm_eq_abs] at hg'
  have hCharacter := packet8UVYNativeCharacterReadout_of_step1 D
  obtain ⟨c', hLimits⟩ := packet8UVYLimitsMeasured_of_nativeCharacterReadout D hCharacter c hc
  refine ⟨⟨⟨c, c', γ, C, δ, hC, hBound D hWidth hΔ hCharacter,
    hLimits, hVac D hWidth hΔ, hg'⟩⟩, ?_⟩
  intro cap J hJ
  exact (hUV D hWidth hΔ hJ g (hg.trans_le (min_le_right _ _))).mono fun _ h => h.2

end TiltedIsing.Impl.RG.Weak51.UVPairDraft
