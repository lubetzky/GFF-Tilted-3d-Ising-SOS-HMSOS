-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalVacuumPressure
import TiltedIsing.Impl.RG.CriticalFlowCanonicalFreeDeterminantPressure
public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureGradient
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportVacuumWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal

local instance selectedPressureOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ (ℤ))))

/-- The canonical pressure is near free at the vacuum computed by the
stopped readout on the S-8 member. The ordinary input budget is taken at
the stopped degree weight, using invariance of the vacuum under positive
auxiliary weights. The parameter cap is independent of the support so it can
be fixed before the S-8 trial selection. -/
theorem physicalPacketFive_selectedVacuumPressure_of_separateCaps_and_ordinaryBounds
    {F : Family} (W : CoefficientRgCompactLiquidWeightSet)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (εP : ℝ) (hεP : 0 < εP) :
    ∃ parameterCap > (0 : ℝ), ∀ support > (0 : ℝ), ∃ scaleCap > (0 : ℝ),
      ∀ (S : S8Selection F W),
      S.support.val = support → S.s.val ≤ scaleCap → S.b ≤ parameterCap →
      ∀ (κ ρ c₁ cΓ cGram M : ℝ),
        0 < κ → 0 < ρ → 0 ≤ c₁ → 0 < cGram → cΓ ≤ cGram → 0 ≤ M →
        (25/4 : ℝ) * Real.sqrt cGram ≤ ρ →
        ∀ᶠ β : ℝ in atTop,
        ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hb ξ i y sites,
            let A := movingNativeChart (S.P.O i y)
            let D := physicalNativeShellChart A
            let V := s8NativeKernel hb ξ i y sites hw
            let u := PhysicalT2BulkHistory.state A V
            (∀ j, SourceRGShellBounds D j κ c₁ cΓ (PhysicalT2BulkHistory.shells A V j)) →
            (∀ j, (PhysicalT2BulkHistory.input A V j).normAt κ ρ (infraredScale D.shell j) ≤
              ENNReal.ofReal (M * coefficientRgMovingScale S.Cd S.cd β)) →
            ∀ {g : ℝ}, 0 < g →
              let dispersion := rgDressedFourierDispersion (sourceFastSetup (S.P.fast i) y)
              let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i y V u S.ρ g
              |hmsosCanonicalBulkExponent dispersion Δ - Real.log i.val.a -
                freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)| ≤ εP := by
  obtain ⟨capDet, hCapDet, hDet⟩ := physicalPacketFive_canonicalDeterminant_toFreePressure_on_member W
  refine ⟨min 1 capDet, lt_min one_pos hCapDet, ?_⟩
  intro support hSupport
  obtain ⟨capVac, hCapVac, hVac⟩ :=
    physicalT3_nativeVacuumDensity_small_of_preparedBounds F.D W hL hP support (εP / 2)
      hSupport (half_pos hεP)
  refine ⟨min capDet capVac, lt_min hCapDet hCapVac, ?_⟩
  intro S hSupportEq hs hb κ ρ c₁ cΓ cGram M hκ hρ hc₁ hGram hΓ hM hReserve
  subst support
  let ρ₀ := ρ / (5/4)
  have hρ₀ : 0 < ρ₀ := by dsimp only [ρ₀]; positivity
  have hWeight : (5/4 : ℝ) * ρ₀ = ρ := by dsimp only [ρ₀]; ring
  have hReserve₀ : 4 * ((5/4) * Real.sqrt cGram / ρ₀) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hρ₀]
    dsimp only [ρ₀]
    linarith
  have hY : 0 < S.Y + 1 := by linarith only [S.yNonneg]
  have hDet := hDet S.P (hs.trans (min_le_left ..)) (hb.trans (min_le_right ..))
    S.Cd.property S.cd.property (show 0 < 3 * (S.Y + 1) by positivity) (εP / 2) (half_pos hεP)
  have hVac := hVac S.P (hs.trans (min_le_right ..)) (hb.trans (min_le_left ..))
    κ ρ₀ c₁ cΓ cGram M S.Cd.val S.cd.val hκ hρ₀ hc₁ hGram hΓ hM
    S.Cd.property S.cd.property hReserve₀
  filter_upwards [hDet, hVac] with β hDet hVac
  intro hβ ξ i y sites hy hw A D V u hShell hInput g hg dispersion Δ
  let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
  let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val hξ)
  have hδ : 0 ≤ coefficientRgMovingScale S.Cd S.cd β :=
    mul_nonneg S.Cd.property.le (Real.exp_pos _).le
  have hy' := hy.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ)
  have hChartNorm : physicalChartParameterNorm y.val ≤ 3 * ‖y.val‖ := by
    have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le y.val) 2
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le y.val.2).trans (norm_snd_le y.val)) 2
    have h₃ := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le y.val.2).trans (norm_snd_le y.val)) 2
    unfold physicalChartParameterNorm
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [h₁, h₂, h₃, sq_nonneg ‖y.val‖]
  have hParameter : physicalChartParameterNorm y.val ≤
      (3 * (S.Y + 1)) * coefficientRgMovingScale S.Cd S.cd β := by
    rw [mul_assoc]
    exact hChartNorm.trans (mul_le_mul_of_nonneg_left hy' (by norm_num))
  have hDet := hDet i y hParameter
  have hVac := hVac hβ ξ.val hξ Q i y V u (PhysicalT3ReferenceHistory.generated A V)
    hShell (by simpa only [hWeight] using hInput)
  have hVacEq : Δ = physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i y V u ρ₀ cGram :=
    physicalT3_nativeVacuumDensity_weights_eq _ _ _ S.P i y V u
      (zero_lt_two.trans_le S.rho) hρ₀ hg hGram
  rw [hmsosCanonicalBulkExponent_eq_of_tunedDispersion (sourceFastSetup (S.P.fast i) y)
    dispersion Δ (fun k _ => rgDressedFourierDispersion_projection _ k), hVacEq]
  let p := hmsosTunedDressedPressure (sourceFastSetup (S.P.fast i) y)
  let v := physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i y V u ρ₀ cGram
  let f := freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates i.val)
  change |p + v.re - Real.log i.val.a - f| ≤ εP
  rw [show p + v.re - Real.log i.val.a - f = (p - Real.log i.val.a - f) + v.re by ring]
  exact (abs_add_le _ _).trans
    ((add_le_add hDet ((Complex.abs_re_le_norm v).trans hVac)).trans_eq (add_halves εP))

end TiltedIsing.Impl.RG.Packet3
