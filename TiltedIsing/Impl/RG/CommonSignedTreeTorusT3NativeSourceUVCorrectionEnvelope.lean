-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordRawSector
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SectorTransfer
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterTranslation
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionKernelBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootBudget
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Quantitative word reserve for the outer correction alone -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal NNReal

/-- The marked endpoint bound gives geometric mass in the number of labels
for the raw relative sectors at the incoming scale. -/
theorem physicalT3_nativeUV_rawMarkedSector_le_of_outerCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (hd : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1)
    {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) :
    let s := infraredScale O.shell 0
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    let b := 2 * ρ * Real.sqrt s / min 1 c.val
    (∑' z, correctionSectorRow U typ κ ρ s z) ≤
      (4 * B.toReal * (s^2)⁻¹ / (1-b)) * ((σ : ℝ)⁻¹)^m := by
  intro s U b
  have hs : 0 < s := div_pos O.shell.dStar.property (by positivity)
  have hb : 0 ≤ b := div_nonneg (by positivity) (le_min zero_le_one c.property.le)
  let row (n : ℕ) := correctionRelativeSourceMass U (0 : Fin (n+2)) typ κ s
  let scale (n : ℕ) := (s^2)⁻¹ * ρ^(n+2) * (Real.sqrt s)^(n+2)
  let S (n : ℕ) (z : CorrectionPositiveWord n m) := correctionSectorRow U typ κ ρ s ⟨n,z⟩
  let A := 4 * B.toReal * (s^2)⁻¹ * ((σ : ℝ)⁻¹)^m
  have hA : 0 ≤ A := by unfold A; positivity
  have he (n : ℕ) (z : CorrectionPositiveWord n m) : S n z = scale n * row n z := by
    unfold S correctionSectorRow scale row
    rw [initialOutgoingEngineering_eq (n+2) hs]
  have hRows (n : ℕ) := physicalUVCorrection_carryDegree_le_of_markedNorm O V w a c σ hσ B hB hMarked
    hκ hρ hs₁ hScale hV hm typ n
  have hDom (n : ℕ) : (∑' z, S n z) ≤ A * b^n := by
    simp_rw [he, tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left (hRows n).2 (by unfold scale; positivity)).trans ?_
    rw [initialMarkedChildBudget_div_factorial c σ hσ B]
    have hEq : scale n *
        (4 * B.toReal * (2 / min 1 c.val)^(n+2) * ((σ : ℝ)⁻¹)^m) = A * b^(n+2) := by
      simp only [A,b,scale,div_eq_mul_inv,mul_pow]
      ring
    rw [hEq]
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (pow_nonneg hb n)
      (pow_le_one₀ hb hd.le)) hA
  have hSum := allWord_outerSector_summable_of_outerCaps O V w a c σ hσ B hB hMarked
    hκ hρ hs₁ hScale hV hd typ
  change Summable (fun z : Σ n, CorrectionPositiveWord n m => S z.1 z.2) at hSum
  change (∑' z : Σ n, CorrectionPositiveWord n m, S z.1 z.2) ≤ _
  rw [hSum.tsum_sigma]
  calc
    _ ≤ ∑' n, A * b^n :=
      ((summable_sigma_of_nonneg (fun z => correctionSector_nonneg U typ κ hρ.le hs.le z)).mp
        hSum).2.tsum_le_tsum hDom ((summable_geometric_of_lt_one hb hd).mul_left A)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hb hd]; dsimp only [A]; ring

/-- The compensated outer data pay the correction's own scalar and field
rows before the native shell. The geometric source reserve comes from the
raw marked sectors, while the ordinary sector has exactly the kernel norm. -/
theorem physicalT3_nativeUV_correctionEnvelope_of_outerCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (a c : {u : ℝ // 0 < u}) (σ : NNReal) (hσ : 0 < σ)
    (B : ℝ≥0∞) (hB : B < ⊤) (hMarked : firstBulkSourceMarkedNorm w a c σ ≤ B)
    {κ ρ Ci Cg Cp x : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCi : 0 ≤ Ci) (hCg : 0 < Cg)
    (hτ : Real.sqrt Cg / ρ ≤ 1/8) (hSmall : 2*(Ci/Cg)*x < 1)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hSpatial : κ * Real.sqrt (infraredScale O.shell 0) ≤ a.val)
    (hV : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (hGap : (V.normAt κ ρ (infraredScale O.shell 0)).toReal < x)
    (hd : 2 * ρ * Real.sqrt (infraredScale O.shell 0) / min 1 c.val < 1) :
    let s := infraredScale O.shell 0
    let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let U : SourceWord → Raw := fun e => match e with
      | [] => V.value
      | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
    SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Ci Cg Cp →
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧ AllWordPlanarEnvelopeAt g U s A L := by
  intro s g U hG
  let b := 2 * ρ * Real.sqrt s / min 1 c.val
  have hSectors {m : ℕ} (typ : Fin m → Fin 3) :
      Summable (correctionSectorRow U typ κ ρ s) :=
    allWord_outerSector_summable_of_outerCaps O V w a c σ hσ B hB hMarked
      hκ hρ hs₁ hSpatial hV hd typ
  have hOrd : (∑' z, correctionSectorRow U (Fin.elim0 : Fin 0 → Fin 3) κ ρ s z) =
      (V.normAt κ ρ s).toReal :=
    (physicalT2_ordinarySector_of_normAt V κ hρ.le hG.scale_pos hV).2
  have hMark {m : ℕ} (hm : 0 < m) (typ : Fin m → Fin 3) :
      (∑' z, correctionSectorRow U typ κ ρ s z) ≤
        (4 * B.toReal * (s^2)⁻¹ / (1-b)) * ((σ : ℝ)⁻¹)^m :=
    physicalT3_nativeUV_rawMarkedSector_le_of_outerCaps O V w a c σ hσ B hB hMarked
      hκ hρ hs₁ hSpatial hV hd hm typ
  have hConst : 0 ≤ 4 * B.toReal * (s^2)⁻¹ / (1-b) := by
    exact div_nonneg (by positivity) (sub_nonneg.mpr hd.le)
  obtain ⟨hA, hL, hMass, _⟩ := allWord_planarEnvelope_mass_le_of_relativeSectors
    hG hκ hCi hCg hρ hτ hSmall hGap hConst (by positivity : 0 < (σ : ℝ)⁻¹) U
    (vacuumPlanar_absoluteOuterInput_norm_translate O V w hw a c σ hσ (hMarked.trans_lt hB))
    (fun typ => hSectors typ) hOrd.le (fun hm typ => hMark hm typ)
  exact ⟨_, _, hA, hL, hMass⟩

end TiltedIsing.Impl.RG.Packet3
