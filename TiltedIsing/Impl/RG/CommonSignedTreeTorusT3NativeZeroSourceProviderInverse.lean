-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProvider
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportVacuumWeights
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGramReserve

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51
open scoped ENNReal FirstSourceGaussianBanach

/-- Retain the support bound on the inverse cutoff used to price the
stopped zero-source comparison. The vacuum density is independent of
the positive Gram weight set by that cutoff. -/
theorem physicalT3_nativeZeroSource_on_member_withInverseGuard
    (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (W : CoefficientRgCompactLiquidWeightSet)
    (support H : ℝ)
    (hSupport : 0 < support) (hH : 0 < H) (hShapeFamily : F.shapeConstant ≤ H) :
    ∃ lo > 0, ∃ κCap I c₁ cΓ : ℝ, 0 < κCap ∧ 1 ≤ I ∧ 16 * support ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
    let cGram := lastMode_physicalShellGramCost H I lo c₁ cΓ
    ∃ cap > 0,
    ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
    (∀ i, s.val ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) →
    (∀ i, b ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) →
    ∀ (κ ρ space M Bseed rate : ℝ) (hκ : 0 < κ) (hρ : 2 ≤ ρ),
    0 < space → κ + space ≤ κCap → 0 ≤ M → 0 ≤ Bseed → 0 < rate →
    16 * Real.sqrt cΓ ≤ ρ → 50 * Real.sqrt cGram ≤ ρ →
    ∀ (Cd cd : ℝ), 0 < Cd → 0 < cd →
    ∃ Cdet A S g Cr Cu Cq K L : ℝ, 0 < Cdet ∧ 0 ≤ A ∧ 0 < S ∧ 0 < g ∧
      S ≤ min (g / 2) (g ^ 2 / 8) ∧ 0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop, let Fβ := F.slice β
    ∀ (hβ : β ∈ Fβ.betaRange) (Nseed : ℕ), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ Fβ.parameterRange)
      (i : W.weights) (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
    let O := P.O i y
    let A₀ := movingNativeChart O
    let D := physicalNativeShellChart A₀
    let δ := coefficientRgMovingScale Cd cd β
    ∀ (V : JetKernel A₀.shell.p)
      (u : (j : ℕ) → KernelState (physicalKernelChart A₀ false) j),
    PhysicalT3ReferenceHistory A₀ V u →
    (∀ j, (PhysicalT2BulkHistory.input A₀ V j).normAt (κ + space) ((5/4) * ρ)
      (infraredScale D.shell j) ≤ ENNReal.ofReal (M * δ)) →
    (∀ {T : RGTorusShape} (hT : T ∈ Fβ.tori), Nseed ≤ T.scale → rgTorusShapeNorm T ≤ H →
      ∀ (G : CoefficientRgSampledPhysicalGrid T), IsUnitTwist G.twist →
      ∃ (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i),
        hf ▸ frame.member = y ∧
        PhysicalT3NativePreparedUVSeed Fβ β ξ hT G frame O (P.cut i) V u
          (ρ := ρ) hκ.le (by linarith) Bseed rate δ) →
    let Δ := physicalT3NativeVacuumDensity Fβ β ξ P i y V u ρ cGram
    let setup := sourceFastSetup (P.fast i) y
    let p := hmsosTunedDressedPressure setup + Δ.re
    let B := Cdet * Real.exp 1
    let c := B⁻¹ * (g ^ 2 / 8)
    let C := 4 * (B * ((A + S) ^ 2 + S) + 1)
    PhysicalT3NativeZeroSourceAt hβ hξ P i y Δ u H lo (2 * lo) 1 Cdet A S g Cd cd Cr Cu Cq K L N₀ ∧
      0 < c ∧ HmsosTunedBulkNormalizationAt hβ hξ i.val N₀ c C p ∧
      HmsosTunedBoundaryProductAt hβ hξ i.val setup N₀ L Cd cd Δ p := by
  obtain ⟨lo, hlo, κCap, I₀, c₁, cΓ, hκCap, hI₀, hc₁, hcΓ, cap, hCap, hProvider⟩ :=
    physicalT3_nativeZeroSource_on_member_of_uvSeed_and_planarBounds F hexistence hparity W support H hSupport hH hShapeFamily
  let I := max I₀ (16 * support)
  have hIle : I₀ ≤ I := le_max_left ..
  have hMono := lastMode_physicalShellGramCost_mono hH (le_refl H)
    (zero_le_one.trans hI₀) hIle hlo le_rfl hc₁.le (cΓ := cΓ)
  refine ⟨lo, hlo, κCap, I, c₁, cΓ, hκCap, hI₀.trans hIle, le_max_right ..,
    hc₁, hcΓ, cap, hCap, ?_⟩
  intro s b P hs hZero hb κ ρ space M Bseed rate hκ hρ hSpace hκle hM hBseed hRate
    hPlanar hGrid Cd cd hCd hcd
  have hGrid₀ := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hMono)
    (by norm_num : (0 : ℝ) ≤ 50)).trans hGrid
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hDet, hA, hU, hg, hSmall, hCr, hCu, hCq, hK, hL, hAt⟩ :=
    hProvider P hs hZero hb κ ρ space M Bseed rate hκ hρ hSpace hκle hM hBseed hRate
      hPlanar hGrid₀ Cd cd hCd hcd
  refine ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hDet, hA, hU, hg, hSmall, hCr, hCu, hCq, hK, hL, hAt.mono ?_⟩
  intro β hAt Fβ hβ N
  obtain ⟨N₀, hN, hAt⟩ := hAt hβ N
  refine ⟨N₀, hN, ?_⟩
  intro ξ hξ i y O X D δ V u hHist hNorm hSeed
  have hOld := hAt ξ hξ i y V u hHist hNorm hSeed
  have hρpos : 0 < ρ := (by norm_num : (0 : ℝ) < 2).trans_le hρ
  have hGram (J : ℝ) : 0 < lastMode_physicalShellGramCost H J lo c₁ cΓ :=
    hcΓ.trans_le (le_max_left ..)
  have hDensity := physicalT3_nativeVacuumDensity_weights_eq Fβ β ξ P i y V u
    hρpos hρpos (hGram I₀) (hGram I)
  dsimp only at hOld ⊢
  rw [← hDensity]
  exact hOld

end TiltedIsing.Impl.RG.Packet3
