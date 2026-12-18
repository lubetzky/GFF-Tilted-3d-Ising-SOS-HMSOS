-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYSingletonReceiving
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYDiscAnchor
import TiltedIsing.Impl.RG.DensityPhysicalTrimExterior
import TiltedIsing.Impl.RG.DensityUnitNormalizedTrim
import TiltedIsing.Impl.RG.DensityPhysicalTrimMass
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact
import Mathlib.Tactic

/-! # Absolute disc mass for the physically restored singleton -/

public section

namespace TiltedIsing.Impl.RG

open Packet3 Weak51 Weak51.FiniteWindow.TwoRun

variable {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d)

/-- The normalized singleton trim and the actual prescribed local term
preserve the outgoing disc mass and exterior field. -/
theorem p8YPhysical_singleton_succ_discMass_of_untrimmed :
    ∃ cap > (0 : ℝ), ∀ (hT : T.IsMatched) (j : ℕ) (e : CoefficientRgEdge)
      {κ ρ : ℝ}, 0 < κ → κ ≤ cap → 0 < ρ →
    let B := (packet8NativeRunYPhysical T).toPrimitive
    let K := sourceRGRawNormalize (T.prescription.normalization j)
      (orderedField (B.paired j) (B.sourcePrepared j) [e])
    let t := infraredScale T.native.shell (j + 1)
    let mass (U : Raw) := Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ t 0 z * ‖U z.1 z.2.1 z.2.2‖
    SourceRGRawExteriorField K →
    sourceBilinearMass κ (infraredScale T.native.shell j) (bilinear e K) < ⊤ →
    mass K → mass (B.sourcePrepared (j+1) [e]) ∧ SourceRGRawExteriorField (B.sourcePrepared (j+1) [e]) := by
  obtain ⟨cap, hcap, hTrim⟩ := physicalSourceR_discMass_of_bilinearMass_uniform
  refine ⟨cap, hcap, ?_⟩
  intro hT j e κ ρ hκ hcap hρ B K t mass hExt hBil hMass
  let A := movingNativeChart T.outer
  let D := physicalKernelChart A false
  let U := D.sourceR (j+1) e K
  let V := sourceLocal e (B.source (j+1) e)
  have ht : 0 < t := div_pos T.native.shell.dStar.property (by positivity)
  have hCentered := hmsosSampledSourceDiscMass_center_of_discMass hκ.le hρ ht K (anchor e) hMass
  have hU₀ := hTrim A hκ hcap hρ j e K hExt hBil hCentered
  have hU : mass U := by
    have h := hmsosSampledSourceDiscMass_center_of_discMass hκ.le hρ ht
      (fun n α x => U n α (fun i => x i + anchor e)) (-anchor e) hU₀
    simpa only [mass, add_assoc, neg_add_cancel, add_zero] using h
  have hV : mass V := sourceLocal_discMass_summable e (B.source (j+1) e) κ ρ t
  have hPU := p8YPhysicalPrepared_succ_singleton_of_isMatched T hT j e
  dsimp only at hPU
  rw [← KernelChart.sourceR_normalize] at hPU
  change B.sourcePrepared (j+1) [e] = sourceRGRawAdd U V at hPU
  rw [hPU]
  have hw (z : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight κ ρ t 0 z := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  refine ⟨(hU.add hV).of_nonneg_of_le (fun z => mul_nonneg (hw z) (norm_nonneg _)) ?_, ?_⟩
  · intro z
    simpa only [sourceRGRawAdd, mul_add] using
      mul_le_mul_of_nonneg_left (norm_add_le (U z.1 z.2.1 z.2.2) (V z.1 z.2.1 z.2.2)) (hw z)
  · have hUE : SourceRGRawExteriorField U := D.sourceR_exteriorField (j+1) e K hExt
    have hVE : SourceRGRawExteriorField V := sourceLocal_exteriorField e (B.source (j+1) e)
    constructor
    · intro n α x π
      rw [sourceRGRawAdd, hUE.1 n α x π, hVE.1 n α x π]
      simp only [sourceRGRawAdd, mul_add]
    · intro n α x h
      simp only [sourceRGRawAdd, hUE.2 n α x h, hVE.2 n α x h, add_zero]

end TiltedIsing.Impl.RG
