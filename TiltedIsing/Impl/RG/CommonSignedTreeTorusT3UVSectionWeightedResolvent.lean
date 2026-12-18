-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusKernel
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedNeumann
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedMass
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartHalfScale
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Tactic

/-! # The weighted `ℓ¹` bound on the plane resolvent of the reduced kernel

At the half-scale `s / 2` of the unabsorbed correction control, the reduced kernel of the member
reserves has `∑ ‖red f z‖ · exp(κ √((s/2) ‖z‖)) ≤ 4 · (16 · Cint) · s` (the row bound with the
distance weight kept). When this is at most `1/2` the Neumann resolvent `ρ_f` of `-red f` has
`∑ exp(κ √((s/2) ‖z‖)) ‖ρ_f z‖ ≤ 2` (weighted Neumann bound by the majorant trick). These are the
weighted inputs to the periodization-image marks of the torus receivers (Plan B). -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51 MeasureTheory

/-- The reduced kernel keeps the half-scale distance weight of the unabsorbed correction control. -/
theorem uvSectionReducedKernel_weighted_l1 (P : PhysicalDispersionSetup)
    (O : AdaptedInfraredCutoffData) {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (hscale : P.s0.val = s) (hy : ‖P.y‖ ≤ s) (f : Fin 2) :
    Summable (fun z : Pt => ‖uvSectionReducedKernel P O f z‖ *
      jetKernelOneStepLineWeight κ (s / 2) z) ∧
      ∑' z : Pt, ‖uvSectionReducedKernel P O f z‖ * jetKernelOneStepLineWeight κ (s / 2) z ≤
        4 * (16 * Cint) * s := by
  let C := movingNativeCorrectionSymbol O
  have hc (w : Fin 2) := movingNativeCorrection_regular O w
  have hj : ‖P.y‖ ≤ P.s0.val := hscale ▸ hy
  have hhalf : P.s0.val = 2 * (s / 2) := by rw [hscale]; ring
  have hci (a : Option (Fin 2)) : Integrable (fun q =>
      jetLegMultiplier (jetWhiteLabel f) (a.elim JetMultiIndex.zero JetMultiIndex.unit) q *
        C f q) (volume.prod volume) :=
    (((jetLegMultiplier_contDiff _ _).continuous).mul (hc f).1.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_support_adaptedAnnulus O 0 (hc f).2).mul_left
  obtain ⟨Ghalf⟩ := movingNativeCorrection_treeShellControl_halfScale Gc
  have h := vacuumPlanarSpatial_compensatedSymbol_weightedMass_of_control O C P Ghalf hhalf hj f
    (hci)
  have hzero : vacuumPlanarSectionDiagonal O 0 = C := rfl
  have hdef : uvSectionReducedKernel P O f = fun x : Pt => shellInverseFourierInterpolation
      (fun q => C f q * (if f = 0 then physicalDispersionJetPlus P q
        else physicalDispersionJetMinus P q)) (rgIntegerDisplacement x) := by
    funext x
    simp only [uvSectionReducedKernel, hzero, vacuumPlanarSectionJet]
  rw [hdef]
  simpa only [hscale] using h

/-- Weighted `ℓ¹` bound on the plane resolvent of the reduced kernel: if the weighted row mass
`4 · (16 · Cint) · s` is at most `1/2`, then `∑ exp(κ √((s/2) ‖z‖)) ‖ρ_f z‖ ≤ 2`. -/
theorem uvSectionResolvent_weighted_l1 (P : PhysicalDispersionSetup)
    (O : AdaptedInfraredCutoffData) {κ s Cint Cgram : ℝ}
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (hscale : P.s0.val = s) (hy : ‖P.y‖ ≤ s) (hr : 4 * (16 * Cint) * s ≤ 1 / 2) (f : Fin 2) :
    Summable (fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z *
      ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖) ∧
      ∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z *
        ‖uvKernelRes (fun z => -uvSectionReducedKernel P O f z) z‖ ≤ 2 := by
  obtain ⟨hs, hb⟩ := uvSectionReducedKernel_weighted_l1 P O Gc hscale hy f
  have hκ := Gc.kappa_nonneg
  have hs2 : 0 ≤ s / 2 := (half_pos Gc.scale_pos).le
  have hsum : Summable fun z : Pt => jetKernelOneStepLineWeight κ (s / 2) z *
      ‖(-uvSectionReducedKernel P O f z : ℂ)‖ := by
    simpa only [norm_neg, mul_comm] using hs
  have hbd : ∑' z : Pt, jetKernelOneStepLineWeight κ (s / 2) z *
      ‖(-uvSectionReducedKernel P O f z : ℂ)‖ ≤ 4 * (16 * Cint) * s := by
    simpa only [norm_neg, mul_comm] using hb
  obtain ⟨h1, h2⟩ := uvKernelRes_weighted_l1
    (w := jetKernelOneStepLineWeight κ (s / 2)) (fun z => one_le_jetKernelOneStepLineWeight hκ z)
    (jetKernelOneStepLineWeight_zero _ _) (fun x y => jetKernelOneStepLineWeight_add_le hκ hs2 x y)
    (a := fun z => -uvSectionReducedKernel P O f z) hsum hbd (by linarith)
  refine ⟨h1, h2.trans ?_⟩
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

