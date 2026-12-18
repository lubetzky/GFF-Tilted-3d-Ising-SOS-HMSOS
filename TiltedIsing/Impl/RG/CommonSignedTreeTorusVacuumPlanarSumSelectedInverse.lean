-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCutoffs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialInverseBound
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartHalfScale
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Tactic

/-! # The same strict spatial row reserve for both reduced denominators -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Transfer Weak51
open scoped Matrix

/-- At the two cutoffs the reduced row sums are dominated by the
sum of the correction and first-shell line constants. The correction
is measured at the native half-scale for this comparison. -/
theorem vacuumPlanar_selectedInverseRows_of_controls
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (s κ Cint Cgram Cint' Cgram' : ℝ)
    (hscale : P.s0.val = s) (hy : ‖P.y‖ ≤ s)
    (Gc : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    (Gn : JetKernelTreeShellControl
      (sourceRGShellPairing (movingNativeChart O)
        (adaptedInfraredShellMultiplier (physicalNativeShellChart (movingNativeChart O)) 0))
        κ (s/2) Cint' Cgram')
    (hr : 4 * (16 * Cint + Cint') * s ≤ 1/2) (j w : Fin 2) :
    let symbol := fun q => vacuumPlanarSectionDiagonal O j w q * vacuumPlanarSectionJet P w q
    let row (x : ℤ × ℤ) := shellInverseFourierInterpolation symbol (rgIntegerDisplacement x)
    Summable (fun x => ‖row x‖) ∧ (∑' x, ‖row x‖) ≤ 1/2 ∧
      ∀ (V : Finset (ℤ × ℤ)),
        (1 + (Matrix.of fun i k : V => row (i.val-k.val))).det ≠ 0 := by
  intro symbol row
  let N := movingNativeChart O
  let C := movingNativeCorrectionSymbol O
  let H := adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0
  have hc (w : Fin 2) := movingNativeCorrection_regular O w
  have hh := adaptedInfraredShellMultiplier_contDiff (physicalNativeShellChart N) 0 w
  have hj : ‖P.y‖ ≤ P.s0.val := hscale ▸ hy
  have hhalf : P.s0.val = 2*(s/2) := by rw [hscale]; ring
  let aC (x : ℤ × ℤ) := shellInverseFourierInterpolation
    (fun q => C w q * vacuumPlanarSectionJet P w q) (rgIntegerDisplacement x)
  let aH (x : ℤ × ℤ) := shellInverseFourierInterpolation
    (fun q => H w q * vacuumPlanarSectionJet P w q) (rgIntegerDisplacement x)
  have hci (a : Option (Fin 2)) : Integrable (fun q =>
      jetLegMultiplier (jetWhiteLabel w) (a.elim JetMultiIndex.zero JetMultiIndex.unit) q *
        C w q) (volume.prod volume) :=
    (((jetLegMultiplier_contDiff _ _).continuous).mul (hc w).1.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_support_adaptedAnnulus O 0 (hc w).2).mul_left
  have hhi (a : Option (Fin 2)) : Integrable (fun q =>
      jetLegMultiplier (jetWhiteLabel w) (a.elim JetMultiIndex.zero JetMultiIndex.unit) q *
        H w q) (volume.prod volume) :=
    (((jetLegMultiplier_contDiff _ _).continuous).mul (hh.continuous)).integrable_of_hasCompactSupport
      (adaptedInfraredShellMultiplier_hasCompactSupport (physicalNativeShellChart N) 0 w).mul_left
  obtain ⟨Ghalf⟩ := movingNativeCorrection_treeShellControl_halfScale Gc
  have hrowC : Summable (fun x => ‖aC x‖) ∧ (∑' x, ‖aC x‖) ≤ 4*(16*Cint)*s := by
    simpa only [aC,vacuumPlanarSectionJet,hscale] using
      vacuumPlanarSpatial_compensatedSymbol_mass_of_control O C P Ghalf hhalf hj w hci
  have hrowH : Summable (fun x => ‖aH x‖) ∧ (∑' x, ‖aH x‖) ≤ 4*Cint'*s := by
    simpa only [aH,vacuumPlanarSectionJet,hscale] using
      vacuumPlanarSpatial_compensatedSymbol_mass_of_control N H P Gn hhalf hj w hhi
  have hzero : vacuumPlanarSectionDiagonal O 0 = C := rfl
  have hrow : Summable (fun x => ‖row x‖) ∧ (∑' x, ‖row x‖) ≤ 1/2 := by
    fin_cases j
    · exact ⟨hrowC.1, hrowC.2.trans (by nlinarith [Gn.line_pos, Gc.scale_pos])⟩
    · have hprod (F : Fin 2 → ℝ × ℝ → ℂ) (hs : Continuous (F w))
          (hcomp : HasCompactSupport (F w)) (x : ℤ × ℤ) :
          Integrable (fun q => (F w q * vacuumPlanarSectionJet P w q) *
            Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)))
            (volume.prod volume) := by
        have hj' : Continuous (vacuumPlanarSectionJet P w) := by
          unfold vacuumPlanarSectionJet
          split <;> fun_prop [physicalDispersionJetPlus, physicalDispersionJetMinus]
        have he : Continuous (fun q => Complex.exp
            (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))) := by
          fun_prop [momentumPairing]
        exact ((hs.mul hj').mul he).integrable_of_hasCompactSupport hcomp.mul_right.mul_right
      have he (x : ℤ × ℤ) : row x = aC x + aH x := by
        change shellInverseFourierInterpolation
          (fun q => vacuumPlanarSectionDiagonal O 1 w q * vacuumPlanarSectionJet P w q)
          (rgIntegerDisplacement x) = aC x + aH x
        have hs : ∀ q, vacuumPlanarSectionDiagonal O 1 w q = C w q + H w q :=
          fun q => (vacuumPlanarSectionDiagonal_zero_add_firstShell O w q).symm
        simp_rw [hs]
        unfold aC aH shellInverseFourierInterpolation
        simp_rw [add_mul]
        rw [integral_add (hprod C (hc w).1.continuous
          (hasCompactSupport_of_support_adaptedAnnulus O 0 (hc w).2) x)
          (hprod H hh.continuous
            (adaptedInfraredShellMultiplier_hasCompactSupport (physicalNativeShellChart N) 0 w) x),
          smul_add]
      have hle (x : ℤ × ℤ) : ‖row x‖ ≤ ‖aC x‖ + ‖aH x‖ := by
        rw [he x]
        exact norm_add_le _ _
      have hh := hrowC.1.add hrowH.1
      have hs := hh.of_nonneg_of_le (fun x => norm_nonneg _) hle
      refine ⟨hs, (hs.tsum_le_tsum hle hh).trans ?_⟩
      rw [hrowC.1.tsum_add hrowH.1]
      exact (add_le_add hrowC.2 hrowH.2).trans (by linarith)
  refine ⟨hrow.1,hrow.2,?_⟩
  let e (x : ℤ × ℤ) := (Equiv.neg (ℤ × ℤ)).trans (Equiv.addLeft x)
  exact (vacuumPlanar_spatialInverse_tendsto_of_rowMass
    (fun x y => row (x-y)) 0 0 (r := 1/2) (M := 0) (by norm_num) (by norm_num) le_rfl
    (fun x => (e x).summable_iff.mpr hrow.1)
    (fun x => ((e x).tsum_eq (fun y => ‖row y‖)).trans_le hrow.2)
    (by simp) (by simp) (by simp)).1

end TiltedIsing.Impl.RG.Packet3

