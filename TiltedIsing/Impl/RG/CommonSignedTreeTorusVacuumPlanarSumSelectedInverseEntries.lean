-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedInverse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
import Mathlib.Tactic

/-! # Uniform entries for the spatial inverses at both cutoffs -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Transfer Weak51
open scoped Matrix ContDiff

/-- The Fourier absolute mass bounds every entry of the absorbed full-plane
line, uniformly in the endpoint displacement. -/
theorem vacuumPlanar_selectedAbsorbedEntries_le_of_fourierMass
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (j w : Fin 2) {M : ℝ}
    (h : ((2*Real.pi)^2)⁻¹ * (∫ q,
      ‖physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w q‖ ∂(volume.prod volume)) ≤ M)
    (x : ℝ × ℝ) :
    ‖shellInverseFourierInterpolation (physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w)
      x‖ ≤ M := by
  unfold shellInverseFourierInterpolation
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)) ?_
  simpa only [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one] using h

/-- A point estimate for the two constituent shells controls both unabsorbed
columns. The common inverse reserve then controls the finite absorbed columns. -/
theorem vacuumPlanar_selectedInverseEntries_of_controls
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {κ s C D : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hs₁ : s ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hP : ∀ l m : JetLeg × (ℤ × ℤ),
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l m‖ *
        jetKernelOneStepLineWeight κ s (l.2-m.2) ≤
          C*s^(1+(l.1.2.order+m.1.2.order)))
    (hN : ∀ l m : JetLeg × (ℤ × ℤ),
      ‖(sourceRGShellPairing (movingNativeChart O)
        (adaptedInfraredShellMultiplier (physicalNativeShellChart (movingNativeChart O)) 0)).value l m‖ *
        jetKernelOneStepLineWeight κ (s/2) (l.2-m.2) ≤
          D*(s/2)^(1+(l.1.2.order+m.1.2.order))) (j w : Fin 2) :
    let row (x : ℤ × ℤ) := shellInverseFourierInterpolation
      (fun q => vacuumPlanarSectionDiagonal O j w q * vacuumPlanarSectionJet P w q)
      (rgIntegerDisplacement x)
    let b (x : ℤ × ℤ) := shellInverseFourierInterpolation (vacuumPlanarSectionDiagonal O j w)
      (rgIntegerDisplacement x)
    Summable (fun x => ‖row x‖) → (∑' x, ‖row x‖) ≤ 1/2 →
    (∀ x, ‖b x‖ ≤ C+D) ∧
    ∀ (V : Finset (ℤ × ℤ)) (x y : V),
      ‖((1 + (Matrix.of fun i k : V => row (i.val-k.val)))⁻¹ *ᵥ
        (fun k : V => b (k.val-y.val))) x‖ ≤ 2*(C+D) := by
  intro row b ha hm
  let N := movingNativeChart O
  let gc := movingNativeCorrectionSymbol O
  let gn := adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0
  have hci : Integrable (gc w) (volume.prod volume) :=
    (movingNativeCorrection_regular O w).1.continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_support_adaptedAnnulus O 0 (movingNativeCorrection_regular O w).2)
  have hni : Integrable (gn w) (volume.prod volume) :=
    (adaptedInfraredShellMultiplier_contDiff (physicalNativeShellChart N) 0 w).continuous.integrable_of_hasCompactSupport
      (adaptedInfraredShellMultiplier_hasCompactSupport (physicalNativeShellChart N) 0 w)
  have hc x : ‖shellInverseFourierInterpolation (gc w) (rgIntegerDisplacement x)‖ ≤ C := by
    have he := vacuumPlanarSpatial_line_eq_inverse O gc w JetMultiIndex.zero x
    simp only [jetLegMultiplier_zero, one_mul] at he
    rw [← he]
    have hh := hP ((jetBlackLabel w,JetMultiIndex.zero),x) ((jetWhiteLabel w,JetMultiIndex.zero),0)
    simp only [sub_zero, show JetMultiIndex.zero.order = 0 from rfl, add_zero, pow_one] at hh
    have hw : 1 ≤ jetKernelOneStepLineWeight κ s x :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    exact ((le_mul_of_one_le_right (norm_nonneg _) hw).trans hh).trans
      (mul_le_of_le_one_right hC hs₁)
  have hn x : ‖shellInverseFourierInterpolation (gn w) (rgIntegerDisplacement x)‖ ≤ D := by
    have he := vacuumPlanarSpatial_line_eq_inverse N gn w JetMultiIndex.zero x
    simp only [jetLegMultiplier_zero, one_mul] at he
    rw [← he]
    have hh := hN ((jetBlackLabel w,JetMultiIndex.zero),x) ((jetWhiteLabel w,JetMultiIndex.zero),0)
    simp only [sub_zero, show JetMultiIndex.zero.order = 0 from rfl, add_zero, pow_one] at hh
    have hw : 1 ≤ jetKernelOneStepLineWeight κ (s/2) x :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    exact ((le_mul_of_one_le_right (norm_nonneg _) hw).trans hh).trans
      (mul_le_of_le_one_right hD (by linarith))
  have hb (x : ℤ × ℤ) : ‖b x‖ ≤ C + D := by
    fin_cases j
    · exact (hc x).trans (le_add_of_nonneg_right hD)
    · have he : b x = shellInverseFourierInterpolation (gc w) (rgIntegerDisplacement x) +
          shellInverseFourierInterpolation (gn w) (rgIntegerDisplacement x) := by
        change shellInverseFourierInterpolation (vacuumPlanarSectionDiagonal O 1 w)
          (rgIntegerDisplacement x) = _
        rw [show vacuumPlanarSectionDiagonal O 1 w = fun q => gc w q + gn w q from
          funext (fun q => (vacuumPlanarSectionDiagonal_zero_add_firstShell O w q).symm)]
        let phase (q : ℝ × ℝ) :=
          Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
        have hp : Continuous phase := by unfold phase; fun_prop [momentumPairing]
        have hbdd : ∀ᵐ q ∂(volume.prod volume), ‖phase q‖ ≤ 1 :=
          Filter.Eventually.of_forall fun q => (Complex.norm_exp_I_mul_ofReal _).le
        unfold shellInverseFourierInterpolation
        simp_rw [add_mul]
        rw [integral_add (hci.mul_bdd hp.aestronglyMeasurable hbdd)
          (hni.mul_bdd hp.aestronglyMeasurable hbdd), smul_add]
      exact (he ▸ norm_add_le _ _).trans (add_le_add (hc x) (hn x))
  refine ⟨hb, ?_⟩
  intro V x y
  let e (x : ℤ × ℤ) := (Equiv.neg (ℤ × ℤ)).trans (Equiv.addLeft x)
  have h := vacuumPlanarSpatial_inverseEntries_le_of_rowMass (fun x y => row (x-y))
    (fun x y => b (x-y)) (r := 1/2) (M := C+D) (by norm_num) (by norm_num)
    (add_nonneg hC hD) (fun x => (e x).summable_iff.mpr ha)
    (fun x => ((e x).tsum_eq (fun y => ‖row y‖)).trans_le hm) (fun x y => hb (x-y)) V x y
  convert h using 1
  ring

end TiltedIsing.Impl.RG.Packet3

