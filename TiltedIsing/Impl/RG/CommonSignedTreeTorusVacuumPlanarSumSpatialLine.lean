-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMatrixAbsorption
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOnsiteJet
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellPeriodization
import Mathlib.Tactic

/-! # The compensated spatial line on the actual jet pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Transfer

/-- Convert the selected black row and a white derivative column of
the plane pairing to a single inverse Fourier transform. -/
theorem vacuumPlanarSpatial_line_eq_inverse
    (O : AdaptedInfraredCutoffData) (C : Fin 2 → ℝ × ℝ → ℂ)
    (w : Fin 2) (m : JetMultiIndex) (x : ℤ × ℤ) :
    (sourceRGShellPairing O C).value ((jetBlackLabel w, JetMultiIndex.zero), x)
      ((jetWhiteLabel w, m), 0) =
      shellInverseFourierInterpolation
        (fun q => jetLegMultiplier (jetWhiteLabel w) m q * C w q) (rgIntegerDisplacement x) := by
  have h :
      (sourceRGShellPairing O C).value ((jetBlackLabel w, JetMultiIndex.zero), x)
        ((jetWhiteLabel w, m), 0) =
        jetShellMultiplierJets (fun u => jetShellInverseDensity 1 (C u))
          JetMultiIndex.zero m w x := by
    fin_cases w <;>
      simp [sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing,
        jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]
  rw [h, jetShellJetSymbol_inverse]
  apply congrArg (fun f => shellInverseFourierInterpolation f (rgIntegerDisplacement x))
  funext q
  simp only [jetShellJetSymbol, jetLegMultiplier_zero, one_mul]

/-- The reduced finite denominator uses the inverse transform of the
actual product of the unabsorbed line and the compensating jet. This
holds on each flavour without identifying any operators across meshes. -/
theorem vacuumPlanarSpatial_compensatedLine_eq_inverse
    (O : AdaptedInfraredCutoffData) (C : Fin 2 → ℝ × ℝ → ℂ) (P : PhysicalDispersionSetup)
    (w : Fin 2) (x : ℤ × ℤ)
    (h : ∀ a : Option (Fin 2), Integrable
      (fun q => jetLegMultiplier (jetWhiteLabel w)
        (a.elim JetMultiIndex.zero JetMultiIndex.unit) q * C w q) (volume.prod volume)) :
    (∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P w a *
      (sourceRGShellPairing O C).value ((jetBlackLabel w, JetMultiIndex.zero), x)
        ((jetWhiteLabel w, a.elim JetMultiIndex.zero JetMultiIndex.unit), 0)) =
      shellInverseFourierInterpolation
        (fun q => C w q * (if w = 0 then physicalDispersionJetPlus P q
          else physicalDispersionJetMinus P q)) (rgIntegerDisplacement x) := by
  simp only [vacuumPlanarSpatial_line_eq_inverse]
  let e (q : ℝ × ℝ) :=
    Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
  let f (a : Option (Fin 2)) (q : ℝ × ℝ) :=
    lastMode_compensatingJetCoefficient P w a *
      ((jetLegMultiplier (jetWhiteLabel w) (a.elim JetMultiIndex.zero JetMultiIndex.unit) q *
        C w q) * e q)
  have he : Continuous e := by unfold e; fun_prop [momentumPairing]
  have hi (a : Option (Fin 2)) : Integrable (f a) (volume.prod volume) :=
    ((h a).mul_bdd he.aestronglyMeasurable (Filter.Eventually.of_forall
      (fun _ => (Complex.norm_exp_I_mul_ofReal _).le))).const_mul _
  have hf (q : ℝ × ℝ) : (∑ a, f a q) =
      C w q * (if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q) *
        e q := by
    rw [lastMode_compensatingJet_eq_onsiteSymbol, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [f]
    ring
  unfold shellInverseFourierInterpolation
  simp only [Complex.real_smul]
  rw [show (∫ q, C w q *
    (if w = 0 then physicalDispersionJetPlus P q else physicalDispersionJetMinus P q) *
      e q ∂(volume.prod volume)) = ∫ q, ∑ a, f a q ∂(volume.prod volume) from by simp only [hf],
    integral_finsetSum _ (fun a _ => hi a), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [show f a = (fun q => lastMode_compensatingJetCoefficient P w a *
    ((jetLegMultiplier (jetWhiteLabel w) (a.elim JetMultiIndex.zero JetMultiIndex.unit) q *
      C w q) * e q)) from rfl, integral_const_mul]
  ring

/-- The reduced row is absolutely summable under the unabsorbed jet
line bound. The constant coefficient pays one inverse scale and each
of the two differentiated coefficients pays no inverse scale. -/
theorem vacuumPlanarSpatial_compensatedLine_mass_of_control
    (O : AdaptedInfraredCutoffData) (C : Fin 2 → ℝ × ℝ → ℂ) (P : PhysicalDispersionSetup)
    {κ s Cint Cgram : ℝ}
    (G : JetKernelTreeShellControl (sourceRGShellPairing O C) κ s Cint Cgram) (w : Fin 2) :
    let J (a : Option (Fin 2)) := lastMode_compensatingJetCoefficient P w a
    let m (a : Option (Fin 2)) := a.elim JetMultiIndex.zero JetMultiIndex.unit
    let L (a : Option (Fin 2)) (x : ℤ × ℤ) :=
      (sourceRGShellPairing O C).value ((jetBlackLabel w, JetMultiIndex.zero), x)
        ((jetWhiteLabel w, m a), 0)
    let row (x : ℤ × ℤ) := ∑ a, J a * L a x
    Summable (fun x => ‖row x‖) ∧
      (∑' x, ‖row x‖) ≤ ∑ a, ‖J a‖ * (Cint * s ^ (m a).order / s) := by
  intro J m L row
  have hm (a : Option (Fin 2)) (x : ℤ × ℤ) :
      ‖L a x‖ ≤ ‖L a x‖ * jetKernelOneStepLineWeight κ s x := by
    apply le_mul_of_one_le_right (norm_nonneg _)
    unfold jetKernelOneStepLineWeight
    exact Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))
  have hn (a : Option (Fin 2)) : Summable fun x => ‖L a x‖ :=
    (G.line_summable (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m a)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (hm a)
  have hi (a : Option (Fin 2)) : (∑' x, ‖L a x‖) ≤ Cint * s ^ (m a).order / s := by
    have hs := G.line_summable (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m a)
    refine ((hn a).tsum_le_tsum (hm a) hs).trans ?_
    have hz : JetMultiIndex.zero.order = 0 := rfl
    simpa only [hz, zero_add] using
      G.line_bound (jetBlackLabel w, JetMultiIndex.zero) (jetWhiteLabel w, m a)
  have hsum : Summable (fun x => ∑ a, ‖J a‖ * ‖L a x‖) :=
    summable_sum (fun a _ => (hn a).mul_left _)
  have hle (x : ℤ × ℤ) : ‖row x‖ ≤ ∑ a, ‖J a‖ * ‖L a x‖ := by
    simpa only [row, norm_mul] using norm_sum_le Finset.univ (fun a => J a * L a x)
  have hrow := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hrow, (hrow.tsum_le_tsum hle hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun a _ => (hn a).mul_left _)]
  simp_rw [tsum_mul_left]
  apply Finset.sum_le_sum
  intro a _
  exact mul_le_mul_of_nonneg_left (hi a) (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3

