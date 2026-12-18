-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUnitWord
public import TiltedIsing.Impl.RG.DensityTransferWordRescale
import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Tactic

/-! # Uniform incoming mass of the moving local insertion -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- At every depth the divided local birth unit has a single pinned
measure of uniformly bounded mass. Its Fourier test uses the actual
sampled transfer of the local term in the calibrated columns. -/
theorem selectedNativeTransferUnit_rescaledWord_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) (κ ρ : ℝ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (n : ℤ × ℤ),
        let D := packet7C3SelectedChart P i
        let T := packet7InitialRadius D/2*L
        let R := ((2 : ℝ)^j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ [Fact (0 < R*T)],
        let d := (nativeDivisor D g j)⁻¹
        let window : Window := ⟨D, L, hL, 0⟩
        let μ := d ^ (2/2 : ℕ) • VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
          (nativeSourceUnitAtomAmplitude D g j)
        nativeJetMass T κ ρ R R (fun _ => []) μ ≤ C ∧
        finiteWindowTransferWord window (nativePositionLocalPairColors (decide (w = 1)))
          (fun _ => []) (fun _ => n) μ = rescaleEven d (nativeSourceUnitAtTransfer D g w L j n) := by
  let x := s.val / (4*(1+b*s.val))
  have hx : 0 < x := by dsimp [x]; positivity [s.property, P.hb]
  refine ⟨ENNReal.ofReal (ρ^2/(x*s.val)), ENNReal.ofReal_lt_top, ?_⟩
  intro i g w j L hL n D T R hz hRT d window μ
  have hdiv := nativeDivisor_ne_zero_of_stepRatio_le D g j (hz.trans (by norm_num))
  have hR : 0 < R := by dsimp [R]; positivity
  have hσ : x ≤ packet7InitialRadius D/2 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have hΔ : s.val ≤ (packet7C3Parameters D).sqrtDisc := packet7C3SelectedChart_sqrtDisc_ge P i
  constructor
  · change nativeJetMass T κ ρ R R (fun _ => []) μ ≤ _
    rw [show nativeJetMass T κ ρ R R (fun _ => []) μ =
        ENNReal.ofReal (ρ^2/(packet7InitialRadius D/2*(packet7C3Parameters D).sqrtDisc)) from
      nativeSourceUnitAtom_activity D g j hdiv T κ ρ R hR]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg ρ)
      (mul_pos hx s.property) (mul_le_mul hσ hΔ s.property.le (hx.le.trans hσ)))
  · rw [show μ = d ^ (2/2 : ℕ) • VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
      (nativeSourceUnitAtomAmplitude D g j) from rfl, finiteWindowTransferWord_rescale]
    have hWord := finiteWindowTransferWord_nativeSourceUnitAtom window g w j n 1
    simpa only [one_mul, one_smul] using congrArg (rescaleEven d) hWord

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
