-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.ReferenceLatticeDimerBridge
import Mathlib.Tactic

/-! # The C.3 covariance in the sampled momentum chart -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem nativeCutoff_eq_sampled
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ p, G.shell.chi p = GMT17Native.chartProfile (momentumNorm p))
    (j : ℕ) (q : ℝ × ℝ) :
    let P := packet7C3Parameters G
    P.irCutoff (packet7InitialRadius G) j (P.chartInv q) = adaptedInfraredCutoff G j q := by
  intro P
  let D := referenceLatticeOriented G
  let A := referenceLatticeOrientedMatrix G
  have hs : (P.sqrtDisc : ℝ) = Real.sqrt A.det := congrArg Real.sqrt (packet7C3_discriminant_eq G)
  have hNorm : planeNorm (P.chartInv q) = P.sqrtDisc⁻¹ * momentumNorm (D.A q) := by
    rw [← referenceLatticeAdaptedMatrix_apply D]
    change planeNorm (P.chartInv q) =
      P.sqrtDisc⁻¹ * momentumNorm (referenceLatticeMatrixApply A q)
    let v := (-P.alpha2 * q.1 - P.beta2 * q.2, P.alpha1 * q.1 + P.beta1 * q.2)
    change momentumNorm (P.sqrtDisc⁻¹ • v) = _
    have hScale : momentumNorm (P.sqrtDisc⁻¹ • v) =
        P.sqrtDisc⁻¹ * momentumNorm v := momentumNorm_scale v _ (inv_pos.mpr P.sqrtDisc_pos)
    rw [hScale]
    congr 1
    change momentumNorm (-(A 1 0) * q.1 - A 1 1 * q.2, A 0 0 * q.1 + A 0 1 * q.2) = _
    simp [momentumNorm, referenceLatticeMatrixApply, add_comm]
    congr 1
    ring
  rw [← adaptedInfraredCutoff_referenceLatticeOriented G]
  unfold adaptedInfraredCutoff
  have hScale : 0 < infraredScale G.shell j := div_pos G.shell.dStar.property (by positivity)
  have hRescale : momentumNorm ((infraredScale G.shell j)⁻¹ • D.A q) =
      (infraredScale G.shell j)⁻¹ * momentumNorm (D.A q) :=
    momentumNorm_scale (D.A q) _ (inv_pos.mpr hScale)
  rw [map_smul, referenceLatticeOriented_shell_chi, hχ,
    infraredScale_referenceLatticeOriented, hRescale]
  change P.irProfile (packet7InitialRadius G) ((2 : ℝ)^j * planeNorm (P.chartInv q)) = _
  rw [hNorm, packet7C3_irProfile_eq, ← hs]
  congr 1
  unfold infraredScale
  field_simp [P.sqrtDisc_pos.ne', G.shell.dStar.property.ne']

private theorem nativeDispersion_eq_sampled
    (G : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) :
    (packet7C3Parameters G).dispersion
      (packet7C3Chirality (referenceLatticeOrientedFlavor G w)) q =
      linearDispersion G.shell w q := by
  rw [linearDispersion_eq_referenceLatticeGMT20Dispersion_oriented]
  unfold referenceLatticeDimerChirality
  generalize referenceLatticeOrientedFlavor G w = a
  fin_cases a <;>
    simp [packet7C3Chirality, referenceLatticeFlavorChirality,
      GMT20Parameters.dispersion, GMT20Parameters.alphaBar, GMT20Parameters.betaBar,
      packet7C3Parameters, packet7Parameters, gmt20ProjectParameters,
      referenceLatticeGMT20Dispersion]

/-- At the same scalar ratio and on the selected half-scale chart, the
sampled reference covariance is the absorbed C.3 multiplier pulled
back to lattice momentum. The orientation changes the chirality
label but introduces no scalar factor in the multiplier. -/
theorem packet7C3Selected_shellMultiplier_eq_sampled
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
    {b : ℝ} (B : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (j : ℕ) (z : ℕ → ℂ) (w : Fin 2) (q : ℝ × ℝ) :
    let G := packet7C3SelectedChart B i
    let P := packet7C3Parameters G
    P.shellMultiplier (packet7InitialRadius G) j (z j)
      (packet7C3Chirality (referenceLatticeOrientedFlavor G w)) (P.chartInv q) =
      criticalComplexShells G z true j w q := by
  intro G P
  have hχ := packet7C3SelectedChart_profile B i
  have hCut (k : ℕ) : P.irCutoff (packet7InitialRadius G) k (P.chartInv q) =
      adaptedInfraredCutoff G k q := nativeCutoff_eq_sampled G hχ k q
  rw [GMT20Parameters.shellMultiplier, GMT20Parameters.chart_chartInv,
    nativeDispersion_eq_sampled, GMT20Parameters.absorbedShell, GMT20Parameters.irShell,
    hCut, hCut]
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, ite_true,
    adaptedInfraredShellCutoff, div_eq_mul_inv, mul_inv_rev, Complex.ofReal_sub]
  ring

end TiltedIsing.Impl.Reference
