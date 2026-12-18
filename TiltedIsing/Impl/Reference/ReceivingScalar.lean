-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingLabelledSeries
public import TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # Scalar normalization on the actual native receiving history -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Under the vacuum guards, the ordinary logarithm stays in positive
field degree at every receiving step. The base guard is imposed before
the coefficientwise UV limit. -/
theorem scalarPart_nativePotential_eq_zero_of_vacua
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    scalarPart (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j L) = 0 := by
  cases j with
  | zero =>
    rw [gmt20NativePotential, gmt20NativeUVRestart]
    simp only [scalarPart, map_sum, map_smul, coord_basis, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    apply Tendsto.limUnder_eq
    apply tendsto_const_nhds.congr'
    exact hUV.mono fun N hN => (scalarPart_logNormalized hN).symm
  | succ k =>
    rw [gmt20NativePotential]
    exact scalarPart_logNormalized (hIR k (Nat.lt_succ_self k))

/-- The actual split ordinary exponent contains no constant field term.
The kinetic term removed before integrating has degree two. -/
theorem scalarPart_nativeReceivingExponent_eq_zero_of_vacua
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    scalarPart (substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))) = 0 := by
  dsimp only
  rw [scalarPart_substitute, gmt20NativeShellInput, scalarPart_rescaleEven, map_sub,
    scalarPart_nativePotential_eq_zero_of_vacua D g L j hUV hIR, scalarPart_localQuadratic, sub_zero]

noncomputable local instance receivingFiniteDimensional (m : ℕ) : FiniteDimensional ℂ (Alg m) :=
  Module.Finite.of_basis (basis m)

noncomputable local instance receivingNormedRing (m : ℕ) : NormedRing (Alg m) :=
  firstSourceFiniteAlgebraNormedRing (Alg m)

/-- At a nonzero receiving vacuum the actual connected interacting
insertion is the sum of the positive ordinary-order labelled cumulants,
provided the cumulant series is absolutely summable. The subtraction of
the zero-field scalar is on the same coefficient before taking the sum. -/
theorem nativeInteractionInsertion_hasSum_cumulants_of_summable
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (V : Alg (irDim (packet7InitialRadius D) L)) (hV : parityMap _ V = V)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0)
    (hW : nativeReceivingVacuum D g L j ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ V)
    let cov := nativeReceivingCovariance D g L j
    let B (r : ℕ) := phiEmbed ((r.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal cov)
      (Fin.lastCases (splitAlg J) (fun _ : Fin r => splitAlg X)))
    Summable (fun r => ‖B r‖) →
    ∀ S : Finset (Fin (4 * irDim c L)),
      HasSum (fun r => (basis _).coord S (B (r+1) - algebraMap ℂ _ (scalarPart (B (r+1)))))
        ((basis _).coord S (nativeInteractionInsertion D g L j V)) := by
  intro c P X J cov B hs S
  have hB (r : ℕ) : PowerSeries.coeff r (markedStepLogSeries (partialWick cov) X J) = B r :=
    coeff_nativeReceiving_markedStepLogSeries_eq_cumulant D g L j V r hV
  have hh := nativeInteractionInsertion_hasSum_of_summable D g L j V hW
    (scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR)
  have hsum : Summable (fun r => ‖PowerSeries.coeff r (markedStepLogSeries (partialWick cov) X J)‖) := by
    simpa only [hB] using hs
  have hhS := hh hsum S
  change HasSum (fun r => (basis _).coord S
    (PowerSeries.coeff (r+1) (markedStepLogSeries (partialWick cov) X J) - algebraMap ℂ _
      (scalarPart (PowerSeries.coeff (r+1) (markedStepLogSeries (partialWick cov) X J))))) _ at hhS
  simpa only [hB] using hhS

end TiltedIsing.Impl.Reference.Packet7R1
