-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticPreparedReadout
public import TiltedIsing.Impl.Reference.C3QuarticLimit
public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import all TiltedIsing.Impl.Reference.C3QuarticSampledShell
import TiltedIsing.Impl.Reference.C3QuarticShellCarry
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorModeGraphHistory
import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
import Mathlib.Tactic

/-! # The prepared local part and covariance on the native history -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
  GMT20Parameters TwoBlock

/-- Split the actual prepared input at the limiting local values. The
quartic leaf has coefficient `a.quartic / (1+z)^2`. The quadratic
leaf is the exact residual after subtracting the scalar kinetic jet.
The identity retains the entire exterior remainder at every period. -/
theorem packet7C3Prepared_eq_localAndRemainder
    (P : GMT20Parameters) (c L : ℝ) (V : Alg (irDim c L)) (a : LocalValues) :
    let z := P.scalarRatio a
    let d (w : ℤˣ) : ℂ × ℂ := (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc)
    gmt20NativeShellInput P c L z V =
      (a.quartic / (1+z)^2) • localQuartic c L +
      (1+z)⁻¹ • localQuadratic c L a.nu (a.grad - d) +
      rescaleEven (1+z)⁻¹ (V - localValuesPolynomial c L a) := by
  intro z d
  let k : LocalValues := ⟨0, d, a.quartic⟩
  let u : LocalValues := ⟨a.nu, a.grad - d, 0⟩
  let K := localQuadratic c L (fun _ => 0) d
  let Q := localQuartic c L
  let R := rescaleEven (m := irDim c L) (1+z)⁻¹
  have hu : localValuesDifference a k = u := by
    simp only [localValuesDifference, k, u, sub_zero, sub_self]
  have hK : localValuesPolynomial c L k = K + a.quartic • Q := rfl
  have hU : localValuesPolynomial c L u = localQuadratic c L a.nu (a.grad - d) := by
    simp only [localValuesPolynomial, u, zero_smul, add_zero]
  have hsplit : V - K =
      a.quartic • Q + localQuadratic c L a.nu (a.grad - d) + (V - localValuesPolynomial c L a) := by
    rw [← hU, ← hu, localValuesPolynomial_difference, hK]
    abel
  change R (V - K) = _
  rw [hsplit, map_add, map_add, map_smul]
  dsimp only [R]
  rw [rescaleEven_of_mem_exteriorPower _ Q (localQuartic_mem_degree_four c L),
    rescaleEven_of_mem_exteriorPower _ (localQuadratic c L a.nu (a.grad - d))
      (localQuadratic_mem_degree_two c L u)]
  simp only [show (4 : ℕ) / 2 = 2 by rfl, show (2 : ℕ) / 2 = 1 by rfl, pow_one,
    smul_smul, div_eq_mul_inv, inv_pow]
  rfl

/-- At any retained mode of a selected chart, the finite native
diagonal covariance is the sampled multiplier times the torus area.
The same chirality and coordinate change identify the dispersions
in the kinetic subtraction. -/
theorem packet7C3Selected_retainedShellSymbols
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
    {b : ℝ} (B : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (L : ℝ)
    (j : ℕ) (z : ℕ → ℂ) (w : Fin 2) (n : ℤ × ℤ) :
    let G := packet7C3SelectedChart B i
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let q := P.modeMomentum L n
    let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G w)
    ∀ hn : n ∈ irModes c L,
      P.shellCovariance c L j (z j) (irEquiv c L (⟨n, hn⟩, ω)) =
        (L : ℂ)^2 * criticalComplexShells G z true j w q ∧
      P.dispersion ω q = linearDispersion G.shell w q := by
  intro G P c q ω hn
  refine ⟨?_, nativeDispersion_eq_sampled G w q⟩
  rw [← packet7C3Selected_shellMultiplier_eq_sampled B i j z w q]
  change P.shellCovariance c L j (z j) (irEquiv c L (⟨n, hn⟩, ω)) =
    (L : ℂ)^2 * P.shellMultiplier c j (z j) ω (P.chartInv (P.chart (adaptedMode L n)))
  simp only [GMT20Parameters.shellCovariance, Equiv.symm_apply_apply, P.chartInv_chart,
    GMT20Parameters.shellMultiplier, GMT20Parameters.modeMomentum]
  ring

/-- The signed increment is the limit of the finite readout of the
actual shell, with terminal normalization and one prepared carry.
The ratios are those of the same native history on both sides. -/
theorem packet7C3Quartic_increment_tendsto_of_localValuesConverge
    (G : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z k := P.scalarRatio (limitLocalValues c (V k))
    LocalValuesConverge c (V j) → LocalValuesConverge c (V (j+1)) →
    Tendsto (fun L =>
      quarticKernel c L (gmt20NativeShellInput P c L (z (j+1)) (V (j+1) L)) -
        quarticKernel c L (gmt20NativeShellInput P c L (z j) (V j L))) atTop
      (𝓝 (packet7C3ComplexQuartic G (j+1) g - packet7C3ComplexQuartic G j g)) := by
  intro P c V z hV hNext
  obtain ⟨q, hq⟩ := hV.2.2.2
  obtain ⟨q', hq'⟩ := hNext.2.2.2
  have hlim k (x : ℂ)
      (hx : Tendsto (fun L => quarticKernel c L (V k L)) atTop (𝓝 x)) :
      packet7C3ComplexQuartic G k g = x / (1+z k)^2 := by
    change (limUnder atTop fun L => quarticKernel c L (V k L)) / (1+z k)^2 = _
    rw [hx.limUnder_eq]
  rw [hlim _ _ hq', hlim _ _ hq]
  apply ((hq'.div_const ((1+z (j+1))^2)).sub (hq.div_const ((1+z j)^2))).congr'
  apply Eventually.of_forall
  intro L
  dsimp only [finiteLocalValues]
  rw [packet7C3QuarticKernel_nativeShellInput, packet7C3QuarticKernel_nativeShellInput]

end TiltedIsing.Impl.Reference
