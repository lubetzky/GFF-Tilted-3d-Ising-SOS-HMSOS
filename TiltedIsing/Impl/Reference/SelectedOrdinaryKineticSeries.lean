-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected
import Mathlib.Tactic

/-! # Signed connected reconstruction of the next native kinetic ratio -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At an arbitrary diagonal slow momentum, the signed connected
coefficient series reconstructs the ordinary native successor. The
readout uses the pre-division output, as required for the next ratio. -/
theorem nativeTwoPoint_succ_hasSum_of_connected
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (w : ℤˣ) (n : ℤ × ℤ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let A := nativeCenteredLogCoefficient D g w L j 0 0
    let R := nativeSourceProbe c L n w w
    Summable (fun k => ‖scalarPart (A k)‖) →
    Summable (fun k => ‖R (A k)‖) →
    HasSum (fun k => R (A k))
      (twoPointKernel c L (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g (j+1) L) n w) := by
  classical
  intro c P A R hVac hPair
  by_cases hn : n ∈ irModes c L
  · let a := irEquiv c L (⟨n,hn⟩,w)
    let S : Finset (Fin (4*irDim c L)) := {phiIdx a false, phiIdx a true}
    have hLt := phiIdx_false_lt_true a
    have hS : S.card = 2 := by simp [S, hLt.ne]
    let f : ℂ := -((L : ℂ)^2)
    have hf : f ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))
    have hR (Y : Alg (irDim c L)) : R Y = f * (basis _).coord S Y := by
      rw [show R Y = twoPointKernel c L Y n w from nativeSourceProbe_eq_twoPointKernel c L n w Y,
        twoPointKernel, dite_eq_left hn]
      simp only [pairCoeff, Module.Basis.coord_apply, a, S, f, mul_neg, neg_mul]
    have hPair' : Summable fun k => ‖(basis _).coord S (A k)‖ := by
      simp only [hR, norm_mul] at hPair
      exact (summable_mul_left_iff (norm_ne_zero_iff.mpr hf)).mp hPair
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j)
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j L))
    let C := nativeReceivingCovariance D g L j
    let Xnext := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g (j+1) L
    have hA (k : ℕ) : A k = stepLogCoefficient C X k := by
      simp only [A, nativeCenteredLogCoefficient, zero_mul, add_zero, mul_one, C, X, P, c]
    simp_rw [hA] at hVac hPair'
    obtain ⟨_, hLog⟩ := stepLog_coord_pair_of_summable C
      (scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR)
      (nativeCenteredExponent_even D g L j) S hS hVac hPair'
    change (basis _).coord S Xnext =
      ∑' k, (basis _).coord S (stepLogCoefficient C X k) at hLog
    simp_rw [← hA] at hLog
    have hEq : R Xnext = ∑' k, R (A k) := by
      simp_rw [hR]
      rw [tsum_mul_left, hLog]
    rw [← nativeSourceProbe_eq_twoPointKernel]
    change HasSum _ (R _)
    rw [hEq]
    exact hPair.of_norm.hasSum
  · have hz (Y : Alg (irDim c L)) : R Y = 0 := by
      rw [show R Y = twoPointKernel c L Y n w from nativeSourceProbe_eq_twoPointKernel c L n w Y,
        twoPointKernel, dite_eq_right hn]
    simp_rw [hz, twoPointKernel, dite_eq_right hn]
    exact hasSum_zero

/-- The actual finite successor's kinetic difference is the sum of the
same difference on each signed connected order. The four mode series
are combined before taking a kinetic norm. -/
theorem nativeKineticTestTwo_succ_hasSum_of_connected
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L) (j : ℕ)
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let A := nativeCenteredLogCoefficient D g 1 L j 0 0
    Summable (fun k => ‖scalarPart (A k)‖) →
    (∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      Summable fun k => ‖nativeSourceProbe c L n 1 1 (A k)‖) →
    HasSum (fun k => nativeKineticTestTwo c L (A k))
      (((finiteLocalValues c L
        (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g (j+1) L)).grad 1).2) := by
  intro c P A hVac hPair
  have h (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :=
    nativeTwoPoint_succ_hasSum_of_connected D g hL j 1 n hUV hIR hVac (hPair n hn)
  have hMesh := (((h (0,0) (by simp)).sub (h (0,-1) (by simp))).add (h (-1,0) (by simp))).sub
    (h (-1,-1) (by simp))
  simpa only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul, finiteLocalValues] using
    hMesh.mul_left ((L : ℂ) / (4 * Real.pi))

/-- The thermodynamic limit of the undivided kinetic mesh reads the
actual successor ratio on the selected continuum trajectory. -/
theorem nativeStepRatio_succ_eq_of_kinetic_limit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (z : ℂ)
    (hz : Tendsto (fun L : ℝ => nativeKineticTestTwo (packet7InitialRadius D) L
      (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g (j+1) L)) atTop (𝓝 z)) :
    nativeStepRatio D g (j+1) = -z / ((packet7C3Parameters D).sqrtDisc : ℂ) := by
  simp_rw [nativeKineticTestTwo_eq_grad] at hz
  change -(limUnder atTop (fun L : ℝ => ((finiteLocalValues (packet7InitialRadius D) L
    (gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g (j+1) L)).grad 1).2)) /
      ((packet7C3Parameters D).sqrtDisc : ℂ) = _
  rw [hz.limUnder_eq]

end TiltedIsing.Impl.Reference.Packet7R1
