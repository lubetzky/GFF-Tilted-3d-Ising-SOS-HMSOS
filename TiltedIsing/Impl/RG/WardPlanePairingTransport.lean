-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAdaptedTest
public import TiltedIsing.Impl.Reference.C3WardCalibratedAnalytic
import TiltedIsing.Impl.RG.ReferenceLatticeWardWidthParameters
import Mathlib.Tactic

/-! # Pairing of the selected Ward plane limit in native momenta -/

public section

open MeasureTheory TiltedIsing.Impl.Reference
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51

/-- The Ward plane value in the proof of Proposition 5.50 [`thm:sharp-source-flow`] has the native 
pairing on each supported test. The mixed coefficient uses the two
initial densities and is fixed before the test and the second label. -/
theorem packet8WardTestedPlaneValue_eq_pairing
    (D : AdaptedInfraredCutoffData) (P : GMT20WardTorusParameters) (g : ℝ) :
    ∃ κ : Bool → ℂ, ∀ (a b : Bool) {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ}
      {J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)},
      Packet8WardTestProfiles U ψ J₁ J₂ →
      packet7C3WardTestedPlaneValue D P (packet8ChiralitySign a) (packet8ChiralitySign b)
        (fun p => packet8ProfileFourier J₁ ((packet7C3Parameters D).chart (-p)) *
          packet8ProfileFourier J₂ ((packet7C3Parameters D).chart p)) (g : ℂ) =
        packet8PlanePairing ψ (packet8WardMultiplier D g κ a b) := by
  let A := packet7C3Parameters D
  let n (w : Bool) := packet9InitialDensity D g (packet8ChiralitySign w)
  let B : ℂ := 4 * (Real.pi : ℂ) * (A.discriminant : ℂ)
  refine ⟨fun a => -(B * n a * n (!a))⁻¹, ?_⟩
  intro a b U ψ J₁ J₂ h
  obtain ⟨_, _, _, _, _, hPair⟩ := packet8WardAdaptedTest_of_profiles A h
  rw [← hPair]
  unfold packet7C3WardTestedPlaneValue
  dsimp only
  apply congrArg (fun v : ℂ => (((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * v)
  apply integral_congr_ae
  filter_upwards with p
  have hv : (referenceLatticeWardWithGaussianWidth P 1 zero_lt_one).adaptedPotentialFourier p =
      (packet8WardGaussian A (A.chart p) : ℂ) := by
    rw [referenceLatticeWardWithGaussianWidth_hasWidth P 1 zero_lt_one p,
      packet8WardGaussian, A.chartInv_chart]
    simp [referenceLatticeWardGaussianWidthWeight]
    congr 1
    ring
  simp only [hv, packet7C3WardInitialDensity_real]
  cases a <;> cases b <;>
    simp [packet8WardMultiplier, packet8ChiralitySign, packet8WardSame, packet8WardMixed,
      div_eq_mul_inv, mul_inv_rev, B, n, A, packet9InitialDensity,
      GMT20Parameters.tau, Complex.ofReal_mul] <;> ring <;> simp

end TiltedIsing.Impl.RG.Weak51
