-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedGuards
public import TiltedIsing.Impl.Reference.PositionTorusRunGuards

public section

open Filter

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Scalar logarithm summability at one period propagates the native
vacuum guards through the full prescribed horizon at that period. -/
theorem rootedWardShellGuards_of_vacuumLogs
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (N : ℕ)
    (hRatio : ∀ j < N, ‖nativeStepRatio D g j‖ ≤ 1/201) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian (g : ℂ)
    (∀ᶠ M : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c
      packet7Gaussian (g : ℂ) L M) ≠ 0) →
    scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V 0 L) (0,0,0)).ordinary ≠ 0 →
    (∀ j < N, Summable (fun n => ‖scalarPart (stepLogCoefficient
      (nativeReceivingCovariance D (g : ℂ) L j)
      (substitute (gmt20NativeShellInput P c L (nativeStepRatio D (g : ℂ) j) (V j L))) n)‖)) →
    ∀ j < N, RootedWardShellGuards D g L j := by
  intro P c V hUV hInitial hLog
  have hVac (d : ℕ) (hd : d ≤ N) : ∀ j < d, nativeReceivingVacuum D g L j ≠ 0 := by
    induction d with
    | zero => intro j hj; exact (Nat.not_lt_zero _ hj).elim
    | succ d ih =>
      exact nativeReceivingVacuum_ne_zero_succ_of_vacuumLog D g L d hUV
        (ih (Nat.le_of_succ_le hd)) (hLog d (Nat.lt_of_succ_le hd))
  exact rootedWardShellGuards_of_vacua D g L hL N hRatio (hVac N le_rfl) hUV hInitial

end TiltedIsing.Impl.RG.Weak51.WardMerger
