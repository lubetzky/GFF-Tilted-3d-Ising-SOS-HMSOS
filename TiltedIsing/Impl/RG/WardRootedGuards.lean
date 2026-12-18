-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedShellAssembly
import TiltedIsing.Impl.Reference.C3WardTerminalVacuumFactor
import TiltedIsing.Impl.Reference.ReceivingScalar
import Mathlib.Tactic

public section

open Filter

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock

/-- The rooted decomposition uses the same receiving vacua as the
ordinary history. The zero-stop retained vacuum propagates through
the prefix, regardless of the length chosen for this period. -/
theorem rootedWardShellGuards_of_vacua
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : 0 < L) (N : ℕ)
    (hRatio : ∀ j < N, ‖nativeStepRatio D g j‖ ≤ 1/201)
    (hVac : ∀ j < N, nativeReceivingVacuum D g L j ≠ 0) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    (∀ᶠ M : ℤ in atTop, scalarPart (gmt20NativeUVWeight P packet7C3UVProfile c
      packet7Gaussian g L M) ≠ 0) →
    scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V 0 L) (0,0,0)).ordinary ≠ 0 →
    ∀ j < N, RootedWardShellGuards D g L j := by
  intro P c V hUV hInitial
  let a : (ℤ × ℤ) → ℂ := fun _ => 0
  let A := packet7C3WardAbsorbedMarks D g L 1 1 a a
  have hShell (j : ℕ) (hj : j < N) :
      ‖P.scalarRatio (limitLocalValues c (V j))‖ < 1 ∧
      scalarPart (packet7C3WardAbsorbedWeight D g L j (A j)).ordinary ≠ 0 := by
    refine ⟨(hRatio j hj).trans_lt (by norm_num), ?_⟩
    change nativeReceivingVacuum D g L j ≠ 0
    exact hVac j hj
  have hStart : scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance D L 0)
      (V 0 L) (A 0)).ordinary ≠ 0 := by
    simpa only [packet7C3IntegrateMarks] using hInitial
  have hRet := (packet7C3WardRetainedGuards_of_initialVacuum_and_shellGuards D g L hL
    1 1 a a N hUV hStart hShell).2
  intro j hj
  refine ⟨hRatio j hj, scalarPart_nativePotential_eq_zero_of_vacua D g L j hUV
    (fun k hk => hVac k (hk.trans hj)), ?_, hVac j hj, ?_⟩
  · intro u hu
    exact (packet7C3WardEvenIncomings D g L 1 1 a a j u hu).1
  · intro k hk
    have hkN : k ≤ N := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
    have ht := hRet k hkN
    simpa only [packet7C3IntegrateMarks] using ht

end TiltedIsing.Impl.RG.Weak51.WardMerger
