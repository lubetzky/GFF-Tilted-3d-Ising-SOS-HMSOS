-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseRemainder
public import TiltedIsing.Impl.RG.FiniteWindowJointStopEstimates
import all TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
import Mathlib.Tactic

/-! # The vacuum premise of the base contraction from the joint-stop vacua 

The vacuum premise `scalarPart (integrate C_j (shell (U_j 0))) ≠ 0` of
`packet9StagedBaseContraction_of_value` is the vacuum scalar of the history at depth `j + 1`
(`W_{j+1}(0)` is the Gaussian integral of the shell input of `U_j(0)` against `C_j`), hence is
supplied by `Packet9JointStopVacua` for every `j < jointStop`. -/

@[expose] public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.RG
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- **The vacuum scalar of the base vertex is the vacuum scalar of the next history** (PROVEN):
below the joint stop, `integrate C_j (shell (U_j 0)) = W_{j+1}(0)`. -/
theorem stagedBaseVacuum_eq_scalarPart_W (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hj : j < jointStop w) :
    scalarPart (integrate (stagedStepCov w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) =
      scalarPart (W w g F (j + 1) 0) := by
  rw [preparedInput_regular w g F j 0 hj, w_succ_integrate]

/-- **The vacuum premise of the base contraction** (PROVEN): the nonvanishing of the vacuum
scalar of `W_{j+1}(0)` gives the premise `scalarPart (integrate C_j (shell (U_j 0))) ≠ 0` for
`j < jointStop`. -/
theorem stagedBaseVacuum_ne_zero (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hj : j < jointStop w) (hv : scalarPart (W w g F (j + 1) 0) ≠ 0) :
    scalarPart (integrate (stagedStepCov w g j)
      (packet9ShellOfCoordinates (packet9PreparedShellCoordinates w g F j 0))) ≠ 0 := by
  rw [stagedBaseVacuum_eq_scalarPart_W w g F j hj]
  exact hv

/-- **The vacuum premise from `Packet9JointStopVacua`** (PROVEN): at the bare-profile Fourier data
of the consumer, eventually in `L`, for every `0 < L`, eventually in `M`, every `j < jointStop`. -/
theorem stagedBaseVacuum_of_jointStopVacua {D : AdaptedInfraredCutoffData} {u : ℝ} {m : ℕ}
    {J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)} (hVac : Packet9JointStopVacua D u J) :
    ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop, ∀ j < jointStop ⟨D, L, h, M⟩,
      scalarPart (integrate (stagedStepCov ⟨D, L, h, M⟩ u j)
        (packet9ShellOfCoordinates (packet9PreparedShellCoordinates ⟨D, L, h, M⟩ u
          (packet9BareProfileFourier J (packet9InitialDensity D u)) j 0))) ≠ 0 := by
  filter_upwards [hVac] with L hL h
  filter_upwards [hL h] with M hM j hj
  exact stagedBaseVacuum_ne_zero (⟨D, L, h, M⟩ : Window) u
    (packet9BareProfileFourier J (packet9InitialDensity D u)) j hj (hM (j + 1) (Nat.succ_le_of_lt hj))

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
