-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowSourceBlocks
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPilotHistory

/-! # The physical prepared base on the common ordinary history -/

public section

open Filter
open scoped SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann

/-- On the selected disc the full prepared base coordinates are those of the
ordinary history at the physical period. This uses the signed UV seed
identification and the same prescribed ratio in each subsequent shell. -/
theorem selectedFiniteWindow_preparedBase_eq_ordinary_on_disc
    {W₀ : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W₀ support s b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ d > (0 : ℝ), ∀ (i : W₀.weights × DressedSourceParameter s.val b)
      (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨D, L, hL, M⟩
        ∀ {m : ℕ} (F : Fourier m) (j : ℕ), j < jointStop w →
          packet9PreparedShellCoordinates w g F j 0 =
            fun u => (basis _).coord u (gmt20NativeShellInput (packet7C3Parameters D)
              (packet7InitialRadius D) L (zAt w g j) (ordinary w g j L)) := by
  obtain ⟨d, hd, hDisc⟩ := selectedFiniteWindow_pilotZero_eq_ordinary_on_disc P ε hε hsmall
  refine ⟨d, hd, fun i g hg => (hDisc i g hg).mono fun L hL' hL =>
    (hL' hL).mono fun M hHist => ?_⟩
  intro w m F j hj
  let J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := Fin.elim0
  have hEqual (k : ℕ) : W w g F k 0 = packet9PilotAmplitudeHistory w g J 0 k := by
    induction k with
    | zero =>
      have h := packet9PilotUVModeWeight_allModes_eq_W_zero w g J (0 : Fin 0 → ℂ)
      change packet9PilotAmplitudeHistory w g J 0 0 =
        W w g (packet9BareProfileFourier J (packet9InitialDensity w.D g)) 0 0 at h
      rw [h]
      simp only [W, gmt20SignedUVWeight_zero]
    | succ k ih =>
      simp only [W, packet9PilotAmplitudeHistory, ih]
  have hOrd : logNormalized (packet9PilotAmplitudeHistory w g J 0 j) = ordinary w g j w.L :=
    (hHist J).2 j
  funext u
  simp only [packet9PreparedShellCoordinates, ite_eq_left hj, hEqual, hOrd] <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
