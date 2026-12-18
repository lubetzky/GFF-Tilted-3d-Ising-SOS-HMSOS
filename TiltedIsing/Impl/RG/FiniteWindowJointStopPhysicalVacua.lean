-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowJointStopEstimates
public import TiltedIsing.Impl.RG.FiniteWindowShellReadout
public import TiltedIsing.Impl.RG.FiniteWindowHistoryModeBridge
import all TiltedIsing.Impl.Reference.SelectedOrdinarySuccessor
import TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.RG.DressedReferenceParity
import Mathlib.Tactic

/-! # Physical vacua through the joint stop from summable vacuum logarithms 

The vacuum scalar `Z_j = scalarPart (W w u F j 0)` of the finite-window history satisfies
`Z_{j+1} = scalarPart (partialWick C_j (expTrunc (substitute U_j)))` with
`U_j = gmt20NativeShellInput ... (logNormalized (W w u F j 0))`, a scalar-free even input. If the
scalar logarithmic coefficients of this step are absolutely summable (the `vacuum logarithm` of the
step), then `Z_{j+1} ≠ 0` (`stepLog_coord_hasSum_of_vacuumLog`). Induction on `j`, starting from
`Z_0 ≠ 0` and `Z_1 ≠ 0`, gives `Packet9JointStopVacua`.

The two hypotheses are exactly the outputs of the modules, stated here on `W` so that no 
module is imported: `Packet9JointStopSeedVacua` is the `scalarPart (V 0) ≠ 0 ∧ scalarPart (V 1) ≠ 0`
conclusion of `selectedFiniteWindow_ordinarySeed_with_firstVacuum_on_disc`, and
`Packet9JointStopVacuumLogs` is the conclusion of
`selectedFiniteWindowPreparedVacuumLog_summable_of_ordinaryPreparedRows` at the depths
`0 < j < jointStop`, transported by `packet9_pilotZero_fin0_eq_W_zero`
(the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- At the zero source the finite-window history does not depend on the source profiles. -/
theorem packet9_W_zero_eq_of_zero (w : Window) (g : ℝ) {m m' : ℕ} (F : Fourier m)
    (F' : Fourier m') (j : ℕ) : W w g F j 0 = W w g F' j 0 := by
  induction j with
  | zero =>
      change gmt20SignedUVWeight _ _ _ _ (g : ℂ) F w.L (w.M : ℤ) 0 =
        gmt20SignedUVWeight _ _ _ _ (g : ℂ) F' w.L (w.M : ℤ) 0
      rw [gmt20SignedUVWeight_zero, gmt20SignedUVWeight_zero]
  | succ j ih =>
      change step w w.L j (zAt w g j) (logNormalized (W w g F j 0)) =
        step w w.L j (zAt w g j) (logNormalized (W w g F' j 0))
      rw [ih]

/-- The zero-amplitude prepared history with no source slots is the zero-source finite-window
history of any source profile list. -/
theorem packet9_pilotZero_fin0_eq_W_zero (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ) :
    packet9PilotAmplitudeHistory w g
      (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j = W w g F j 0 := by
  have h := packet9PilotAmplitudeHistory_allModes_eq_W w g
    (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) j (0 : Fin 0 → ℂ)
  have h0 : (0 : Fin 0 → PilotEntry w → ℂ) = fun i _ => (0 : Fin 0 → ℂ) i :=
    Subsingleton.elim _ _
  rw [h0, h]
  exact packet9_W_zero_eq_of_zero w g _ F j

/-- One vacuum step: a nonvanishing vacuum scalar and an absolutely summable scalar logarithm of
the step input give a nonvanishing next vacuum scalar. -/
theorem packet9_vacuum_succ_of_vacuumLog (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (j : ℕ)
    (hv : scalarPart (W w g F j 0) ≠ 0)
    (hs : Summable (fun n => ‖scalarPart (stepLogCoefficient
      ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j))
      (substitute (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
        (zAt w g j) (logNormalized (W w g F j 0)))) n)‖)) :
    scalarPart (W w g F (j + 1) 0) ≠ 0 := by
  have hU : scalarPart (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D)
      w.L (zAt w g j) (logNormalized (W w g F j 0))) = 0 :=
    gmt20NativeShellInput_scalarPart_eq_zero_of_scalarPart_eq_zero _ _ _ _ _
      (scalarPart_logNormalized hv)
  have hX := (scalarPart_substitute _).trans hU
  have hLogEven : parityMap _ (logNormalized (W w g F j 0)) = logNormalized (W w g F j 0) := by
    have hX0 : Packet9ReferenceEven (W w g F j 0) := packet9_history_even w g F j 0
    unfold Packet9ReferenceEven at hX0
    simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one, hX0]
  have hEven : parityMap _ (splitAlg (substitute (gmt20NativeShellInput (packet7C3Parameters w.D)
      (packet7InitialRadius w.D) w.L (zAt w g j) (logNormalized (W w g F j 0))))) =
      splitAlg (substitute (gmt20NativeShellInput (packet7C3Parameters w.D)
      (packet7InitialRadius w.D) w.L (zAt w g j) (logNormalized (W w g F j 0)))) := by
    unfold gmt20NativeShellInput
    apply Packet7R1.parityMap_split_substitute_rescaleEven
    rw [map_sub, hLogEven]
    congr 1
    exact localQuadratic_even _ _ _ _
  exact (Packet7R1.stepLog_coord_hasSum_of_vacuumLog _ hX hEven hs).1

/-- Forward induction for the vacua: the first two vacua and the vacuum logarithms of the steps
`0 < j < N` give every vacuum `Z_j`, `j ≤ N`. -/
theorem packet9_vacua_of_seed_and_vacuumLogs (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m)
    (N : ℕ) (h0 : scalarPart (W w g F 0 0) ≠ 0) (h1 : scalarPart (W w g F 1 0) ≠ 0)
    (hlog : ∀ j, 0 < j → j < N → Summable (fun n => ‖scalarPart (stepLogCoefficient
      ((packet7C3Parameters w.D).shellCovariance (packet7InitialRadius w.D) w.L j (zAt w g j))
      (substitute (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
        (zAt w g j) (logNormalized (W w g F j 0)))) n)‖)) :
    ∀ j ≤ N, scalarPart (W w g F j 0) ≠ 0 := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact h1
      · exact packet9_vacuum_succ_of_vacuumLog w g F j (ih (by omega)) (hlog j hpos (by omega))

/-- (hypothesis, seed) The first two vacua of the physical history, eventually in `L`, for
every `h: 0 < L`, eventually in `M`: the conclusion `scalarPart (V 0) ≠ 0 ∧ scalarPart (V 1) ≠ 0`
of `selectedFiniteWindow_ordinarySeed_with_firstVacuum_on_disc`. -/
@[expose] def Packet9JointStopSeedVacua (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    scalarPart (W ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) 0 0) ≠ 0 ∧
    scalarPart (W ⟨D,L,h,M⟩ u (packet9BareProfileFourier J (packet9InitialDensity D u)) 1 0) ≠ 0

/-- (hypothesis, rows) The vacuum logarithm of every step `0 < j < N = jointStop` of the
physical history is absolutely summable (in the scalar part), eventually in `L`, for every
`h: 0 < L`, eventually in `M`: the conclusion of
`selectedFiniteWindowPreparedVacuumLog_summable_of_ordinaryPreparedRows` on the physical prepared
rows, written on `W`. -/
@[expose] def Packet9JointStopVacuumLogs (D : AdaptedInfraredCutoffData) (u : ℝ) {m : ℕ}
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
    ∀ j, 0 < j → j < jointStop ⟨D,L,h,M⟩ →
      Summable (fun n => ‖scalarPart (stepLogCoefficient
        ((packet7C3Parameters D).shellCovariance (packet7InitialRadius D) L j
          (zAt ⟨D,L,h,M⟩ u j))
        (substitute (gmt20NativeShellInput (packet7C3Parameters D) (packet7InitialRadius D) L
          (zAt ⟨D,L,h,M⟩ u j)
          (logNormalized (W ⟨D,L,h,M⟩ u
            (packet9BareProfileFourier J (packet9InitialDensity D u)) j 0)))) n)‖)

/-- The physical vacua `Packet9JointStopVacua` from the seed vacua and the vacuum logarithms of
the steps `0 < j < jointStop`. -/
theorem packet9JointStopVacua_of_seed_and_vacuumLogs (D : AdaptedInfraredCutoffData) (u : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hSeed : Packet9JointStopSeedVacua D u J) (hLog : Packet9JointStopVacuumLogs D u J) :
    Packet9JointStopVacua D u J := by
  filter_upwards [hSeed, hLog] with L hs hl h
  filter_upwards [hs h, hl h] with M s l
  exact packet9_vacua_of_seed_and_vacuumLogs ⟨D, L, h, M⟩ u _ _ s.1 s.2 l

end TiltedIsing.Impl.RG.Weak51
