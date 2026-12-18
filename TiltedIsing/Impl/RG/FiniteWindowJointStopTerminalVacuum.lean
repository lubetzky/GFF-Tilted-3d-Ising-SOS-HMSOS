-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowJointStopEstimates
public import TiltedIsing.Impl.RG.NativeFixedPeriodSelectedFamilyVacuumUniform
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import all TiltedIsing.Impl.RG.NativeFixedPeriodSelectedFamilyVacuumUniform
import Mathlib.Tactic

/-! # The joint terminal vacuum by forward induction 

The terminal scalar `T_j = scalarPart (integrate (low w j) (logNormalized (W w u F j 0)))` of the
finite window satisfies `T_0 = Z / Z_0` (the full finite partition over the vacuum scalar of the
zeroth history, `packet9_fullPartition_eq_zeroStop` and
`integrate_logNormalized_scalarPart_eq_inv_mul`) and `T_j = det_j Z_{j+1} T_{j+1}`
(`packet9_terminalScalar_step`). Hence `T_0 ≠ 0` forces `T_j ≠ 0` for every `j ≤ N`, given the
vacua `Z_j ≠ 0` for `j ≤ N` and the guards for `j < N`: no separate smallness estimate for the
terminal scalar is needed (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). The full-partition input is the unit-carrier vacuum estimate on a profile-fixed
chart family, `packet9_selectedFiniteVacuumUniformRadius_of_chartProfile`. -/

public section
open Filter TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped Topology SchwartzMap NNReal
namespace TiltedIsing.Impl.RG.Weak51
open FiniteWindow

/-- Forward induction for the terminal scalars: from the nonvanishing finite partition, the
vacua through `N` and the guards below `N`, every terminal scalar `T_j`, `j ≤ N`, is nonzero at
the zero source. -/
theorem packet9_terminalScalar_ne_zero_of_partition (w : Window) (g : ℝ) {m : ℕ}
    (F : Fourier m) (N : ℕ)
    (hZ : packet9FinitePartition w.D g w.L (w.M : ℤ) ≠ 0)
    (hvac : ∀ j ≤ N, scalarPart (W w g F j 0) ≠ 0)
    (hz : ∀ j < N, 1 + zAt w g j ≠ 0)
    (hguard : ∀ j < N, ∀ n : Fin (irDim (packet7InitialRadius w.D) w.L),
      1 + zAt w g j *
        ((packet7C3Parameters w.D).irCutoff (packet7InitialRadius w.D) j
          (adaptedMode w.L ((irEquiv (packet7InitialRadius w.D) w.L).symm n).1.1) : ℂ) ≠ 0) :
    ∀ j ≤ N, scalarPart (integrate (low w j) (logNormalized (W w g F j 0))) ≠ 0 := by
  intro j
  induction j with
  | zero =>
      intro _
      have hZ0 := hvac 0 (Nat.zero_le _)
      have h1 := integrate_logNormalized_scalarPart_eq_inv_mul (low w 0) (W w g F 0 0) hZ0
      have h2 := packet9_fullPartition_eq_zeroStop w g F (0 : Fin m → ℂ)
      rw [gmt20SignedFinitePartition_zero] at h2
      rw [h1, ← h2]
      exact mul_ne_zero (inv_ne_zero hZ0) hZ
  | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have h2 := packet9_terminalScalar_step w g F j (0 : Fin m → ℂ) (hvac j (by omega))
        (hvac (j + 1) hj) (hz j (by omega)) (hguard j (by omega))
        (packet9_history_kineticEven w g F j 0)
      intro h0
      apply ih'
      rw [h2, h0, mul_zero]

/-- The joint terminal vacuum `Packet9JointStopTerminalVacuum` from the finite-partition
nonvanishing (eventually in `L`, for every `h : 0 < L`, eventually in `M`), the physical vacua
`Packet9JointStopVacua` and the guards `Packet9JointStopGuards`. -/
theorem packet9JointStopTerminalVacuum_of_partition (D : AdaptedInfraredCutoffData) (u : ℝ)
    {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
    (hZ : ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
      packet9FinitePartition D u L (M : ℤ) ≠ 0)
    (hVac : Packet9JointStopVacua D u J) (hGuard : Packet9JointStopGuards D u J) :
    Packet9JointStopTerminalVacuum D u J := by
  filter_upwards [hZ, hVac, hGuard] with L hz hv hg h
  filter_upwards [hz h, hv h, hg h] with M z v g
  exact packet9_terminalScalar_ne_zero_of_partition ⟨D, L, h, M⟩ u _ _ z v g.1 g.2 _ le_rfl

/-- The finite-partition input on the selected disc: a common radius `r > 0` such that for every
chart `D i` of a profile-fixed family and every real coupling `u` with `‖u / disc‖ ≤ r`, the finite
partition is nonzero eventually in `L`, for every `h : 0 < L`, eventually in `M`. -/
theorem packet9_finitePartition_eventually_of_uniformRadius {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} (hr : Packet9SelectedFiniteVacuumUniformRadius D) :
    ∃ r : ℝ, 0 < r ∧ ∀ i (u : ℝ),
      ‖(u : ℂ) / ((packet7C3Parameters (D i)).discriminant : ℂ)‖ ≤ r →
      ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
        packet9FinitePartition (D i) u L (M : ℤ) ≠ 0 := by
  obtain ⟨r, hr0, hbound⟩ := hr
  refine ⟨r, hr0, fun i u hu => ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL h
  have hdet : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
    simp [h.ne']
  obtain ⟨δ, _, hδ⟩ := hbound i u L hL hdet hu
  exact hδ

/-- The finite-partition input on the selected charts `packet7C3SelectedChart P i`:
the common radius of `packet9_selectedFiniteVacuumUniformRadius_of_chartProfile` with the profile
identity `packet7C3SelectedChart_profile`. -/
theorem packet9_selectedChart_finitePartition_eventually
    {W₀ : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W₀ support s b) :
    ∃ r : ℝ, 0 < r ∧ ∀ (i : W₀.weights × DressedSourceParameter s.val b) (u : ℝ),
      ‖(u : ℂ) / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ ≤ r →
      ∀ᶠ L : ℝ in atTop, ∀ h : 0 < L, ∀ᶠ M : ℕ in atTop,
        packet9FinitePartition (packet7C3SelectedChart P i) u L (M : ℤ) ≠ 0 :=
  packet9_finitePartition_eventually_of_uniformRadius
    (packet9_selectedFiniteVacuumUniformRadius_of_chartProfile (packet7C3SelectedChart P)
      (packet7C3SelectedChart_profile P))

end TiltedIsing.Impl.RG.Weak51
