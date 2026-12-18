-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridTwoSlotPrefix
import Mathlib.Tactic

/-! # Propagation for `k < j`: the earliest difference at the restart of shell `k + 1`

For `k < j` the hybrid increment `H k − H (k+1)` of
`physicalT3NativeHybridOf` compares two torus flows that agree from shell
`k + 1` on. Integrating torus shell `k` from the prepared input `Pin k X` and
restarting at shell `k + 1` from the prepared interaction of the resulting
moment reproduces the shell-`j` torus order (`physicalT3HybridOrderFrom_eq_restart`;
at `k = 0`, the finite-volume UV moment, by
`physicalT3HybridOrderFrom_preparedOf_eq`). Hence the increment is the
difference of the same torus flow `k + 1, …, j` started from two prepared
inputs of shell `k + 1`: the restarted torus input
`physicalT3HybridRestartInput … k X` and the hybrid input `Pin (k+1) X`
(`physicalT3NativeHybridOf_sub_succ_eq_restart`). The propagation statement
`PhysicalT3NativeSourcedPropagationOf` is therefore the Taylor-row statement
`PhysicalT3NativeSourcedRestartRows` for this difference
(`physicalT3NativeSourcedPropagationOf_of_restartRows`), under the
nondegeneracy of the restarted moments (`PhysicalT3HybridRestartable`: even,
nonzero scalar part), which the torus recursion itself needs to normalize.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51

noncomputable section

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- Peeling the first torus step off the regular torus moments. -/
theorem physicalT3HybridMomentFrom_succ_eq_from_step (k : ℕ) (Y : Algebra G.modes) (i : ℕ) :
    physicalT3HybridMomentFrom G A u k Y (i + 1) =
      physicalT3HybridMomentFrom G A u (k + 1) (physicalT3HybridStep G A u k Y) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 : physicalT3HybridMomentFrom G A u k Y (i + 1 + 1) =
        physicalT3HybridStep G A u (k + (i + 1)) (physicalT3HybridMomentFrom G A u k Y (i + 1)) :=
      rfl
    have h2 : physicalT3HybridMomentFrom G A u (k + 1) (physicalT3HybridStep G A u k Y) (i + 1) =
        physicalT3HybridStep G A u (k + 1 + i)
          (physicalT3HybridMomentFrom G A u (k + 1) (physicalT3HybridStep G A u k Y) i) :=
      rfl
    rw [h1, h2, ih, show k + (i + 1) = k + 1 + i by omega]

/-- Restart at shell `k + 1`: for `k < j`, integrating torus shell `k` from
the prepared input `P` and then the torus shells `k+1, …, j` gives the same
shell-`j` order as starting at shell `k + 1` from the prepared interaction of
the moment `physicalT3PreparedStep … k P`, provided that moment is even with
nonzero scalar part. -/
theorem physicalT3HybridOrderFrom_eq_restart (k j r : ℕ) (hkj : k < j) (P : Algebra G.modes)
    (hEven : GrassmannEven (physicalT3PreparedStep G A u k P))
    (hY : grassmannScalarPart G.modes (physicalT3PreparedStep G A u k P) ≠ 0) :
    physicalT3HybridOrderFrom G A u k P j r =
      physicalT3HybridOrderFrom G A u (k + 1)
        (physicalT3HybridPreparedOf G A u (k + 1) (physicalT3PreparedStep G A u k P)) j r := by
  have hk : k ≠ j := by omega
  unfold physicalT3HybridOrderFrom
  simp only [hk, ↓reduceIte]
  split_ifs with h
  · subst h
    rw [Nat.sub_self]
    exact physicalT3HybridVacuumOrder_eq_prepared G A u _ (k + 1) r
  · have hstep : physicalT3PreparedStep G A u (k + 1)
        (physicalT3HybridPreparedOf G A u (k + 1) (physicalT3PreparedStep G A u k P)) =
        (grassmannScalarPart G.modes (physicalT3PreparedStep G A u k P))⁻¹ •
          physicalT3HybridStep G A u (k + 1) (physicalT3PreparedStep G A u k P) := by
      rw [physicalT3HybridStep_eq_smul_preparedStep G A u (k + 1) _ hEven hY, smul_smul,
        inv_mul_cancel₀ hY, one_smul]
    rw [hstep, physicalT3HybridMomentFrom_smul,
      physicalT3HybridVacuumOrder_smul G A u _ (inv_ne_zero hY)]
    obtain ⟨i, hi⟩ : ∃ i, j - (k + 1) = i + 1 := ⟨j - (k + 2), by omega⟩
    rw [hi, physicalT3HybridMomentFrom_succ_eq_from_step, show j - (k + 1 + 1) = i by omega]

/-- The moment entering shell `k + 1` of the torus flow behind the hybrid
index `k`: the regular torus moment of the UV input at `k = 0`, otherwise
torus shell `k` integrated from the prepared input `Pin k X`. -/
@[expose] def physicalT3HybridRestartMoment {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (k : ℕ)
    (X : CoefficientRgFiniteSource E) : Algebra G.modes :=
  if k = 0 then physicalT3RegularMoment G A u (UV X) 1
  else physicalT3PreparedStep G A u k (Pin k X)

/-- The restarted torus input of shell `k + 1`: the prepared interaction of
`physicalT3HybridRestartMoment … k X`. -/
@[expose] def physicalT3HybridRestartInput {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (k : ℕ)
    (X : CoefficientRgFiniteSource E) : Algebra G.modes :=
  physicalT3HybridPreparedOf G A u (k + 1) (physicalT3HybridRestartMoment G A u UV Pin k X)

/-- Nondegeneracy of the restarted moment (the normalization the torus
recursion divides by). -/
@[expose] def PhysicalT3HybridRestartable {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (k : ℕ)
    (X : CoefficientRgFiniteSource E) : Prop :=
  GrassmannEven (physicalT3HybridRestartMoment G A u UV Pin k X) ∧
    grassmannScalarPart G.modes (physicalT3HybridRestartMoment G A u UV Pin k X) ≠ 0

/-- The shell-`j` torus order behind hybrid index `k < j` is the order of
the torus flow restarted at shell `k + 1` from the restarted input. -/
theorem physicalT3HybridOrder_eq_restartInput {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (j k r : ℕ) (hkj : k < j)
    (X : CoefficientRgFiniteSource E)
    (hX : PhysicalT3HybridRestartable G A u UV Pin k X) :
    (if k = 0 then physicalT3NativeRegularVacuumOrder G A u (UV X) j r
      else physicalT3HybridOrderFrom G A u k (Pin k X) j r) =
      physicalT3HybridOrderFrom G A u (k + 1)
        (physicalT3HybridRestartInput G A u UV Pin k X) j r := by
  obtain ⟨hEven, hY⟩ := hX
  unfold physicalT3HybridRestartInput
  unfold physicalT3HybridRestartMoment at hEven hY ⊢
  split_ifs with h0
  · subst h0
    simp only [ite_true] at hEven hY
    exact (physicalT3HybridOrderFrom_preparedOf_eq G A u (UV X) 1 j r hkj hEven hY).symm
  · simp only [h0, ite_false] at hEven hY
    exact physicalT3HybridOrderFrom_eq_restart G A u k j r hkj _ hEven hY

/-- **The hybrid increment at `k < j` as a restarted difference.** Both terms
run the same torus flow `k + 1, …, j`; they differ only in the prepared input
of shell `k + 1`: the restarted torus input versus the hybrid input
`Pin (k+1) X`. -/
theorem physicalT3NativeHybridOf_sub_succ_eq_restart {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j k : ℕ) (hkj : k < j)
    (X : CoefficientRgFiniteSource E)
    (hX : PhysicalT3HybridRestartable G A u UV Pin k X)
    (h0 : PhysicalT3HybridRestartable G A u UV Pin k 0) :
    physicalT3NativeHybridOf G A u UV Pin bulk j k X -
        physicalT3NativeHybridOf G A u UV Pin bulk j (k + 1) X =
      (∑' r, (physicalT3HybridOrderFrom G A u (k + 1)
          (physicalT3HybridRestartInput G A u UV Pin k X) j r -
        physicalT3HybridOrderFrom G A u (k + 1)
          (physicalT3HybridRestartInput G A u UV Pin k 0) j r)) -
      ∑' r, (physicalT3HybridOrderFrom G A u (k + 1) (Pin (k + 1) X) j r -
        physicalT3HybridOrderFrom G A u (k + 1) (Pin (k + 1) 0) j r) := by
  have hX' := fun r => physicalT3HybridOrder_eq_restartInput G A u UV Pin j k r hkj X hX
  have h0' := fun r => physicalT3HybridOrder_eq_restartInput G A u UV Pin j k r hkj 0 h0
  have hk1 : k + 1 ≠ 0 := by omega
  have hk1j : k + 1 ≤ j := hkj
  have hSucc : physicalT3NativeHybridOf G A u UV Pin bulk j (k + 1) X =
      ∑' r, (physicalT3HybridOrderFrom G A u (k + 1) (Pin (k + 1) X) j r -
        physicalT3HybridOrderFrom G A u (k + 1) (Pin (k + 1) 0) j r) := by
    simp only [physicalT3NativeHybridOf, hk1, hk1j, ite_false, ite_true]
  rw [hSucc]
  congr 1
  by_cases hk0 : k = 0
  · subst hk0
    simp only [ite_true] at hX' h0'
    simp only [physicalT3NativeHybridOf, ite_true, hX', h0']
  · have hkj' : k ≤ j := hkj.le
    simp only [hk0, ite_false] at hX' h0'
    simp only [physicalT3NativeHybridOf, hk0, hkj', ite_false, ite_true, hX', h0']

/-- STATEMENT (not proved here), the propagation statement in restarted
form: for every `k < j`, the shell-`j` torus orders of the flow `k + 1, …, j`
started from the restarted torus input and from the hybrid input of shell
`k + 1` differ by Taylor rows paying the shell-`k` finite-size factor and
`2^{b(j−k)}`. -/
@[expose] def PhysicalT3NativeSourcedRestartRows {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ) (r L b c : ℝ) : Prop :=
  let s := infraredScale (physicalNativeShellChart A).shell
  let N : ℝ := (T.scale : ℕ)
  ∀ k < j, Nonempty (HmsosSampledScalarTaylorRows E r L
    ((2 : ℝ) ^ (b * ((j - k : ℕ) : ℝ)) * (2 : ℝ) ^ (-(k : ℝ) / 2) *
      Real.exp (-c * Real.sqrt (N * s k)))
    (fun X => (∑' r, (physicalT3HybridOrderFrom G A u (k + 1)
          (physicalT3HybridRestartInput G A u UV Pin k X) j r -
        physicalT3HybridOrderFrom G A u (k + 1)
          (physicalT3HybridRestartInput G A u UV Pin k 0) j r)) -
      ∑' r, (physicalT3HybridOrderFrom G A u (k + 1) (Pin (k + 1) X) j r -
        physicalT3HybridOrderFrom G A u (k + 1) (Pin (k + 1) 0) j r)))

/-- Propagation from its restarted form, given the nondegeneracy of the
restarted moments on the source disc and at zero source. -/
theorem physicalT3NativeSourcedPropagationOf_of_restartRows {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (j : ℕ) (r L b c : ℝ)
    (hX : ∀ k < j, ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ r →
      PhysicalT3HybridRestartable G A u UV Pin k X)
    (h0 : ∀ k < j, PhysicalT3HybridRestartable G A u UV Pin k 0)
    (hRows : PhysicalT3NativeSourcedRestartRows G A u UV Pin j r L b c) :
    PhysicalT3NativeSourcedPropagationOf G A u UV Pin bulk j r L b c := by
  intro k hk
  obtain ⟨R⟩ := hRows k hk
  refine ⟨⟨R.coefficient, R.bound, fun X hXr => ?_⟩⟩
  rw [physicalT3NativeHybridOf_sub_succ_eq_restart G A u UV Pin bulk j k hk X (hX k hk X hXr)
    (h0 k hk)]
  exact R.expansion X hXr

/-- Propagation is vacuous at the first shell. -/
theorem physicalT3NativeSourcedPropagationOf_zero {E : Finset CoefficientRgEdge}
    (UV : CoefficientRgFiniteSource E → Algebra G.modes)
    (Pin : ℕ → CoefficientRgFiniteSource E → Algebra G.modes)
    (bulk : CoefficientRgFiniteSource E → ℂ) (r L b c : ℝ) :
    PhysicalT3NativeSourcedPropagationOf G A u UV Pin bulk 0 r L b c :=
  fun k hk => absurd hk (Nat.not_lt_zero k)

end

end TiltedIsing.Impl.RG.Packet3

