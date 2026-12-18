-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFiniteStep
import Mathlib.Tactic

/-! # Regulated native massless trajectory

`j` is the scale with GMT17 label `h = -j`. The recursion retains the
entire connected potential, so its higher-degree terms remain available
as inputs to later steps. -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock

/-- The sequence of finite potentials in (6.2), (6.46), and (6.51), on the
even antiperiodic square of side `side n` and at mass and source zero. -/
noncomputable def finitePotential (n : ℕ) (v : ℝ) : ℕ → Alg (pairCount n)
  | 0 => barePotential n v
  | j + 1 => connectedStep n j (finitePotential n v j)

/-- The field normalization `Z_{-j}` before absorbing the kinetic local
part of `finitePotential n v j`, as in (6.40). -/
noncomputable def finiteWavefunction (n : ℕ) (v : ℝ) : ℕ → ℂ
  | 0 => initialZ
  | j + 1 => wavefunctionAfter n (finiteWavefunction n v j) (finitePotential n v j)

/-- The finite normalized quartic `λ_{-j}` in (6.47)–(6.49). -/
noncomputable def finiteQuartic (n : ℕ) (v : ℝ) (j : ℕ) : ℂ :=
  normalizedQuartic n (finitePotential n v j)

/-- The quartic increment in (6.53), using the readout from the full
potential on each of the two adjacent scales. -/
noncomputable def finiteIncrement (n : ℕ) (v : ℝ) (j : ℕ) : ℂ :=
  finiteQuartic n v (j + 1) - finiteQuartic n v j

theorem finitePotential_one (n : ℕ) (v : ℝ) : finitePotential n v 1 = firstOutput n v := rfl

theorem finitePotential_two (n : ℕ) (v : ℝ) : finitePotential n v 2 = secondOutput n v := rfl

theorem finiteWavefunction_initial (n : ℕ) (v : ℝ) :
    finiteWavefunction n v 0 = 1 ∧ finiteWavefunction n v 1 = 1 :=
  ⟨rfl, wavefunctionAfter_bare n v⟩

/-- The first generated ratio changes `Z_{-2}`. The next update uses
the second generated ratio, in the order fixed by (6.40) and (6.53). -/
theorem finiteWavefunction_two_steps (n : ℕ) (v : ℝ) :
    finiteWavefunction n v 2 = 1 + (firstReadout n v).2 ∧
    finiteWavefunction n v 3 =
      (1 + (firstReadout n v).2) * (1 + (secondReadout n v).2) := by
  have h₂ : finiteWavefunction n v 2 = 1 + (firstReadout n v).2 := by
    rw [finiteWavefunction, (finiteWavefunction_initial n v).2, finitePotential_one,
      wavefunctionAfter, one_mul, firstReadout]
  refine ⟨h₂, ?_⟩
  rw [finiteWavefunction, h₂, finitePotential_two, wavefunctionAfter, secondReadout]

theorem finitePotential_free (n j : ℕ) : finitePotential n 0 j = 0 := by
  induction j with
  | zero => exact barePotential_zero n
  | succ j ih => rw [finitePotential, ih, connectedStep_zero]

theorem finiteQuartic_free (n j : ℕ) : finiteQuartic n 0 j = 0 := by
  simp [finiteQuartic, finitePotential_free, normalizedQuartic, ell_zero]

theorem finiteQuartic_one (n : ℕ) (v : ℝ) :
    finiteQuartic n v 1 = (firstQuarticIncrement n v).1 := rfl

theorem finiteQuartic_two (n : ℕ) (v : ℝ) :
    finiteQuartic n v 2 = (secondQuarticIncrement n v).1 := rfl

theorem finiteQuartic_second_increment (n : ℕ) (v : ℝ) :
    finiteQuartic n v 2 - finiteQuartic n v 1 = (secondQuarticIncrement n v).2 := rfl

end TiltedIsing.Impl.Reference.GMT17Native
