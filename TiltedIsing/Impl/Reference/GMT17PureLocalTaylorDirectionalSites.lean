-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetSites
import Mathlib.Tactic

/-!
# Directional Taylor factors on coordinate jets

The directional momentum factors in the Taylor field identities are
linear combinations of coordinate jets of total order exactly one or
exactly two. This places the factors on the finite site carrier used by
the derivative-weighted norm.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

variable (c0 : ℝ)

private theorem modeWeightedPositionField_add (L : ℝ) (N : ℕ) (plus : Bool)
    (w : ℤˣ) (F G : ℤ × ℤ → ℂ) (j : Fin N × Fin N) :
    modeWeightedPositionField c0 L N plus w (F + G) j =
      modeWeightedPositionField c0 L N plus w F j + modeWeightedPositionField c0 L N plus w G j := by
  unfold modeWeightedPositionField
  simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

private theorem modeWeightedPositionField_smul (L : ℝ) (N : ℕ) (plus : Bool)
    (w : ℤˣ) (c : ℂ) (F : ℤ × ℤ → ℂ) (j : Fin N × Fin N) :
    modeWeightedPositionField c0 L N plus w (c • F) j =
      c • modeWeightedPositionField c0 L N plus w F j := by
  unfold modeWeightedPositionField
  simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  ring

/-- The directional first derivative on the coordinate jet carrier. -/
noncomputable def directionalJetOne (N : ℕ) (plus : Bool) (s : ProbeSite N) (d : ℝ × ℝ) :
    Algebra (taylorJetDim N) :=
  (if plus then Complex.I else -Complex.I) •
    ((d.1 : ℂ) • taylorJetGenerator N plus (s, (1, 0)) +
      (d.2 : ℂ) • taylorJetGenerator N plus (s, (0, 1)))

/-- The directional second derivative on the coordinate jet carrier. -/
noncomputable def directionalJetTwo (N : ℕ) (plus : Bool) (s : ProbeSite N) (d : ℝ × ℝ) :
    Algebra (taylorJetDim N) :=
  -((d.1 : ℂ) ^ 2 • taylorJetGenerator N plus (s, (2, 0)) +
    (2 * (d.1 : ℂ) * (d.2 : ℂ)) • taylorJetGenerator N plus (s, (1, 1)) +
    (d.2 : ℂ) ^ 2 • taylorJetGenerator N plus (s, (0, 2)))

/-- Reading the first derivative site gives the first Taylor multiplier. -/
theorem taylorJetReadout_directionalJetOne (L : ℝ) (N : ℕ) (plus : Bool) (s : ProbeSite N)
    (d : ℝ × ℝ) :
    taylorJetReadout c0 L N (directionalJetOne N plus s d) =
      modeWeightedPositionField c0 L N plus s.2
        (fun n => directionalProbe plus d (adaptedMode L n)) s.1 := by
  simp only [directionalJetOne, map_smul, map_add, taylorJetReadout_generator,
    ← modeWeightedPositionField_add, ← modeWeightedPositionField_smul]
  congr 1
  funext n
  cases plus <;> simp [directionalProbe, momentumPairing, taylorJetMultiplier] <;> push_cast <;> ring

/-- Reading the second derivative site gives the squared Taylor multiplier. -/
theorem taylorJetReadout_directionalJetTwo (L : ℝ) (N : ℕ) (plus : Bool) (s : ProbeSite N)
    (d : ℝ × ℝ) :
    taylorJetReadout c0 L N (directionalJetTwo N plus s d) =
      modeWeightedPositionField c0 L N plus s.2
        (fun n => directionalProbe plus d (adaptedMode L n) ^ 2) s.1 := by
  rw [directionalJetTwo, ← neg_one_smul ℂ]
  simp only [map_smul, map_add, taylorJetReadout_generator,
    ← modeWeightedPositionField_add, ← modeWeightedPositionField_smul]
  congr 1
  funext n
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  cases plus <;> simp [directionalProbe, momentumPairing, taylorJetMultiplier, mul_pow, hi] <;>
    push_cast <;> ring

end TiltedIsing.Impl.Reference.GMT20Parameters
