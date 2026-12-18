-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalization

/-! # Taylor localization of a quadratic with an incoming derivative

A quadratic with one derivative already present only needs a first
position difference. The new derivative is represented by a second-order
site label, and the signed readout keeps the antiperiodic lift.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

variable (c0 : ℝ)

/-- The two first-coordinate jet labels, indexed by the choice of axis. -/
@[expose] def taylorCoordinateOrder (axis : Bool) : TaylorJetOrder :=
  if axis then (0, 1) else (1, 0)

/-- One directional derivative of an existing coordinate derivative. -/
@[expose] noncomputable def coordinateDirectionalJet (N : ℕ) (plus : Bool)
    (j : Fin N × Fin N) (w : ℤˣ) (axis : Bool) (d : ℝ × ℝ) :
    Algebra (taylorJetDim N) :=
  (if plus then Complex.I else -Complex.I) •
    ((d.1 : ℂ) • taylorJetGenerator N plus
      ((j, w), if axis then (1, 1) else (2, 0)) +
     (d.2 : ℂ) • taylorJetGenerator N plus
      ((j, w), if axis then (0, 2) else (1, 1)))

/-- First difference of a field already carrying a coordinate derivative. -/
@[expose] noncomputable def firstTaylorDerivativeJetField (L : ℝ) (N : ℕ)
    (plus : Bool) (w : ℤˣ) (axis : Bool)
    (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) : Algebra (taylorJetDim N) :=
  ∑ j : Fin N × Fin N,
    fourierProbeRow c0 L N plus (firstTaylorProbeMultiplier L plus m x d) j •
      coordinateDirectionalJet N plus j w axis d

private theorem taylorJetReadout_coordinateDirectional (L : ℝ) (N : ℕ) (plus : Bool)
    (j : Fin N × Fin N) (w : ℤˣ) (axis : Bool) (d : ℝ × ℝ) :
    taylorJetReadout c0 L N (coordinateDirectionalJet N plus j w axis d) =
      modeWeightedPositionField c0 L N plus w (fun n =>
        directionalProbe plus d (adaptedMode L n) *
          taylorJetMultiplier (taylorCoordinateOrder axis) (adaptedMode L n)) j := by
  simp only [coordinateDirectionalJet, map_smul, map_add, taylorJetReadout_generator,
    modeWeightedPositionField, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  cases axis <;> cases plus <;>
    simp [directionalProbe, momentumPairing, taylorJetMultiplier, taylorCoordinateOrder] <;> ring

/-- The Taylor representative with an incoming derivative evaluates to
the exact difference of derivative fields. -/
theorem taylorJetReadout_firstTaylorDerivativeJetField (L : ℝ) (N : ℕ) (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 2 * |n.1| < N ∧ 2 * |n.2| < N)
    (plus : Bool) (w : ℤˣ) (axis : Bool) (m : ℝ × ℝ → ℂ) (x d : ℝ × ℝ) :
    let F := taylorJetMultiplier (taylorCoordinateOrder axis)
    taylorJetReadout c0 L N (firstTaylorDerivativeJetField c0 L N plus w axis m x d) =
      translatedTaylorField c0 L plus w m F (x + d) -
        translatedTaylorField c0 L plus w m F x := by
  let F := taylorJetMultiplier (taylorCoordinateOrder axis)
  change _ = translatedTaylorField c0 L plus w m F (x + d) -
    translatedTaylorField c0 L plus w m F x
  simp only [firstTaylorDerivativeJetField, map_sum, map_smul, taylorJetReadout_coordinateDirectional]
  rw [sum_fourierProbeRow_smul_weightedField c0 L N hN hgrid]
  simp only [translatedTaylorField, firstTaylorProbeMultiplier, ← Finset.sum_sub_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have hphase : signedProbePhase plus (adaptedMode L n) (x + d) =
      signedProbePhase plus (adaptedMode L n) x *
        Complex.exp (directionalProbe plus d (adaptedMode L n)) := by
    cases plus <;> simp only [signedProbePhase, directionalProbe, Bool.false_eq_true,
      ite_false, ite_true, ← Complex.exp_add]
    all_goals
      congr 1
      simp only [momentumPairing, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
      ring
  rw [hphase]
  simp only [F]
  linear_combination -(((L : ℂ)^2)⁻¹ * m (adaptedMode L n) *
    signedProbePhase plus (adaptedMode L n) x *
    taylorJetMultiplier (taylorCoordinateOrder axis) (adaptedMode L n)) *
    exp_sub_one_eq_mul_integral (directionalProbe plus d (adaptedMode L n))

end TiltedIsing.Impl.Reference.GMT20Parameters
