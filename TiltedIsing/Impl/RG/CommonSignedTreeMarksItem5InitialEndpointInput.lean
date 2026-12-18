-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InheritedContext

import Mathlib.Tactic

/-! # The primitive first-shell bounds on actual allocated coefficients -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The genuinely prepared positive coefficient pays a fixed-order
cost from the joint endpoint budget, on the exact finite input read
by an allocated first-shell child. -/
theorem jointFiniteInput_zero_source_le_of_endpointMass (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (hz : (B.history 0).2 = 0) {κ b ρ C : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hinit : item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
      (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal C)
    {n m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let s := infraredScale D.shell 0
    ‖B.jointFiniteInput F 0 (List.ofFn e) n a x‖ * (b ^ n / n.factorial) *
      s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) ≤
      C / ρ ^ (m + 1) := by
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have h := item5_endpointCoefficient_le_of_mass _ hκ hb hs hρ hC hinit e a x
  rw [jointFiniteInput_zero_positive B F hz]
  rw [List.ofFn_succ] at h
  exact h

/-- The first-shell coefficient of an initial replacement in a
positive allocation uses its joint difference budget. The
chronological cursor changes the endpoints and no primitive at scale
zero. Repeated source labels remain distinct tuple positions. -/
theorem jointFiniteInput_zero_sourceMark_le_of_endpointMass (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (hz : (X.history 0).2 = 0) {κ b ρ A : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (hA : 0 ≤ A)
    (hinit : item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords Y.initial)
        (Item5Expansion.positiveWords X.initial)) κ b
      (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal A)
    {n m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    let s := infraredScale D.shell 0
    ‖(X.replaceBefore Y 0).jointFiniteInput F 0 (List.ofFn e) n a x -
      X.jointFiniteInput F 0 (List.ofFn e) n a x‖ * (b ^ n / n.factorial) *
      s ^ (-engineeringDimension n (m + 1)) * s ^ jetWordOrder a *
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ e)))) ≤
      A / ρ ^ (m + 1) := by
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have h := item5_endpointCoefficient_le_of_mass _ hκ hb hs hρ hA hinit e a x
  rw [jointFiniteInput_zero_positive (X.replaceBefore Y 0) F hz,
    jointFiniteInput_zero_positive X F hz]
  rw [List.ofFn_succ] at h
  exact h

/-- The occurrence lookup used in the inherited context reads the
prepared input at exactly the original word, label and positions. -/
theorem jointFiniteAllocatedChild_eq_coefficient {r q n : ℕ} (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (j : ℕ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (e : SourceWord) (owner : Fin e.length → Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) (i : Fin (r + 1)) :
    let c := item5AllocatedCoefficient a e owner z i
    B.jointFiniteAllocatedChild F j a mask e owner z i =
      if mask i c.label then c.read (B.jointFiniteInput F j) else 0 := by
  classical
  rfl

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
