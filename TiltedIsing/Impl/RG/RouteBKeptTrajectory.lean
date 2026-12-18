-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsUpTo
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectorySharedPredecessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedSuccessorOnIncoming
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSelectedAuxiliaryWordPeriod

/-! # Physical prepared word tables with their signed plane successors -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The priced window, period, and plane tables at one receiving depth, with the
 read and both passages on these particular tables. -/
@[expose] noncomputable def RouteBKeptRowsAt
    (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ) (j cap : ℕ)
    (a : Fin 3 → Bool → ℂ) (U : Window → SelectedPlaneWords)
    (V : ℝ → SelectedPlaneWords) (Y : SelectedPlaneWords) : Prop :=
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D/2*L
  let active (p : PlaneInputIndex) := Even p.1 ∧ 0 < p.1 ∧ p.2.1 ≤ cap
  0 < κ ∧ κ < κ' ∧ 0 < ρ ∧ 0 < B ∧
  ∃ (δ : ℝ) (M : PlaneInputIndex → ℝ≥0∞),
    0 < δ ∧ (∀ p, M p < ⊤) ∧ (∑' p, packet9MarkedEnvelopeActivity cap ρ δ j M p) < ⊤ ∧
    ENNReal.ofReal B * (∑' p, packet9MarkedEnvelopeActivity cap ρ δ j M p) < 1 ∧
    (∀ p, active p →
      (∫⁻ x, referencePlanar_steinerWeight κ' (R • x)
        ∂(Y p.1 p.2.1 p.2.2.1 p.2.2.2).variation) ≤ M p) ∧
    (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
      (∀ p, active p → torusReceivingWordMass (T L) κ' j (V L) p ≤ M p) ∧
      (∀ᶠ N : ℕ in atTop,
        (∀ p, active p → torusReceivingWordMass (T L) κ' j (U ⟨D,L,hL,N⟩) p ≤ M p) ∧
        P267FlatPreparedJetsUpTo ⟨D,L,hL,N⟩ g j cap (U ⟨D,L,hL,N⟩) a) ∧
      ∀ p, active p → Tendsto (fun N => VectorMeasure.etvDist
        (U ⟨D,L,hL,N⟩ p.1 p.2.1 p.2.2.1 p.2.2.2) (V L p.1 p.2.1 p.2.2.1 p.2.2.2))
        atTop (𝓝 0)) ∧
    ∀ p, active p → Tendsto (fun L : ℝ =>
      if hL : 0 < L then
        letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
          (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
        torusReceivingWordMass (T L) κ j
          (fun f m β col => V L f m β col - Y f m β col) p
      else 0) atTop (𝓝 0)

/-- The ordinary signed plane step with its restored contact and kinetic subtraction. -/
@[expose] noncomputable def RouteBKeptOrdinaryStep
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (Y Y' : SelectedPlaneWords) : Prop :=
  let X := finiteWindowOrdinaryAsPlaneWords (fun q => Y q.1 0 q.2.1 q.2.2)
  let z := nativeStepRatio D (g : ℂ)
  StagedOrdinaryGroupedPlaneStep D (z j) (1+z (j+1)) j X
    (fun l => (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j X l p) -
      finiteWindowKineticContacts (z (j+1)) 0 l) (fun q => Y' q.1 0 q.2.1 q.2.2)

/-- A single capped sequence of prepared tables. Each positive marked successor
keeps its full sector read at a fixed colour. The outgoing words take the entry
whose source colour is the fixed colour of that read. -/
structure RouteBKeptTrajectory (D : AdaptedInfraredCutoffData) (g κ κ' ρ B : ℝ)
    (cap : ℕ) (a : Fin 3 → Bool → ℂ) where
  cutoff : ℕ → Window → SelectedPlaneWords
  period : ℕ → ℝ → SelectedPlaneWords
  plane : ℕ → SelectedPlaneWords
  rows : ∀ j, RouteBKeptRowsAt D g κ κ' ρ B j cap a (cutoff j) (period j) (plane j)
  ordinary : ∀ j, RouteBKeptOrdinaryStep D g j (plane j) (plane (j+1))
  unary : ℕ → (Fin 1 → Fin 3) → ∀ q : SectorWord 1, VM q.1 1
  unary_signed : ∀ j col, finiteWindowUnarySuccessorPlaneSigned D g j (plane j) col (unary j col)
  unary_diagonal : 1 ≤ cap → ∀ j q, plane (j+1) q.1 1 q.2.1 q.2.2 = unary j q.2.2 q
  marked : ℕ → ∀ m : Fin (cap+1), (Fin m.val → Fin 3) → ∀ q : SectorWord m.val, VM q.1 m.val
  marked_signed : ∀ j m, 2 ≤ m.val → ∀ col,
    routeBPhysicalSignedRows col (nativeStepRatio D g (j+1))
      (routeBPhysicalRawCutAtRatio D j (nativeStepRatio D g j) col (plane j)) (marked j m col)
  marked_diagonal : ∀ j m, 2 ≤ m.val → ∀ q,
    plane (j+1) q.1 m.val q.2.1 q.2.2 = marked j m q.2.2 q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
