-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellCarrier
public import TiltedIsing.Impl.Reference.PositionTorusConnectedSeries
import Mathlib.Tactic

/-! # The connected budgets on the actual graded shell labels -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem positionRootedTuple_tsum {I : Fin 2 → Type*} (m : Fin 2) (r : ℕ)
    (w : NativePositionShellTuple I m r → ℝ≥0∞) :
    (∑' p, w p) = ∑' h : I m, ∑' p : Fin r → I 0, w (nativePositionRootedTuple h p) := by
  rw [← (nativePositionRootedTupleEquiv (I := I) m r).tsum_eq w, ENNReal.tsum_prod'] <;> rfl

/-- The connected part of the actual torus shell mass is bounded by
the rooted tuple series. The series includes every positive retained
subset, which bounds the subset of properly contracted shell labels. -/
theorem nativePositionShellRowsT_connected_mass_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionWords labels) (amplitude : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹/2
    let T := (packet7InitialRadius D/2)*L
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsT labels contacts D g j L U amplitude
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ R R (new.directions m l) (rows m l)
    (∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1),
      ∑' l : NativePositionWickBranch labels m p, mass (.wick (n+1) p l.1.val l.1.property l.2)) ≤
      ∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
        nativePositionTorusConnectedTupleMass labels D g j L κ ρ U (nativePositionRootedTuple h p) := by
  intro R T new rows mass
  apply ENNReal.tsum_le_tsum
  intro n
  rw [positionRootedTuple_tsum m (n+1)]
  apply ENNReal.tsum_le_tsum
  intro h
  apply ENNReal.tsum_le_tsum
  intro p
  let q := nativePositionRootedTuple h p
  unfold nativePositionTorusConnectedTupleMass nativeJetFamilyMass
  dsimp only
  refine le_trans ?_ (nativePositionWickBranch_tsum_le labels m q _)
  exact le_rfl

/-- The exact same grouping places the connected part of the common
plane shell within its rooted tuple series. -/
theorem nativePositionShellRowsP_connected_mass_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U : NativePositionWords labels) (amplitude : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j U amplitude
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      ENNReal.ofReal (ρ^(new.degree m l) * (Real.sqrt R)^(new.degree m l) *
        R^(ordinaryJetOrder (new.directions m l) + m.val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(rows m l).variation
    (∑' n : ℕ, ∑' p : NativePositionShellTuple I m (n+1),
      ∑' l : NativePositionWickBranch labels m p, mass (.wick (n+1) p l.1.val l.1.property l.2)) ≤
      ∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
        nativePositionPlaneConnectedTupleMass labels D g j κ ρ U (nativePositionRootedTuple h p) := by
  intro R new rows mass
  apply ENNReal.tsum_le_tsum
  intro n
  rw [positionRootedTuple_tsum m (n+1)]
  apply ENNReal.tsum_le_tsum
  intro h
  apply ENNReal.tsum_le_tsum
  intro p
  let q := nativePositionRootedTuple h p
  unfold nativePositionPlaneConnectedTupleMass nativeJetPlaneFamilyMass
  dsimp only
  refine le_trans ?_ (nativePositionWickBranch_tsum_le labels m q _)
  exact le_rfl

/-- The three analytic budgets on the common torus rows give a
finite-mass sector. The prescribed finite list of local amplitudes
contributes finite mass automatically. -/
theorem nativePositionShellRowsT_mass_lt_top_of_componentBudgets
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionWords labels) (amplitude : ∀ m, C m → ℂ) (m : Fin 2) [Finite (C m)] :
    let R := ((2 : ℝ)^j)⁻¹/2
    let T := (packet7InitialRadius D/2)*L
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsT labels contacts D g j L U amplitude
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ R R (new.directions m l) (rows m l)
    (∑' i : I m, ∑' b, mass (.carry i b)) < ⊤ →
    (∑' p : NativePositionShellTuple I m 0,
      ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)) < ⊤ →
    (∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
      nativePositionTorusConnectedTupleMass labels D g j L κ ρ U (nativePositionRootedTuple h p)) < ⊤ →
    nativeJetFamilyMass (new.degree m) T κ ρ R R (new.directions m) (rows m) < ⊤ := by
  intro R T new rows mass hCarry hUnary hConnected
  apply nativePositionShellLabel_tsum_lt_top_of_parts labels m mass hCarry hUnary
  · exact (nativePositionShellRowsT_connected_mass_le labels contacts D g j L κ ρ U amplitude m).trans_lt
      hConnected
  · exact nativePositionContactAtoms_torus_mass_lt_top contacts amplitude m T κ ρ R

/-- The parallel finite-mass statement for the period-independent plane
rows, using the same carry, unary, connected, and contact labels. -/
theorem nativePositionShellRowsP_mass_lt_top_of_componentBudgets
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ)
    (U : NativePositionWords labels) (amplitude : ∀ m, C m → ℂ) (m : Fin 2) [Finite (C m)] :
    let R := ((2 : ℝ)^j)⁻¹/2
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j U amplitude
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      ENNReal.ofReal (ρ^(new.degree m l) * (Real.sqrt R)^(new.degree m l) *
        R^(ordinaryJetOrder (new.directions m l) + m.val) / R^2) *
        ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(rows m l).variation
    (∑' i : I m, ∑' b, mass (.carry i b)) < ⊤ →
    (∑' p : NativePositionShellTuple I m 0,
      ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)) < ⊤ →
    (∑' n : ℕ, ∑' h : I m, ∑' p : Fin (n+1) → I 0,
      nativePositionPlaneConnectedTupleMass labels D g j κ ρ U (nativePositionRootedTuple h p)) < ⊤ →
    nativeJetPlaneFamilyMass (new.degree m) κ ρ R R (new.directions m) (rows m) < ⊤ := by
  intro R new rows mass hCarry hUnary hConnected
  apply nativePositionShellLabel_tsum_lt_top_of_parts labels m mass hCarry hUnary
  · exact (nativePositionShellRowsP_connected_mass_le labels contacts D g j κ ρ U amplitude m).trans_lt
      hConnected
  · exact nativePositionContactAtoms_plane_mass_lt_top contacts amplitude m κ ρ R

end TiltedIsing.Impl.Reference.Packet7R1
