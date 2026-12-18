-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.Projection

/-!
# Finite diagonal crossing words

The line argument in the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`], reduces each generic diagonal line
to a finite sequence of occupied/vacant states. This file records the exact crossing word and
its signed count. -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

/-- The orientation of a spin-changing crossing along the diagonal line. -/
inductive InterfaceCrossingSign where
  | positive
  | negative
  deriving DecidableEq, Repr

/-- A positive crossing starts in an occupied cube; a negative crossing starts vacant. -/
def interfaceCrossingSign (b : Bool) : InterfaceCrossingSign :=
  if b then .positive else .negative

/-- The ordered crossing signs along a finite sequence of spin states. -/
def interfaceCrossingWordFrom (initial : Bool) : List Bool → List InterfaceCrossingSign
  | [] => []
  | next :: rest =>
      if initial = next then interfaceCrossingWordFrom next rest
      else interfaceCrossingSign initial :: interfaceCrossingWordFrom next rest

/-- Every two consecutive entries in a crossing word have opposite signs. -/
def InterfaceCrossingWordAlternates : List InterfaceCrossingSign → Prop
  | [] => True
  | [_] => True
  | first :: second :: rest =>
      first ≠ second ∧ InterfaceCrossingWordAlternates (second :: rest)

/-- If a crossing word is nonempty, its first sign is the state from which the first spin
change leaves. -/
theorem interfaceCrossingWordFrom_head (initial : Bool) (states : List Bool)
    (hne : interfaceCrossingWordFrom initial states ≠ []) :
    (interfaceCrossingWordFrom initial states).head? = some (interfaceCrossingSign initial) := by
  induction states generalizing initial with
  | nil => simp [interfaceCrossingWordFrom] at hne
  | cons next rest ih =>
      by_cases heq : initial = next
      · subst initial
        have htail : interfaceCrossingWordFrom next rest ≠ [] := by
          simpa [interfaceCrossingWordFrom] using hne
        simpa [interfaceCrossingWordFrom] using ih next htail
      · simp [interfaceCrossingWordFrom, heq]

/-- Boolean spin changes along a line alternate in orientation. -/
theorem interfaceCrossingWordFrom_alternates (initial : Bool) (states : List Bool) :
    InterfaceCrossingWordAlternates (interfaceCrossingWordFrom initial states) := by
  induction states generalizing initial with
  | nil => simp [interfaceCrossingWordFrom, InterfaceCrossingWordAlternates]
  | cons next rest ih =>
      by_cases heq : initial = next
      · subst initial
        simpa [interfaceCrossingWordFrom] using ih next
      · cases htail : interfaceCrossingWordFrom next rest with
        | nil => simp [interfaceCrossingWordFrom, heq, htail,
            InterfaceCrossingWordAlternates]
        | cons first tail =>
            have hhead := interfaceCrossingWordFrom_head next rest (by simp [htail])
            have hfirst : first = interfaceCrossingSign next := by
              simpa [htail] using hhead
            have hsign : interfaceCrossingSign initial ≠ interfaceCrossingSign next := by
              cases initial <;> cases next <;> simp_all [interfaceCrossingSign]
            simp only [interfaceCrossingWordFrom, if_neg heq]
            rw [htail, hfirst]
            simp only [InterfaceCrossingWordAlternates]
            exact ⟨hsign, by simpa [htail, hfirst] using ih next⟩

/-- The integer encoding of occupancy used in a crossing balance. -/
def crossingOccupancy (b : Bool) : ℤ := if b then 1 else 0

/-- Positive transitions from an initial spin through a finite list of successive spins. -/
def positiveCrossingCountFrom (initial : Bool) : List Bool → ℕ
  | [] => 0
  | next :: rest =>
      (if initial = true ∧ next = false then 1 else 0) +
        positiveCrossingCountFrom next rest

/-- Negative transitions from an initial spin through a finite list of successive spins. -/
def negativeCrossingCountFrom (initial : Bool) : List Bool → ℕ
  | [] => 0
  | next :: rest =>
      (if initial = false ∧ next = true then 1 else 0) +
        negativeCrossingCountFrom next rest

/-- The last state reached after a finite list of spins, or the initial state for an empty list.
-/
def crossingLastState (initial : Bool) : List Bool → Bool
  | [] => initial
  | next :: rest => crossingLastState next rest

/-- Signed positive-minus-negative crossing count along a finite spin word. -/
def crossingBalanceFrom (initial : Bool) : List Bool → ℤ
  | [] => 0
  | next :: rest =>
      crossingOccupancy initial - crossingOccupancy next + crossingBalanceFrom next rest

/-- Telescoping the step signs leaves only the two endpoint spins. -/
theorem crossingBalanceFrom_eq_endpointDifference (initial : Bool) (states : List Bool) :
    crossingBalanceFrom initial states =
      crossingOccupancy initial - crossingOccupancy (crossingLastState initial states) := by
  induction states generalizing initial with
  | nil => simp [crossingBalanceFrom, crossingLastState]
  | cons next rest ih =>
      rw [crossingBalanceFrom, crossingLastState, ih]
      ring

/-- Each step contributes `+1` for occupied-to-vacant, `-1` for vacant-to-occupied, and zero
when the spin does not change. -/
theorem crossingBalanceFrom_eq_countDifference (initial : Bool) (states : List Bool) :
    crossingBalanceFrom initial states =
      (positiveCrossingCountFrom initial states : ℤ) -
        (negativeCrossingCountFrom initial states : ℤ) := by
  induction states generalizing initial with
  | nil => simp [crossingBalanceFrom, positiveCrossingCountFrom, negativeCrossingCountFrom]
  | cons next rest ih =>
      cases initial <;> cases next <;>
        simp [crossingBalanceFrom, crossingOccupancy, positiveCrossingCountFrom,
          negativeCrossingCountFrom, ih] <;> ring

/-- On a diagonal line that starts occupied and ends vacant, positive crossings outnumber
negative crossings by one (the proof of Lemma 3.29 [`lem:interface-perturbed-projection-excess`]). -/
theorem diagonalLine_crossingCount (states : List Bool)
    (hend : crossingLastState true states = false) :
    positiveCrossingCountFrom true states = negativeCrossingCountFrom true states + 1 := by
  have hbalance := crossingBalanceFrom_eq_countDifference true states
  rw [crossingBalanceFrom_eq_endpointDifference, hend] at hbalance
  simp [crossingOccupancy] at hbalance
  omega

end TiltedIsing.Impl.Interface

end
