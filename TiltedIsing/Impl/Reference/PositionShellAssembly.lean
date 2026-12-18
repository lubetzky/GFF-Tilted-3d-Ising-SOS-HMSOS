-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellSubsets
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # Graded position coefficients from the common shell rows -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

universe u

/-- Degree, ordered colors and derivatives of each positive-field row
in the ordinary and one-source sectors. -/
structure NativePositionWordLabels (I : Fin 2 → Type*) where
  degree : ∀ m, I m → ℕ
  colors : ∀ m i, Fin (degree m i) → Bool × Bool
  directions : ∀ m i, Fin (degree m i) → List (Fin 2)
  even : ∀ m i, Even (degree m i)
  positive : ∀ m i, 0 < degree m i

/-- The signed coefficient at each word label. -/
abbrev NativePositionWords {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) :=
  ∀ m (i : I m), VectorMeasure ((Fin (labels.degree m i) ⊕ Fin m.val) → ℝ × ℝ) ℂ

/-- Store local polynomial coefficients at the coincident position.
A nonzero derivative label is read as a derivative of the corresponding
external occurrence at that position. -/
@[expose] noncomputable def nativePositionContactAtoms {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (amplitude : ∀ m, I m → ℂ) :
    NativePositionWords labels :=
  fun m i => VectorMeasure.dirac 0 (amplitude m i)

/-- The first slot is marked in a one-source order; all other slots are
ordinary. All slots are ordinary in a zero-source order. -/
@[expose] def nativePositionTupleSector (m : Fin 2) {r : ℕ} : Fin (r+1) → Fin 2 :=
  Fin.cases m fun _ => 0

/-- An ordered tuple of incoming labels in a rooted logarithm order. -/
abbrev NativePositionShellTuple (I : Fin 2 → Type*) (m : Fin 2) (r : ℕ) :=
  ∀ i : Fin (r+1), I (nativePositionTupleSector m i)

section

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
variable (contacts : NativePositionWordLabels C)

/-- Each stored sector has at most one source. -/
theorem nativePositionSourceDegree_le (m : Fin 2) : m.val ≤ 1 :=
  Nat.le_of_lt_succ m.isLt

/-- All retained source occurrences come from the root slot. -/
@[expose] def nativePositionTupleSource {m : Fin 2} {r : ℕ} (i : Fin m.val) :
    Σ k : Fin (r+1), Fin (nativePositionTupleSector m k).val :=
  ⟨0, i⟩

/-- The outgoing Taylor trim for an uncontracted input row. -/
@[expose] noncomputable def nativePositionCarryTrim {m : Fin 2} (i : I m) :
    NativePositionTrim (labels.degree m i) m.val (labels.directions m i) :=
  nativePositionTrimOfPositive _ (labels.even m i) (labels.positive m i) (nativePositionSourceDegree_le m)

/-- Each row is a branch of a carried input, a contracted tuple, or a
local contact. The one-vertex contracted tuples are the unary rows.
Only tuples with contracted pairs appear in this branch. -/
inductive NativePositionShellLabel (m : Fin 2) : Type _ where
  | carry (i : I m) (b : (nativePositionCarryTrim labels i).Branch)
  | wick (r : ℕ) (p : NativePositionShellTuple I m r)
      (K : NativePositionRetainedSubset
        (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i)))
      (contracted : 0 < K.pairs)
      (b : (K.trim (fun i => labels.directions _ (p i)) (nativePositionSourceDegree_le m)).Branch)
  | contact (i : C m)

/-- Outgoing word data for the common graded labels. -/
@[expose] noncomputable def nativePositionShellWordLabels :
    NativePositionWordLabels (NativePositionShellLabel labels (C := C)) where
  degree _ l := match l with
    | .carry i _ => labels.degree _ i
    | .wick _ _ K _ _ => K.degree
    | .contact i => contacts.degree _ i
  colors _ l := match l with
    | .carry i _ => labels.colors _ i
    | .wick _ _ K _ _ => K.colors
    | .contact i => contacts.colors _ i
  directions _ l := match l with
    | .carry i b => (nativePositionCarryTrim labels i).directions b
    | .wick _ _ K _ b => (K.trim _ _).directions b
    | .contact i => contacts.directions _ i
  even _ l := match l with
    | .carry i _ => labels.even _ i
    | .wick _ _ K _ _ => K.degree_even
    | .contact i => contacts.even _ i
  positive _ l := match l with
    | .carry i _ => labels.positive _ i
    | .wick _ _ K _ _ => K.degree_pos
    | .contact i => contacts.positive _ i

private theorem positionTrim_length_le_two {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (hDirs : ∀ i, (dirs i).length ≤ 2)
    (b : trim.Branch) (i : Fin f) : (trim.directions b i).length ≤ 2 := by
  cases trim with
  | keep => exact hDirs i
  | quadratic hF _ _ =>
    subst f
    fin_cases i <;> simp [NativePositionTrim.directions, nativeSquareQuadraticDirs]
  | slope hF _ hOrder =>
    subst f
    simp only [ordinaryJetOrder, Fin.sum_univ_two] at hOrder
    change (nativeSquareQuadraticSlopeDirs (dirs 0) (dirs 1) b i).length ≤ 2
    fin_cases i
    · simpa [nativeSquareQuadraticSlopeDirs] using hDirs 0
    · change (dirs 1).length + 1 ≤ 2
      omega
  | quartic =>
    simp only [NativePositionTrim.directions, nativeSquareFirstTrimDirs]
    split <;> simp
  | marked =>
    simp only [NativePositionTrim.directions, nativeSquareFirstTrimDirs]
    split <;> simp

/-- The common outgoing word labels preserve the per-occurrence
derivative cap required by the differentiated shell covariance. -/
theorem nativePositionShellWordLabels_directions_length_le_two
    (hIn : ∀ m i k, (labels.directions m i k).length ≤ 2)
    (hContact : ∀ m i k, (contacts.directions m i k).length ≤ 2)
    (m : Fin 2) (l : NativePositionShellLabel labels (C := C) m)
    (k : Fin ((nativePositionShellWordLabels labels contacts).degree m l)) :
    ((nativePositionShellWordLabels labels contacts).directions m l k).length ≤ 2 := by
  cases l with
  | carry i b => exact positionTrim_length_le_two _ (hIn m i) b k
  | wick r p K _ b =>
    exact positionTrim_length_le_two _ (fun i => hIn _ _ _) b k
  | contact i => exact hContact m i k

/-- Build the shell rows with each incoming field conversion, rooted or
unrooted factorial, and outgoing field division at its own place. The
contact rows are supplied in the receiving field units. -/
@[expose] noncomputable def nativePositionShellCoefficients
    (geometry : NativePositionShellGeometry) (trimGeometry : NativePositionTrimGeometry)
    (markedInputDivisor ordinaryOutputDivisor : ℂ)
    (U : NativePositionWords labels) (localRows : NativePositionWords contacts) :
    NativePositionWords (nativePositionShellWordLabels labels contacts) := by
  intro m l
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else markedInputDivisor⁻¹
  let ζ (n : Fin 2) := if n = 0 then ordinaryOutputDivisor else (1 : ℂ)
  cases l with
  | carry i b =>
    exact (ζ m)⁻¹ ^ (labels.degree m i / 2) •
      (nativePositionCarryTrim labels i).measure trimGeometry
        ((d m) ^ (labels.degree m i / 2) • U m i) b
  | wick r p K contracted b =>
    let factor : ℂ := if m = 0 then ((r+1 : ℕ) : ℂ)⁻¹ else 1
    exact K.trimmedCoefficient geometry trimGeometry 0
      (fun i => labels.directions _ (p i)) nativePositionTupleSource (nativePositionSourceDegree_le m)
      (fun i => U _ (p i)) (fun i => d (nativePositionTupleSector m i)) factor (ζ m) b
  | contact i => exact localRows m i

end

/-- Recursively grade the common row labels from the seed. The grade
index counts steps since the seed and is shared by the two tracks. -/
@[expose] noncomputable def nativePositionShellGrading
    {I C : Fin 2 → Type u} (initial : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) :
    ℕ → Σ I : Fin 2 → Type u, NativePositionWordLabels I :=
  Nat.rec ⟨I, initial⟩ fun _ previous =>
    ⟨NativePositionShellLabel previous.2 (C := C), nativePositionShellWordLabels previous.2 contacts⟩

end TiltedIsing.Impl.Reference.Packet7R1
