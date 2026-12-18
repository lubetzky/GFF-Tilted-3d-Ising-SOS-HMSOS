-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
import Mathlib.Tactic

/-! # Include the selected scalar group's finite row index in occurrence sums

`Packet9ScalarGroups 1` has a finite group index in addition to its two source colours. This
adapter aggregates occurrence `HasSum` identities over all three indices, retaining the shape,
ordered source slots, and Wick history (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; two-run ).
The selected-run identities that identify each pushed occurrence sum with an actual group row are
separate proof obligations.
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

open TiltedIsing.Impl.Reference
local notation "P" => ReferenceSamplingPlane
local notation "Colour" => (Fin 2 → Fin 3)

/-- Readout indices for one group index, two source colours, and one occurrence label. -/
abbrev SelectedP180GroupColourIndex (n : ℕ) (I : Type*) :=
  Σ col : Colour, Σ t : Fin n, I

/-- Group-indexed occurrences for one selected `Packet9ScalarGroups 1` shell. -/
abbrev SelectedP180GroupOccurrence {X : Type} [MeasurableSpace X] [AddZeroClass X]
    (G : Packet9ScalarGroups 1 X) :=
  Σ t : Fin G.count, SelectedP180ScalarOccurrence

/-- Aggregate per-group, per-colour occurrence `HasSum` identities into the full setwise sum of
the selected scalar groups. This retains the finite group index that is present in
`Packet9ScalarGroups`, then the ordered source colours and the countable occurrence labels. -/
theorem selectedP180GroupOccurrenceSetwiseSum
    {X : Type} [MeasurableSpace X] [AddZeroClass X] {Y : Type*} [Countable Y]
    (G : Packet9ScalarGroups 1 X)
    (row : Fin G.count → SelectedP180ShapeHistory → Colour → Set Y → ℂ)
    (target : Fin G.count → Colour → Set Y → ℂ) (S : Set Y)
    (hrow : ∀ t col, HasSum (fun o : SelectedP180ShapeHistory => row t o col S)
      (target t col S)) :
    HasSum (fun a : SelectedP180GroupOccurrence G => row a.1 a.2.2 a.2.1 S)
      (∑ t, ∑ col, target t col S) := by
  classical
  let inner := fun t : Fin G.count =>
    selectedP180ScalarOccurrenceSetwiseSum
      (fun o col S => row t o col S) (fun col S => target t col S) S (hrow t)
  have hfiber (t : Fin G.count) :
      HasSum (fun a : SelectedP180ScalarOccurrence => row t a.2 a.1 S)
        (∑ col, target t col S) := inner t
  let I := SelectedP180ScalarOccurrence
  let f : (Σ t : Fin G.count, I) → ℂ := fun a => row a.1 a.2.2 a.2.1 S
  have hnormFiber (t : Fin G.count) : Summable (fun a : I => ‖f ⟨t, a⟩‖) :=
    (hfiber t).summable.norm
  have hnormOuter : Summable (fun t : Fin G.count => ∑' a : I, ‖f ⟨t, a⟩‖) :=
    (hasSum_fintype (fun t : Fin G.count => ∑' a : I, ‖f ⟨t, a⟩‖)).summable
  have hnorm : Summable (fun a : Σ t : Fin G.count, I => ‖f a‖) := by
    apply (summable_sigma_of_nonneg (fun a : Σ t : Fin G.count, I => norm_nonneg (f a))).2
    exact ⟨hnormFiber, hnormOuter⟩
  have htotal : Summable f := hnorm.of_norm
  have htsum : (∑' a : Σ t : Fin G.count, I, f a) = ∑ t, ∑ col, target t col S := by
    calc
      (∑' a : Σ t : Fin G.count, I, f a) =
          ∑' t : Fin G.count, ∑' a : I, f ⟨t, a⟩ := htotal.tsum_sigma
      _ = ∑ t : Fin G.count, ∑' a : I, f ⟨t, a⟩ :=
        tsum_fintype (fun t : Fin G.count => ∑' a : I, f ⟨t, a⟩)
      _ = ∑ t : Fin G.count, ∑ col, target t col S :=
        Finset.sum_congr rfl (fun t _ => (hfiber t).tsum_eq)
  exact htotal.hasSum_iff.mpr htsum

/-- Aggregate the finite group index, the two source colours, and the countable occurrence index
into one readout sum. The group and occurrence readouts remain explicit inputs; this theorem only
performs the setwise reindexing needed by the centered adapter. -/
theorem selectedP180GroupColourReadoutSum
    {I : Type*} [Countable I] (n : ℕ)
    (row : Fin n → I → Colour → P → ℂ)
    (target : Fin n → Colour → P → ℂ) (p : P)
    (hrow : ∀ t col, HasSum (fun o : I => row t o col p) (target t col p)) :
    HasSum (fun a : SelectedP180GroupColourIndex n I => row a.2.1 a.2.2 a.1 p)
      (∑ col : Colour, ∑ t : Fin n, target t col p) := by
  classical
  have hgroup (col : Colour) :
      HasSum (fun a : Σ t : Fin n, I => row a.1 a.2 col p)
        (∑ t : Fin n, target t col p) := by
    let f : (Σ t : Fin n, I) → ℂ := fun a => row a.1 a.2 col p
    have hnormFiber (t : Fin n) : Summable (fun o : I => ‖f ⟨t, o⟩‖) :=
      (hrow t col).summable.norm
    have hnormOuter : Summable (fun t : Fin n => ∑' o : I, ‖f ⟨t, o⟩‖) :=
      (hasSum_fintype (fun t : Fin n => ∑' o : I, ‖f ⟨t, o⟩‖)).summable
    have hnorm : Summable (fun a : Σ t : Fin n, I => ‖f a‖) := by
      apply (summable_sigma_of_nonneg (fun a : Σ t : Fin n, I => norm_nonneg (f a))).2
      exact ⟨hnormFiber, hnormOuter⟩
    have htotal : Summable f := hnorm.of_norm
    have htsum : (∑' a : Σ t : Fin n, I, f a) = ∑ t : Fin n, target t col p := by
      calc
        (∑' a : Σ t : Fin n, I, f a) = ∑' t : Fin n, ∑' o : I, f ⟨t, o⟩ :=
          htotal.tsum_sigma
        _ = ∑ t : Fin n, ∑' o : I, f ⟨t, o⟩ :=
          tsum_fintype (fun t : Fin n => ∑' o : I, f ⟨t, o⟩)
        _ = ∑ t : Fin n, target t col p :=
          Finset.sum_congr rfl (fun t _ => (hrow t col).tsum_eq)
    exact htotal.hasSum_iff.mpr htsum
  exact selectedP180OccurrenceColourReadoutSum
    (fun (a : Σ t : Fin n, I) col p => row a.1 a.2 col p)
    (fun col p => ∑ t : Fin n, target t col p) p hgroup

/-- If each ordered selected occurrence readout sums to its actual scalar-group Fourier row, the
sum over group labels and source colours calibrates to the shell readouts supplied by
`pairGroupHasSum`. This is the concrete outer-sum adapter; the occurrence-to-row identities remain
the local selected-recursion proof obligation (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem selectedP180GroupColourOccurrenceSum_eq_full_of_pairGroups
    {X : Type} {I : Type*} [MeasurableSpace X] [AddZeroClass X] [Countable I]
    (G : Packet9ScalarGroups 1 X)
    (row : Fin G.count → I → Colour → P → ℂ)
    (p : P) (full pure : Colour → ℂ)
    (hrow : ∀ t col, HasSum (fun o : I => row t o col p)
      (pairRowFourier G col t p))
    (hgroup : ∀ col, pairGroupHasSum G col p (full col) (pure col)) :
    HasSum
      (fun a : SelectedP180GroupColourIndex G.count I => row a.2.1 a.2.2 a.1 p)
      (∑ col : Colour, (full col - pure col)) := by
  have hsum := selectedP180GroupColourReadoutSum G.count row
    (fun t col p => pairRowFourier G col t p) p hrow
  have hcal : (∑ col : Colour, ∑ t : Fin G.count, pairRowFourier G col t p) =
      ∑ col : Colour, (full col - pure col) := by
    calc
      (∑ col : Colour, ∑ t : Fin G.count, pairRowFourier G col t p) =
          ∑ col : Colour, ∑' t : Fin G.count, pairRowFourier G col t p := by simp
      _ = ∑ col : Colour, (full col - pure col) := by
        apply Finset.sum_congr rfl
        intro col _
        exact (hgroup col).tsum_eq
  rw [← hcal]
  exact hsum

/-- Feed lattice and plane occurrence readouts calibrated to their actual scalar-group Fourier rows
into the corrected same-cut centered-difference theorem. The four occurrence-to-group `HasSum`
identities are still the selected expansion obligations; the remaining hypotheses only
calibrate the finite colour sums to the shell values (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem selectedP180CenteredDifference_of_pairGroupOccurrenceRows
    {XL XP : Type} {I J : Type*} [MeasurableSpace XL] [AddZeroClass XL]
    [MeasurableSpace XP] [AddZeroClass XP] [Countable I] [Countable J]
    (gLat : Packet9ScalarGroups 1 XL) (gPlane : Packet9ScalarGroups 1 XP)
    (L Psh Llocal Plocal : P → ℂ)
    (Lrow : Fin gLat.count → I → Colour → P → ℂ)
    (Prow : Fin gPlane.count → J → Colour → P → ℂ)
    (Lfull Lpure Pfull Ppure : Colour → P → ℂ)
    (q : P) (E : ℂ)
    (hLrow : ∀ k t col, HasSum (fun o : I => Lrow t o col k)
      (pairRowFourier gLat col t k))
    (hProw : ∀ k t col, HasSum (fun o : J => Prow t o col k)
      (pairRowFourier gPlane col t k))
    (hLgroup : ∀ k col, pairGroupHasSum gLat col k (Lfull col k) (Lpure col k))
    (hPgroup : ∀ k col, pairGroupHasSum gPlane col k (Pfull col k) (Ppure col k))
    (hLcal : ∀ k, ∑ col : Colour, (Lfull col k - Lpure col k) = L k - Llocal k)
    (hPcal : ∀ k, ∑ col : Colour, (Pfull col k - Ppure col k) = Psh k - Plocal k)
    (hselected : Psh q = E) (hlocal : ∀ k, Llocal k = Plocal k) :
    (L q - E) - (L 0 - Psh 0) =
      (tsum (fun a : SelectedP180GroupColourIndex gLat.count I =>
        Lrow a.2.1 a.2.2 a.1 q - Lrow a.2.1 a.2.2 a.1 0)) -
      (tsum (fun a : SelectedP180GroupColourIndex gPlane.count J =>
        Prow a.2.1 a.2.2 a.1 q - Prow a.2.1 a.2.2 a.1 0)) := by
  have hLqRaw := selectedP180GroupColourOccurrenceSum_eq_full_of_pairGroups gLat
    Lrow q (fun col => Lfull col q) (fun col => Lpure col q)
    (fun t col => hLrow q t col) (fun col => hLgroup q col)
  have hL0Raw := selectedP180GroupColourOccurrenceSum_eq_full_of_pairGroups gLat
    Lrow 0 (fun col => Lfull col 0) (fun col => Lpure col 0)
    (fun t col => hLrow 0 t col) (fun col => hLgroup 0 col)
  have hPqRaw := selectedP180GroupColourOccurrenceSum_eq_full_of_pairGroups gPlane
    Prow q (fun col => Pfull col q) (fun col => Ppure col q)
    (fun t col => hProw q t col) (fun col => hPgroup q col)
  have hP0Raw := selectedP180GroupColourOccurrenceSum_eq_full_of_pairGroups gPlane
    Prow 0 (fun col => Pfull col 0) (fun col => Ppure col 0)
    (fun t col => hProw 0 t col) (fun col => hPgroup 0 col)
  have hLq : HasSum (fun a : SelectedP180GroupColourIndex gLat.count I =>
      Lrow a.2.1 a.2.2 a.1 q) (L q - Llocal q) := by
    rw [← hLcal q]
    exact hLqRaw
  have hL0 : HasSum (fun a : SelectedP180GroupColourIndex gLat.count I =>
      Lrow a.2.1 a.2.2 a.1 0) (L 0 - Llocal 0) := by
    rw [← hLcal 0]
    exact hL0Raw
  have hPq : HasSum (fun a : SelectedP180GroupColourIndex gPlane.count J =>
      Prow a.2.1 a.2.2 a.1 q) (Psh q - Plocal q) := by
    rw [← hPcal q]
    exact hPqRaw
  have hP0 : HasSum (fun a : SelectedP180GroupColourIndex gPlane.count J =>
      Prow a.2.1 a.2.2 a.1 0) (Psh 0 - Plocal 0) := by
    rw [← hPcal 0]
    exact hP0Raw
  exact TiltedIsing.Impl.RG.Weak51.FiniteWindow.packet9TwoVertexCenteredDifference_eq_markedRows_of_rowSums
    (A := SelectedP180GroupColourIndex gLat.count I)
    (B := SelectedP180GroupColourIndex gPlane.count J)
    L Psh Llocal Plocal (fun a p => Lrow a.2.1 a.2.2 a.1 p)
    (fun a p => Prow a.2.1 a.2.2 a.1 p) q E hLq hL0 hPq hP0 hselected hlocal

/-- If each selected group and colour is the HasSum of its marked occurrences, and their finite
readouts calibrate to the two actual shell values minus the common local values, then the global
centered lattice-minus-plane identity follows. The occurrence identities and calibration remain
the row-construction obligations. -/
theorem selectedP180CenteredDifference_of_groupOccurrenceRows
    {I J : Type*} [Countable I] [Countable J]
    (nL nP : ℕ) (L Psh Llocal Plocal : P → ℂ)
    (Lrow : Fin nL → I → Colour → P → ℂ)
    (Prow : Fin nP → J → Colour → P → ℂ)
    (Lterm : Fin nL → Colour → P → ℂ) (Pterm : Fin nP → Colour → P → ℂ)
    (q : P) (E : ℂ)
    (hLq : ∀ t col, HasSum (fun o : I => Lrow t o col q) (Lterm t col q))
    (hL0 : ∀ t col, HasSum (fun o : I => Lrow t o col 0) (Lterm t col 0))
    (hPq : ∀ t col, HasSum (fun o : J => Prow t o col q) (Pterm t col q))
    (hP0 : ∀ t col, HasSum (fun o : J => Prow t o col 0) (Pterm t col 0))
    (hLcal : ∀ k, ∑ col : Colour, ∑ t : Fin nL, Lterm t col k = L k - Llocal k)
    (hPcal : ∀ k, ∑ col : Colour, ∑ t : Fin nP, Pterm t col k = Psh k - Plocal k)
    (hselected : Psh q = E) (hlocal : ∀ k, Llocal k = Plocal k) :
    (L q - E) - (L 0 - Psh 0) =
      (tsum (fun a : SelectedP180GroupColourIndex nL I =>
        Lrow a.2.1 a.2.2 a.1 q - Lrow a.2.1 a.2.2 a.1 0)) -
      (tsum (fun a : SelectedP180GroupColourIndex nP J =>
        Prow a.2.1 a.2.2 a.1 q - Prow a.2.1 a.2.2 a.1 0)) := by
  have hLq' := selectedP180GroupColourReadoutSum nL Lrow Lterm q hLq
  have hL0' := selectedP180GroupColourReadoutSum nL Lrow Lterm 0 hL0
  have hPq' := selectedP180GroupColourReadoutSum nP Prow Pterm q hPq
  have hP0' := selectedP180GroupColourReadoutSum nP Prow Pterm 0 hP0
  have hLq'' : HasSum (fun a : SelectedP180GroupColourIndex nL I =>
      Lrow a.2.1 a.2.2 a.1 q) (L q - Llocal q) := by
    rw [← hLcal q]
    exact hLq'
  have hL0'' : HasSum (fun a : SelectedP180GroupColourIndex nL I =>
      Lrow a.2.1 a.2.2 a.1 0) (L 0 - Llocal 0) := by
    rw [← hLcal 0]
    exact hL0'
  have hPq'' : HasSum (fun a : SelectedP180GroupColourIndex nP J =>
      Prow a.2.1 a.2.2 a.1 q) (Psh q - Plocal q) := by
    rw [← hPcal q]
    exact hPq'
  have hP0'' : HasSum (fun a : SelectedP180GroupColourIndex nP J =>
      Prow a.2.1 a.2.2 a.1 0) (Psh 0 - Plocal 0) := by
    rw [← hPcal 0]
    exact hP0'
  exact TiltedIsing.Impl.RG.Weak51.FiniteWindow.packet9TwoVertexCenteredDifference_eq_markedRows_of_rowSums
    (A := SelectedP180GroupColourIndex nL I) (B := SelectedP180GroupColourIndex nP J)
    L Psh Llocal Plocal (fun a p => Lrow a.2.1 a.2.2 a.1 p)
    (fun a p => Prow a.2.1 a.2.2 a.1 p) q E hLq'' hL0'' hPq'' hP0'' hselected hlocal

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
