-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedMarkedExpansions
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunSelectedLatticeRows
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Aggregating selected two-run occurrence rows

These conditional adapters aggregate per-colour occurrence telescopes into setwise row sums and
feed the corrected same-cut centered-difference identity (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]; two-run ). The actual occurrence types and their HasSum identities for
the selected runs remain separate obligations.
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "P" => ReferenceSamplingPlane
local notation "Colour" => (Fin 2 → Fin 3)

/-- The scalar occurrence shape for two ordered source slots. Its `sourceSlots` equivalence keeps
the within-endpoint ordinal, and its `pick` equivalence records the two ordered cut-leg lists.
-/
abbrev SelectedP180ScalarShape :=
  SelectedPlaneShape (m := 2) (fun k : Fin 0 => k.elim0)

deriving instance Countable for SelectedPlaneShape

/-- The endpoint and within-endpoint ordinal belonging to one of the two ordered source slots. -/
def selectedP180SourceOrdinal (d : SelectedP180ScalarShape) (s : Fin 2) :
    Σ i, Fin (d.sources i) := d.sourceSlots s

/-- The field occurrence selected by a black cut leg of one scalar shape. -/
def selectedP180BlackCutLeg (d : SelectedP180ScalarShape) (k : Fin d.q) :
    Σ i, Fin (d.fields i) := d.pick (.inl k)

/-- The field occurrence selected by a white cut leg of one scalar shape. -/
def selectedP180WhiteCutLeg (d : SelectedP180ScalarShape) (k : Fin d.q) :
    Σ i, Fin (d.fields i) := d.pick (.inr (.inl k))

/-- A compatible Wick history is one occurrence inside the fixed shape. The global tree-shape
sum is separate, so this finite enumeration does not assert the missing telescope.
-/
abbrev SelectedP180WickOccurrence (d : SelectedP180ScalarShape) :=
  JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily d).blackVertex
    (selectedPlaneOccurrenceFamily d).whiteVertex

/-- Shape and compatible-history indices for the selected two-source occurrence sum. The
source-colour assignment remains a separate summation index.
-/
abbrev SelectedP180ShapeHistory :=
  Σ d : SelectedP180ScalarShape, SelectedP180WickOccurrence d

/-- The occurrence labels form a countable index for the global tree-shape sum. -/
theorem selectedP180ShapeHistory_countable : Countable SelectedP180ShapeHistory := by
  infer_instance

/-- The scalar marked occurrence index places the two source colours outside the shape and
compatible-history indices, so each colour telescopes separately.
-/
abbrev SelectedP180ScalarOccurrence :=
  Σ col : Colour, SelectedP180ShapeHistory

/-- The actual finite-torus measure row for one selected occurrence, shape, and colour summand.
The shape supplies the ordered source slots and black/white cut legs; the history supplies its
tree and line occurrence.
-/
def selectedP180LatticeOccurrenceTerm (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (Ltor : ℝ) [Fact (0 < packet7InitialRadius D / 2 * Ltor)]
    (U : SelectedPlaneWords) (col : Colour) (anchor : Fin 0 ⊕ Fin 2)
    (o : SelectedP180ShapeHistory) :
    VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ :=
  nativePositionPlacedHistoryRow (nativePositionShellGeometryT D g j Ltor)
    (selectedPlaneOccurrenceFamily o.1) o.1.pick o.2 0
    (selectedPlaneBlackColour o.1) (selectedPlaneWhiteColour o.1)
    (fun i k => selectedPlaneDirections (o.1.legs i k)) o.1.sourceSlots anchor
    (fun i => selectedPlaneVertexInput o.1 U col i) (selectedPlaneOccurrenceFactor o.1)

/-- The actual plane measure row for one selected occurrence, shape, and colour summand. The
within-endpoint source ordinal is used by `sourceSlots` when the vertex input is formed.
-/
def selectedP180PlaneOccurrenceTerm (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (col : Colour) (anchor : Fin 0 ⊕ Fin 2)
    (o : SelectedP180ShapeHistory) :
    VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ :=
  nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j)
    (selectedPlaneOccurrenceFamily o.1) o.1.pick o.2 0
    (selectedPlaneBlackColour o.1) (selectedPlaneWhiteColour o.1)
    (fun i k => selectedPlaneDirections (o.1.legs i k)) o.1.sourceSlots anchor
    (fun i => selectedPlaneVertexInput o.1 U col i) (selectedPlaneOccurrenceFactor o.1)

/-- For a fixed labelled shape and source-color assignment, summing its compatible lattice Wick
histories recovers the selected lattice occurrence row. This is only the finite history sum
inside one shape; the source telescope over shapes is still separate. -/
theorem selectedP180LatticeShapeHistorySum_eq_row
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (Ltor : ℝ) [Fact (0 < packet7InitialRadius D / 2 * Ltor)]
    (d : SelectedP180ScalarShape) (U : SelectedPlaneWords) (col : Colour)
    (anchor : Fin 0 ⊕ Fin 2) :
    (∑ h : SelectedP180WickOccurrence d,
      selectedP180LatticeOccurrenceTerm D g j Ltor U col anchor ⟨d, h⟩) =
      selectedLatticeOccurrenceRow D g j Ltor d U col anchor := rfl

/-- For a fixed labelled shape and source-color assignment, summing its compatible plane Wick
histories recovers the selected plane occurrence row. The global shape sum and seed/restart
telescopes remain separate. -/
theorem selectedP180PlaneShapeHistorySum_eq_row
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (d : SelectedP180ScalarShape) (U : SelectedPlaneWords) (col : Colour)
    (anchor : Fin 0 ⊕ Fin 2) :
    (∑ h : SelectedP180WickOccurrence d,
      selectedP180PlaneOccurrenceTerm D g j U col anchor ⟨d, h⟩) =
      selectedPlaneOccurrenceRow d D g j U col anchor := rfl

/-- Sum ordered occurrence rows over source-colour summands, set by set. -/
theorem selectedP180OccurrenceColourSetwiseSum
    {I Y : Type*} [Countable I]
    (row : I → Colour → Set Y → ℂ) (target : Colour → Set Y → ℂ) (S : Set Y)
    (hrow : ∀ c, HasSum (fun i : I => row i c S) (target c S)) :
    HasSum (fun a : Σ c : Colour, I => row a.2 a.1 S) (∑ c : Colour, target c S) := by
  classical
  have hnormFiber : ∀ c : Colour, Summable (fun i : I => ‖row i c S‖) :=
    fun c => (hrow c).summable.norm
  have hnormOuter : Summable (fun c : Colour => ∑' i : I, ‖row i c S‖) :=
    (hasSum_fintype (fun c : Colour => ∑' i : I, ‖row i c S‖)).summable
  have hnorm : Summable (fun a : (Σ c : Colour, I) => ‖row a.2 a.1 S‖) := by
    apply (summable_sigma_of_nonneg (fun a : Σ c : Colour, I => norm_nonneg _)).2
    exact ⟨hnormFiber, hnormOuter⟩
  have htotal : Summable (fun a : (Σ c : Colour, I) => row a.2 a.1 S) := hnorm.of_norm
  have htsum : (∑' a : (Σ c : Colour, I), row a.2 a.1 S) =
      ∑ c : Colour, target c S := by
    calc
      (∑' a : (Σ c : Colour, I), row a.2 a.1 S) =
          ∑' c : Colour, ∑' i : I, row i c S := htotal.tsum_sigma
      _ = ∑ c : Colour, ∑' i : I, row i c S :=
        tsum_fintype (fun c : Colour => ∑' i : I, row i c S)
      _ = ∑ c : Colour, target c S :=
        Finset.sum_congr rfl (fun c _ => (hrow c).tsum_eq)
  exact htotal.hasSum_iff.mpr htsum

/-- The outer finite source-colour sum of per-colour shape/history HasSum identities. This
reindexing retains every source ordinal, cut leg and compatible history in the occurrence index.
-/
theorem selectedP180ScalarOccurrenceSetwiseSum
    {Y : Type*} (row : SelectedP180ShapeHistory → Colour → Set Y → ℂ)
    (target : Colour → Set Y → ℂ) (S : Set Y)
    (hrow : ∀ col, HasSum (fun o : SelectedP180ShapeHistory => row o col S)
      (target col S)) :
    HasSum (fun o : SelectedP180ScalarOccurrence => row o.2 o.1 S)
      (∑ col : Colour, target col S) := by
  letI : Countable SelectedP180ShapeHistory := selectedP180ShapeHistory_countable
  exact selectedP180OccurrenceColourSetwiseSum row target S hrow

/-- Sum the actual selected lattice history rows over their source-colour summands, provided the
marked-child/line telescope has been proved for each fixed colour. -/
theorem selectedP180LatticeOccurrenceSetwiseSum_of_perColourRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (Ltor : ℝ) [Fact (0 < packet7InitialRadius D / 2 * Ltor)]
    (U : SelectedPlaneWords) (anchor : Fin 0 ⊕ Fin 2)
    (target : Colour → Set ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) → ℂ)
    (S : Set ((Fin 0 ⊕ Fin 2) → ℝ × ℝ))
    (hrow : ∀ col, HasSum
      (fun o : SelectedP180ShapeHistory =>
        (selectedP180LatticeOccurrenceTerm D g j Ltor U col anchor o) S)
      (target col S)) :
    HasSum (fun o : SelectedP180ScalarOccurrence =>
      (selectedP180LatticeOccurrenceTerm D g j Ltor U o.1 anchor o.2) S)
      (∑ col : Colour, target col S) := by
  exact selectedP180ScalarOccurrenceSetwiseSum
    (fun o col S => (selectedP180LatticeOccurrenceTerm D g j Ltor U col anchor o) S)
    target S hrow

/-- Sum the actual selected plane history rows over their source-colour summands, provided the
marked-child/line telescope has been proved for each fixed colour. -/
theorem selectedP180PlaneOccurrenceSetwiseSum_of_perColourRows
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (anchor : Fin 0 ⊕ Fin 2)
    (target : Colour → Set ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) → ℂ)
    (S : Set ((Fin 0 ⊕ Fin 2) → ℝ × ℝ))
    (hrow : ∀ col, HasSum
      (fun o : SelectedP180ShapeHistory =>
        (selectedP180PlaneOccurrenceTerm D g j U col anchor o) S)
      (target col S)) :
    HasSum (fun o : SelectedP180ScalarOccurrence =>
      (selectedP180PlaneOccurrenceTerm D g j U o.1 anchor o.2) S)
      (∑ col : Colour, target col S) := by
  exact selectedP180ScalarOccurrenceSetwiseSum
    (fun o col S => (selectedP180PlaneOccurrenceTerm D g j U col anchor o) S)
    target S hrow

/-- Sum per-colour occurrence readouts at a fixed transfer. The occurrence order is outside the
colour binder only after this theorem's explicit dependent-sum reindexing. -/
theorem selectedP180OccurrenceColourReadoutSum
    {I : Type*} [Countable I]
    (row : I → Colour → P → ℂ) (target : Colour → P → ℂ) (p : P)
    (hrow : ∀ c, HasSum (fun i : I => row i c p) (target c p)) :
    HasSum (fun a : Σ c : Colour, I => row a.2 a.1 p) (∑ c : Colour, target c p) := by
  classical
  have hnormFiber : ∀ c : Colour, Summable (fun i : I => ‖row i c p‖) :=
    fun c => (hrow c).summable.norm
  have hnormOuter : Summable (fun c : Colour => ∑' i : I, ‖row i c p‖) :=
    (hasSum_fintype (fun c : Colour => ∑' i : I, ‖row i c p‖)).summable
  have hnorm : Summable (fun a : (Σ c : Colour, I) => ‖row a.2 a.1 p‖) := by
    apply (summable_sigma_of_nonneg (fun a : Σ c : Colour, I => norm_nonneg _)).2
    exact ⟨hnormFiber, hnormOuter⟩
  have htotal : Summable (fun a : (Σ c : Colour, I) => row a.2 a.1 p) := hnorm.of_norm
  have htsum : (∑' a : (Σ c : Colour, I), row a.2 a.1 p) =
      ∑ c : Colour, target c p := by
    calc
      (∑' a : (Σ c : Colour, I), row a.2 a.1 p) =
          ∑' c : Colour, ∑' i : I, row i c p := htotal.tsum_sigma
      _ = ∑ c : Colour, ∑' i : I, row i c p :=
        tsum_fintype (fun c : Colour => ∑' i : I, row i c p)
      _ = ∑ c : Colour, target c p :=
        Finset.sum_congr rfl (fun c _ => (hrow c).tsum_eq)
  exact htotal.hasSum_iff.mpr htsum

/-- If per-colour occurrence telescopes at `q` and zero are calibrated to the two runs, the
same-cut adapter yields the centered lattice-minus-plane identity. This theorem aggregates those
inputs; it does not construct the selected-run occurrence telescopes. -/
theorem selectedP180CenteredDifference_of_occurrenceColourRows
    {I J : Type*} [Countable I] [Countable J]
    (L Psh Llocal Plocal : P → ℂ)
    (Lrow : I → Colour → P → ℂ) (Prow : J → Colour → P → ℂ)
    (Lterm Pterm : Colour → P → ℂ) (q : P) (E : ℂ)
    (hLq : ∀ c, HasSum (fun i : I => Lrow i c q) (Lterm c q))
    (hL0 : ∀ c, HasSum (fun i : I => Lrow i c 0) (Lterm c 0))
    (hPq : ∀ c, HasSum (fun i : J => Prow i c q) (Pterm c q))
    (hP0 : ∀ c, HasSum (fun i : J => Prow i c 0) (Pterm c 0))
    (hLcal : ∀ k, ∑ c : Colour, Lterm c k = L k - Llocal k)
    (hPcal : ∀ k, ∑ c : Colour, Pterm c k = Psh k - Plocal k)
    (hselected : Psh q = E) (hlocal : ∀ k, Llocal k = Plocal k) :
    (L q - E) - (L 0 - Psh 0) =
    (∑' a : (Σ c : Colour, I), (Lrow a.2 a.1 q - Lrow a.2 a.1 0)) -
        (∑' a : (Σ c : Colour, J), (Prow a.2 a.1 q - Prow a.2 a.1 0)) := by
  have hLq' := selectedP180OccurrenceColourReadoutSum Lrow Lterm q hLq
  have hL0' := selectedP180OccurrenceColourReadoutSum Lrow Lterm 0 hL0
  have hPq' := selectedP180OccurrenceColourReadoutSum Prow Pterm q hPq
  have hP0' := selectedP180OccurrenceColourReadoutSum Prow Pterm 0 hP0
  have hLq'' : HasSum (fun a : (Σ c : Colour, I) => Lrow a.2 a.1 q)
      (L q - Llocal q) := by rw [← hLcal q]; exact hLq'
  have hL0'' : HasSum (fun a : (Σ c : Colour, I) => Lrow a.2 a.1 0)
      (L 0 - Llocal 0) := by rw [← hLcal 0]; exact hL0'
  have hPq'' : HasSum (fun a : (Σ c : Colour, J) => Prow a.2 a.1 q)
      (Psh q - Plocal q) := by rw [← hPcal q]; exact hPq'
  have hP0'' : HasSum (fun a : (Σ c : Colour, J) => Prow a.2 a.1 0)
      (Psh 0 - Plocal 0) := by rw [← hPcal 0]; exact hP0'
  exact TiltedIsing.Impl.RG.Weak51.FiniteWindow.packet9TwoVertexCenteredDifference_eq_markedRows_of_rowSums
    (A := (Σ c : Colour, I)) (B := (Σ c : Colour, J))
    L Psh Llocal Plocal (fun a p => Lrow a.2 a.1 p)
    (fun a p => Prow a.2 a.1 p) q E hLq'' hL0'' hPq'' hP0'' hselected hlocal

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
