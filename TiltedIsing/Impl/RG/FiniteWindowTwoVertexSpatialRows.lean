-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoVertexReferenceRow
public import TiltedIsing.Impl.RG.OnBandTestedDecomposition
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelMarks
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Paths
import Mathlib.Tactic

/-! # Address and pushforward data for two marked source slots

The address retains both ordered source occurrences, their edge colours, the two oriented cut
legs, and the marked occurrence. A push certificate records the row measure and its integrability
along with the tested set identity (§5.7.1 [`sec:sharp-source-flow`]).
-/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.RG.Packet3
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

noncomputable section

/-- A legal occurrence address for one ordered, two-source row. The two source slots remain
distinct labels even if their locations agree; each slot keeps its edge colour and both cut legs.
-/
structure CutAddress (w : Window) (r : Fin 2 → PilotEntry w) where
  tree : OccurrenceTree
  scalesOrdered : tree.ScalesOrdered
  source : Fin 2 → Located tree
  color : Fin 2 → Fin 3
  leg : Fin 2 → Fin 2 → JetLeg
  mark : Located tree
  legParity : ∀ i b, (leg i b).1.val % 2 = b.val
  sourceChirality : ∀ i b,
    packet7C3Chirality (referenceLatticeOrientedFlavor w.D
      (infraredLabelFlavor (leg i b).1)) = (r i).2.2

/-- A push certificate for one signed marked term. Both densities are integrable, and the identity
holds on every measurable set so point masses at zero are retained. -/
structure SpatialPush {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → ℂ) (π : X → Y) where
  row : Packet9PlaneMeasure Y
  measurable_map : Measurable π
  integrable_source : Integrable f μ
  integrable_row : Integrable row.density row.base
  set_integral_eq : ∀ S, MeasurableSet S →
    (∫ y in S, row.density y ∂row.base) = ∫ x in π ⁻¹' S, f x ∂μ

/-- Taking the measurable singleton at zero keeps the contact contribution in the pushed row. -/
theorem SpatialPush.integral_singleton {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X → ℂ) (π : X → Y) (h : SpatialPush μ f π) (y : Y)
    (hsingleton : MeasurableSet ({y} : Set Y)) :
    (∫ z in ({y} : Set Y), h.row.density z ∂h.row.base) =
      ∫ x in π ⁻¹' ({y} : Set Y), f x ∂μ :=
  h.set_integral_eq {y} hsingleton

/-- If the lattice and plane readouts have absolutely summable marked rows, their centered
lattice-minus-plane difference is the sum of the row increments. The reference-row value at the
selected transfer and the common local row are retained explicitly (signed-row ).
This is an algebraic adapter; the actual row-sum identities are separate proof obligations.
-/
theorem packet9TwoVertexCenteredDifference_eq_markedRows_of_rowSums
    {A B : Type*} [Countable A] [Countable B]
    (L P Llocal Plocal : ReferenceSamplingPlane → ℂ)
    (Lrow : A → ReferenceSamplingPlane → ℂ)
    (Prow : B → ReferenceSamplingPlane → ℂ)
    (q : ReferenceSamplingPlane) (E : ℂ)
    (hLq : HasSum (fun a => Lrow a q) (L q - Llocal q))
    (hL0 : HasSum (fun a => Lrow a 0) (L 0 - Llocal 0))
    (hPq : HasSum (fun b => Prow b q) (P q - Plocal q))
    (hP0 : HasSum (fun b => Prow b 0) (P 0 - Plocal 0))
    (hselected : P q = E) (hlocal : ∀ k, Llocal k = Plocal k) :
    (L q - E) - (L 0 - P 0) =
    (tsum (fun a : A => Lrow a q - Lrow a 0)) -
      (tsum (fun b : B => Prow b q - Prow b 0)) := by
  have hLd := hLq.sub hL0
  have hPd := hPq.sub hP0
  have hLD : tsum (fun a : A => Lrow a q - Lrow a 0) =
      (L q - Llocal q) - (L 0 - Llocal 0) := hLd.tsum_eq
  have hPD : tsum (fun b : B => Prow b q - Prow b 0) =
      (P q - Plocal q) - (P 0 - Plocal 0) := hPd.tsum_eq
  calc
    (L q - E) - (L 0 - P 0) =
        ((L q - Llocal q) - (L 0 - Llocal 0)) -
          ((P q - Plocal q) - (P 0 - Plocal 0)) := by
            rw [hselected, hlocal q, hlocal 0]
            ring
    _ = (tsum (fun a : A => Lrow a q - Lrow a 0)) -
        (tsum (fun b : B => Prow b q - Prow b 0)) := by
      rw [← hLD, ← hPD]

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow
