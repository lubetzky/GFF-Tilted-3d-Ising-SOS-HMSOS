-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SelectedChild
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5JointFinitePrefix

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport
import Mathlib.Tactic

/-! # Common finite evaluator on complete centered occurrences

The placement window acts on centers. At a slope child the moving
occurrence is contracted and the fixed occurrence stays in its original
slot. Consequently the window is independent of the signed displacement.
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The two local slope occurrences have independent labels even in the
same flavor and direction. The empty allocated word uses the ordinary
components, and the nonempty word uses the positive component. -/
inductive Item5InputComponent
  | regular
  | mass (w : Fin 2)
  | oldSlope (w axis : Fin 2)
  | kinetic (w axis : Fin 2)
  | quartic
  deriving DecidableEq

namespace Item5InputComponent

/-- All prepared components, with old-local and kinetic slopes separate. -/
def all : Finset Item5InputComponent :=
  {regular, quartic} ∪ Finset.univ.image mass ∪
    (Finset.univ : Finset (Fin 2 × Fin 2)).image (fun wa => oldSlope wa.1 wa.2) ∪
    (Finset.univ : Finset (Fin 2 × Fin 2)).image (fun wa => kinetic wa.1 wa.2)

/-- A component of the input before its color mask and source allocation. -/
structure Value where
  regular : Raw
  slope : Option ((Fin 2 × Fin 2) × ℂ)

end Item5InputComponent

/-- A slope orientation is selected from the labels and original occurrence
slots alone. The selection is independent of position, side and cutoff. -/
noncomputable def item5OrientedSlope {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (i : Fin (r + 1)) (l : Fin (q + q + n) → JetLeg) (w axis : Fin 2) :
    Option (WickSineLeaf a i) := by
  classical
  let P (L : WickSineLeaf a i) : Prop := L.flavor = w ∧ L.axis = axis ∧ L.coefficient = 1 ∧
    (fun k : Fin 2 => l ((a.words i).get (Fin.cast L.length_eq.symm (L.order k)))) =
      jetQuadraticWord w JetMultiIndex.zero
  exact if h : ∃ L, P L then some (Classical.choose h) else none

/-- Evaluate the centered child at its original color and allocation.
A slope is supported on coincident centers, with its signed displacement
weight reserved for the complete Wick contraction. -/
noncomputable def item5CenteredChild {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) : Option (WickSineLeaf a i) × ℂ := by
  classical
  let l (k : Fin (a.words i).length) := (z ((a.words i).get k)).1
  let x (k : Fin (a.words i).length) := (z ((a.words i).get k)).2
  exact match U.slope with
  | none => (none, if mask i l then U.regular (a.words i).length l x else 0)
  | some ((w, axis), c) =>
    match item5OrientedSlope a i (Prod.fst ∘ z) w axis with
    | none => (none, 0)
    | some L => (some L, if mask i l ∧ x L.moving = x L.fixed then c * L.amplitude else 0)

/-- Contracted pairings after summing the selected signed displacements.
Each axis depends only on the original ordered child component. -/
noncomputable def item5CenteredCovariance {r q n : ℕ}
    {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (L : (i : Fin (r + 1)) → Option (WickSineLeaf a i))
    (z : Fin (q + q + n) → JetLeg × Pt) : Matrix (Fin q) (Fin q) ℂ :=
  fun b d =>
    let i := Fin.castAdd n (Fin.castAdd q b)
    let j := Fin.castAdd n (Fin.natAdd q d)
    sineWickCovariance g (wickSineAxis L i) (wickSineAxis L j) (z i) (z j)

/-- Full grouped row for one ordered allocation and one choice of input
components. The exterior average is performed by the caller. -/
noncomputable def item5CenteredRow {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) : ℂ :=
  let child i := item5CenteredChild a mask (U i) i z
  let C := item5CenteredCovariance g (fun i => (child i).1) z
  (∏ i, (child i).2) * renormalizedVertexBBFChannel a C h.1.val h.2.val

/-- The finite sum for a complete color datum before the exterior average.
The position window is used only for centered positions. -/
noncomputable def item5CenteredContraction {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (S : SourceWord → Finset Item5InputComponent)
    (U : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (l : Fin n → JetLeg) (x : Fin n → Pt) : ℂ := by
  classical
  exact (e.length.factorial : ℂ)⁻¹ * ((r + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization a *
      ∑ owner : Fin e.length → Fin (r + 1),
        (∏ i, ((subword e owner i).length.factorial : ℂ)) *
        ∑ h : ChannelIx a, ∑ z ∈ Z,
          ∑ c ∈ Finset.univ.pi (fun i => S (subword e owner i)),
            item5CenteredRow a h mask g (fun i => U (subword e owner i) i
              (c i (Finset.mem_univ i))) (jetKernelOneStepOccurrences z l x)

end TiltedIsing.Impl.RG.Packet3
