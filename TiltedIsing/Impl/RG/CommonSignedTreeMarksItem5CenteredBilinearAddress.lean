-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredChronology
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredUnmarkedAddress

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredLocalMarks
import Mathlib.Tactic

/-! # Occurrence addresses for the generated bilinear and unit column

Each probe retains a relative position and an exterior permutation.
The divisor mark uses the complete old Wick row at that same probe.
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The mark on the contracted numerator and the change of the outgoing
ratio use different signed atoms with common relative probes. -/
abbrev Item5BilinearMark (e : CoefficientRgEdge) :=
  Σ _ : Fin 2 → Pt, Σ _ : Equiv.Perm (Fin 2),
    Item5FieldRootAddress 2 [e] ⊕ Item5UnmarkedFieldAddress 2 [e]

namespace Item5BilinearMark

variable {D : KernelChart}

/-- Use the same selected position, exterior permutation and centered
placement across both terms of the normalized difference. -/
noncomputable def window (D : KernelChart) (j : ℕ) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (e : CoefficientRgEdge) : Finset (Item5BilinearMark e) :=
  P.sigma fun x => Finset.univ.sigma fun π : Equiv.Perm (Fin 2) =>
    let y := fun i => x (π i) + anchor e
    (Item5FieldRootAddress.window (e := [e]) D j (F.lattice j) y).disjSum
      (Item5UnmarkedFieldAddress.window (e := [e]) D j (F.lattice j) y)

/-- The ratio mark multiplies just the old contracted numerator.
The direct source carry has already canceled. -/
noncomputable def coefficient (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) (b : Item5BilinearMark e) : ℂ :=
  let π := b.2.1
  let l : Fin 2 → JetLeg :=
    fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) (π i), JetMultiIndex.zero)
  let x := fun i => b.1 (π i) + anchor e
  let c : ℂ := ((2 : ℕ).factorial : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ)
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  let V := X.centeredPrefix F j
  let W := Y.centeredPrefix F j
  match b.2.2 with
  | .inl i => c * Item5FieldRootAddress.coefficient V W H H' (X.source j) (Y.source j)
      (X.paired j) (Y.paired j) l x i * (1 + Y.outgoing j)⁻¹
  | .inr i => c * Item5UnmarkedFieldAddress.coefficient V H (X.source j) (X.paired j) l x i *
      ((1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹)

/-- The entire carry-subtracted bilinear comparison reassembles on actual
marks, including the unmarked row multiplied by the ratio change. -/
theorem sum_window (X Y : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (P : Finset (Fin 2 → Pt)) (j : ℕ) (e : CoefficientRgEdge) (v w : Fin 2) :
    (∑ i ∈ window D j F P e, coefficient X Y F j e v w i) =
      Item5Observation.addressedBilinear X Y F P j e v w := by
  simp only [window, coefficient, Finset.sum_sigma, Finset.sum_disjSum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Item5FieldRootAddress.sum_window,
    Item5UnmarkedFieldAddress.sum_window, Item5Observation.addressedBilinear,
    Item5PrimitivePrefix.centeredBilinearProbe, jetKernelOneStepAlternating,
    Item5CenteredState.addressedContraction_eq, div_eq_mul_inv, mul_assoc]
  simp only [Finset.sum_mul, Function.comp_def, mul_assoc]

end Item5BilinearMark

end TiltedIsing.Impl.RG.Packet3
