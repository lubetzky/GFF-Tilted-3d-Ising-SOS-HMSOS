-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredStepChange
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickSlots

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SineChange
import Mathlib.Tactic

/-! # Occurrence marks in the centered read

The scalar of each complete centered label uses the original forest cube.
The source read subtracts the carry before pricing the outgoing-ratio mark.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- At each complete centered label use one child, line or residual-entry
mark at a time, including when the source and difference paths share the
same child. The signed sine differences belong to the matrices in the marks. -/
theorem item5_centeredRowChange_eq_integrated_marks {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (g g' : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (U U' : Fin (r + 1) → Item5InputComponent.Value)
    (z : Fin (q + q + n) → JetLeg × Pt) :
    let child i := item5CenteredChild a mask (U i) i z
    let child' i := item5CenteredChild a mask (U' i) i z
    let C := item5CenteredCovariance g (fun i => (child i).1) z
    let C' := item5CenteredCovariance g' (fun i => (child' i).1) z
    item5CenteredRowChange a h mask g g' U U' z =
      (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
        (∫ u in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
          ∑ mark : Item5WickMark h,
            item5WickMarkValue a h u C C' (fun i => (child i).2) (fun i => (child' i).2) mark) *
        (Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
          (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n)) := by
  intro child child' C C'
  simp only [item5_sum_wickMarkValue]
  rfl

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The finite relative probe on an alternating contraction, before
the outgoing normalization. -/
noncomputable def centeredBilinearProbe (P : Finset (Fin 2 → Pt))
    (e : CoefficientRgEdge) (v w : Fin 2) (K : Raw) : ℂ :=
  let l : Fin 2 → JetLeg :=
    fun i => ((![jetBlackLabel v, jetWhiteLabel w] : Fin 2 → Fin 4) i, JetMultiIndex.zero)
  ∑ x ∈ P, jetKernelOneStepAlternating (K 2) l (fun i => x i + anchor e)

/-- The quotient difference separates the canonical centered Wick changes
from the outgoing-ratio change. Only the old contracted read multiplies
the changed divisor, including at the birth shell of a unit insertion. -/
theorem centeredBilinearIncrement_sub_eq_centeredChange (X Y : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    let H : Hist j := fun i => X.history i.val
    let H' : Hist j := fun i => Y.history i.val
    let V := X.centeredPrefix F j
    let W := Y.centeredPrefix F j
    let probe := centeredBilinearProbe P e v w
    Y.centeredBilinearIncrement F P j e v w - X.centeredBilinearIncrement F P j e v w =
      probe (V.unalternatedChange W H H' (X.source j) (Y.source j)
        (F.lattice j) (X.paired j) (Y.paired j) [e]) / (1 + Y.outgoing j) +
      probe (V.unalternated H (X.source j) (F.lattice j) (X.paired j) [e]) *
        ((1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹) := by
  intro H H' V W probe
  rw [V.unalternatedChange_eq_sub W H H' (X.source j) (Y.source j) (F.lattice j)
    (X.paired j) (Y.paired j) [e]]
  let K := V.unalternated H (X.source j) (F.lattice j) (X.paired j) [e]
  let L := W.unalternated H' (Y.source j) (F.lattice j) (Y.paired j) [e]
  have hp : probe (sourceRGRawSub L K) = probe L - probe K := by
    simp only [probe, centeredBilinearProbe, jetKernelOneStepAlternating, sourceRGRawSub,
      mul_sub, Finset.sum_sub_distrib]
  change probe L / (1 + Y.outgoing j) - probe K / (1 + X.outgoing j) =
    probe (sourceRGRawSub L K) / (1 + Y.outgoing j) +
      probe K * ((1 + Y.outgoing j)⁻¹ - (1 + X.outgoing j)⁻¹)
  rw [hp]
  simp only [div_eq_mul_inv]
  ring

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
