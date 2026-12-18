-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusSourceRootReadout

/-! # Signed root sums at a repeated source on the common grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped BigOperators

/-- Root addresses of the ordered source field at a single shell. -/
abbrev OrderedFieldRoot :=
  Unit ⊕ (JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k : ℕ, JetKernelOneStepColorDatum (k+2)))

/-- The ordered field summand, with carry, self-contraction, and branching
in the conventions of the actual kernel recursion. -/
@[expose] noncomputable def orderedFieldRoot {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord) :
    OrderedFieldRoot → Raw
  | .inl _ => U e
  | .inr (.inl d) => sourceRGRawColorContraction g 1 d.datum (fun _ => U e)
  | .inr (.inr ⟨k,d⟩) => fun n a x => ((k+2).factorial : ℂ)⁻¹ *
      allocate e U (fun K => sourceRGRawColorContraction g (k+2) d K n a x)

private theorem orderedFieldRoot_tsum_split (f : OrderedFieldRoot → ℂ) (hf : Summable f) :
    (∑' i, f i) =
      (f (.inl ()) + ∑' d : JetKernelOneStepCanonicalSelfIndex, f (.inr (.inl d))) +
      ∑' k : ℕ, ∑' d : JetKernelOneStepColorDatum (k+2), f (.inr (.inr ⟨k,d⟩)) := by
  have hself := hf.comp_injective (Sum.inr_injective.comp Sum.inl_injective)
  have hbranch : Summable (fun i : Σ k, JetKernelOneStepColorDatum (k+2) =>
      f (.inr (.inr i))) := hf.comp_injective (Sum.inr_injective.comp Sum.inr_injective)
  have hright := hf.comp_injective Sum.inr_injective
  rw [Summable.tsum_sum (f := f) Summable.of_finite hright,
    Summable.tsum_sum (f := fun i => f (.inr i)) hself hbranch,
    hbranch.tsum_sigma' (fun k => hbranch.sigma_factor k)]
  rw [tsum_fintype (f := fun i : Unit => f (.inl i)), Fintype.sum_unique, add_assoc]

/-- A jointly summable signed root family assembles the literal field
kernel. The sum of branching indices keeps the original factorial. -/
theorem orderedField_eq_tsum_roots_of_summable {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw) (e : SourceWord)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt)
    (h : Summable (fun i => ‖orderedFieldRoot g U e i n a x‖)) :
    orderedField g U e n a x = ∑' i, orderedFieldRoot g U e i n a x := by
  let f (i : OrderedFieldRoot) := orderedFieldRoot g U e i n a x
  have hf : Summable f := h.of_norm
  exact (orderedFieldRoot_tsum_split f hf).symm

/-- Sampling an ordered field at a repeated source is one signed sum
over the actual root addresses and the relative images of the second
mark. The field evaluation is in the retained exterior algebra, and the
phase, both occurrences and all factorials come from the common step. -/
theorem GridModes.orderedField_repeatedReadout_hasSum_of_summable
    {n : ℕ} {p : Fin 2 → ℝ × ℝ} (F : GridModes n) (j : ℕ)
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {E : Finset CoefficientRgEdge} (e : E) (b : Finset (Fin (2*n))) :
    let Y := {a : CoefficientRgEdge //
      a.2 = e.val.2 ∧ anchor a - anchor e.val ∈ F.period}
    let K (i : OrderedFieldRoot × Y) := orderedFieldRoot g U [e.val,i.2.val] i.1
    (∀ d a, Summable (fun v : (OrderedFieldRoot × Y) × (Fin d → Pt) =>
      ‖K v.1 d a v.2‖)) →
    HasSum (fun i => (monomialBasis n).coord b (F.source j (K i)))
      (coefficientRgSourceTaylorReadout
        (fun A => (monomialBasis n).coord b (F.sourceValue 2 j E A (orderedField g U)))
        (fun _ : Fin 2 => e)) := by
  intro Y K hK
  let c := (monomialBasis n).coord b
  let f (i : OrderedFieldRoot × Y) := c (F.source j (K i))
  have hf : Summable f := (F.source_coord_hasSum_of_summable j K hK b).summable
  rw [F.sourceValue_repeatedReadout]
  suffices h : (∑' i, f i) =
      ∑' v : Y, c (F.source j (orderedField g U [e.val,v.val])) by
    rw [← h]
    exact hf.hasSum
  rw [← (Equiv.prodComm Y OrderedFieldRoot).tsum_eq f]
  have hs : Summable (fun (v : Y × OrderedFieldRoot) => f (v.2,v.1)) :=
    hf.comp_injective (Equiv.prodComm Y OrderedFieldRoot).injective
  change (∑' v : Y × OrderedFieldRoot, f (v.2,v.1)) = _
  rw [hs.tsum_prod]
  apply tsum_congr
  intro v
  let L (i : OrderedFieldRoot) := orderedFieldRoot g U [e.val,v.val] i
  have hL (d : ℕ) (a : Fin d → JetLeg) :
      Summable (fun w : OrderedFieldRoot × (Fin d → Pt) => ‖L w.1 d a w.2‖) := by
    let embed (w : OrderedFieldRoot × (Fin d → Pt)) :
        (OrderedFieldRoot × Y) × (Fin d → Pt) := ((w.1,v),w.2)
    have hinj : Function.Injective embed := by
      intro y z h
      exact Prod.ext (congrArg (fun w => w.1.1) h)
        (congrArg (fun w : (OrderedFieldRoot × Y) × (Fin d → Pt) => w.2) h)
    change Summable ((fun w : (OrderedFieldRoot × Y) × (Fin d → Pt) =>
      ‖K w.1 d a w.2‖) ∘ embed)
    exact (hK d a).comp_injective hinj
  have ht := (F.source_coord_hasSum_of_summable j L hL b).tsum_eq
  change (∑' i : OrderedFieldRoot, f (i,v)) =
    c (F.source j (orderedField g U [e.val,v.val]))
  refine ht.trans (congrArg (fun W => c (F.source j W)) ?_)
  funext d a x
  have hinj : Function.Injective (fun (i : OrderedFieldRoot) => (i,x)) :=
    fun _ _ h => congrArg (fun w : OrderedFieldRoot × (Fin d → Pt) => w.1) h
  have hm : Summable (fun i => ‖L i d a x‖) := (hL d a).comp_injective hinj
  exact (orderedField_eq_tsum_roots_of_summable g U _ d a x hm).symm

end TiltedIsing.Impl.RG.Packet3

