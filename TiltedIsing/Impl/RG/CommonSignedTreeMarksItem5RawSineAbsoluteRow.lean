-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineCenteredRow

/-! # Absolute placement in the production sine coefficient -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private def absolutePlacementEquiv {N : ℕ} (k : Fin N) :
    Pt × {z : Fin N → JetLeg × Pt // (z k).2 = 0} ≃ (Fin N → JetLeg × Pt) where
  toFun p j := ((p.2.val j).1, (p.2.val j).2 + p.1)
  invFun z := ((z k).2, ⟨fun j => ((z j).1, (z j).2 - (z k).2), sub_self _⟩)
  left_inv := by
    rintro ⟨t, z⟩
    apply Prod.ext
    · change (z.val k).2 + t = t
      rw [z.property, zero_add]
    · apply Subtype.ext
      funext j
      change ((z.val j).1, (z.val j).2 + t - ((z.val k).2 + t)) = z.val j
      rw [z.property, zero_add, add_sub_cancel_right]
  right_inv z := by
    funext j
    change ((z j).1, (z j).2 - (z k).2 + (z k).2) = z j
    rw [sub_add_cancel]

private theorem summable_translatedPlacement {N : ℕ} (k : Fin N)
    (f : (Fin N → JetLeg × Pt) → ℂ) (hf : Summable f) (t : Pt) :
    Summable (fun v : {z : Fin N → JetLeg × Pt // (z k).2 = 0} =>
      f (fun j => ((v.val j).1, (v.val j).2 + t))) := by
  let Z := {z : Fin N → JetLeg × Pt // (z k).2 = 0}
  let E := absolutePlacementEquiv k
  let insertAtRoot (v : Z) : Pt × Z := (t, v)
  have hi : Function.Injective insertAtRoot := fun _ _ h => congrArg Prod.snd h
  exact hf.comp_injective (E.injective.comp hi)

private theorem tsum_absolutePlacement {N : ℕ} (k : Fin N)
    (f : (Fin N → JetLeg × Pt) → ℂ) (hf : Summable f) :
    (∑' z, f z) = ∑' t : Pt, ∑' v : {z : Fin N → JetLeg × Pt // (z k).2 = 0},
      f (fun j => ((v.val j).1, (v.val j).2 + t)) := by
  let E := absolutePlacementEquiv k
  have hE := E.summable_iff.mpr hf
  exact (E.tsum_eq f).symm.trans (hE.tsum_prod' (summable_translatedPlacement k f hf))

/-- Sum the equality of complete-fibre rows over all absolute
root placements. In the vacuum case there are no retained field
positions, so the sum over the common translation is essential. -/
theorem wickHistory_preparedAbsoluteComponent_eq_centered_of_summable
    {r q n : ℕ} [Nontrivial (Fin (r + 1))]
    {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Fin (r + 1) → Item5InputComponent.Value) (p : Fin 2 → ℝ × ℝ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt) :
    let L i := (U i).sineLeaf (d := d) i α
    let k := wickSinePivot L pivot
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
    let Y := (i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt //
      (y (k i)).2 = 0} // wickSineRelativeCenter (L i) y.val}
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let test (z : Fin (q + q + n) → JetLeg × Pt) :=
      (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j
    let M := sourceRGRawMaskedInput d mask (fun i => (U i).displacedRaw p)
    let row (z : Fin (q + q + n) → JetLeg × Pt) :=
      if test z then jetKernelOneStepInputProduct d M z *
        renormalizedVertexBBFChannel d
          (fun i j => g (z (Fin.castAdd n (Fin.castAdd q i))) (z (Fin.castAdd n (Fin.natAdd q j))))
          h.1.val h.2.val else 0
    Summable row →
    (∑' z, row z) = ∑' t : Pt, ∑' v : Y × X,
      let y := (e.symm ((fun i => (v.1 i).val), v.2)).val
      let z := fun k => ((y k).1, (y k).2 + t)
      if test z then item5CenteredRow d h mask g U z else 0 := by
  intro L k e Y X test M row hrow
  let pivotSlot := (d.words root).get (k root)
  refine (tsum_absolutePlacement pivotSlot row hrow).trans (tsum_congr fun t => ?_)
  have ht := summable_translatedPlacement pivotSlot row hrow t
  exact wickHistory_preparedComponent_eq_centered_of_summable h mask U p g root pivot t α u ht

end TiltedIsing.Impl.RG.Packet3
