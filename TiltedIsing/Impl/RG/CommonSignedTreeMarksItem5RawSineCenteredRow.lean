-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineComponentLabel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineGroupedCoefficient

/-! # The complete raw component channel is the production centered row -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

variable {r q n : ℕ} {d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

private theorem centeredChild_sineLeaf_of_label [Nontrivial (Fin (r + 1))]
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (p : Fin 2 → ℝ × ℝ) (i : Fin (r + 1))
    (z : Fin (q + q + n) → JetLeg × Pt) :
    let L := U.sineLeaf (d := d) i (Prod.fst ∘ z)
    let l (j : Fin (d.words i).length) := (z ((d.words i).get j)).1
    let x (j : Fin (d.words i).length) := (z ((d.words i).get j)).2
    (∀ leaf, L = some leaf → x leaf.moving = x leaf.fixed) →
    let child := item5CenteredChild d mask U i z
    (∀ j, child.1.bind (fun leaf => if j = leaf.moving then some leaf.axis else none) =
      L.bind (fun leaf => if j = leaf.moving then some leaf.axis else none)) ∧
    child.2 = L.elim (sourceRGRawMaskedInput d mask (fun _ => U.displacedRaw p) i l x)
      (fun leaf => if mask i l then leaf.amplitude else 0) := by
  intro L l x hc child
  rcases hs : U.slope with _ | ⟨⟨w, a⟩, c⟩
  · constructor
    · intro j
      simp only [child, item5CenteredChild, L, Item5InputComponent.Value.sineLeaf, hs, Option.bind_none]
    · simp only [child, item5CenteredChild, L, Item5InputComponent.Value.sineLeaf, hs,
        Option.bind_none, Option.elim_none, Item5InputComponent.Value.displacedRaw, sourceRGRawMaskedInput, l, x]
  · cases he : item5OrientedSlope d i (Prod.fst ∘ z) w a with
    | none =>
      have hn : L = none := by simp only [L, Item5InputComponent.Value.sineLeaf, hs,
        Option.bind_some, he, Option.map_none]
      refine ⟨fun _ => ?_, ?_⟩
      · simp only [child, item5CenteredChild, hs, he, hn, Option.bind_none]
      · have hz := U.displacedRaw_eq_zero_of_no_sineLeaf h i (Prod.fst ∘ z) p w a c hs hn x
        simp only [child, item5CenteredChild, hs, he, hn, Option.elim_none, sourceRGRawMaskedInput]
        change 0 = if mask i l then _ else 0
        have hz' : U.displacedRaw p (d.words i).length l x = 0 := hz
        rw [hz']
        split <;> rfl
    | some leaf =>
      let V : WickSineLeaf d i := { leaf with coefficient := c }
      have hv : L = some V := by simp only [L, Item5InputComponent.Value.sineLeaf, hs,
        Option.bind_some, he, Option.map_some, V]
      have hx : x leaf.moving = x leaf.fixed := hc V hv
      have ha : c * leaf.amplitude = V.amplitude := by
        obtain ⟨_, _, ha, _⟩ := item5OrientedSlope_spec he
        simp only [WickSineLeaf.amplitude, V, ha, one_mul, mul_assoc]
      constructor
      · intro j
        simp only [child, item5CenteredChild, hs, he, hv, Option.bind_some]
        rfl
      · simp only [child, item5CenteredChild, hs, he, hv, Option.elim_some, ha]
        change (if mask i l ∧ x leaf.moving = x leaf.fixed then V.amplitude else 0) =
          if mask i l then V.amplitude else 0
        simp only [hx, and_true]

/-- Each actual prepared component uses the same contracted axes and
centered amplitude as the explicit grouped row. A missing orientation
gives a zero raw factor, including at a masked color. -/
theorem item5CenteredRow_eq_rawComponentChannel_of_centered [Nontrivial (Fin (r + 1))]
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Fin (r + 1) → Item5InputComponent.Value) (p : Fin 2 → ℝ × ℝ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (z : Fin (q + q + n) → JetLeg × Pt) :
    let L i := (U i).sineLeaf (d := d) i (Prod.fst ∘ z)
    let l i (j : Fin (d.words i).length) := (z ((d.words i).get j)).1
    let x i (j : Fin (d.words i).length) := (z ((d.words i).get j)).2
    (∀ i leaf, L i = some leaf → x i leaf.moving = x i leaf.fixed) →
    item5CenteredRow d h mask g U z =
      (∏ i, (L i).elim
        (sourceRGRawMaskedInput d mask (fun k => (U k).displacedRaw p) i (l i) (x i))
        (fun leaf => if mask i (l i) then leaf.amplitude else 0)) *
        renormalizedVertexBBFChannel d (item5CenteredCovariance g L z) h.1.val h.2.val := by
  intro L l x hc
  let A i := item5CenteredChild d mask (U i) i z
  have hi (i : Fin (r + 1)) := centeredChild_sineLeaf_of_label h mask (U i) p i z (hc i)
  have haxes : wickSineAxis (fun i => (A i).1) = wickSineAxis L := by
    funext k
    obtain ⟨⟨i, j⟩, rfl⟩ := d.wordSlotsEquiv.surjective k
    change wickSineAxis (fun i => (A i).1) ((d.words i).get j) =
      wickSineAxis L ((d.words i).get j)
    rw [wickSineAxis_get, wickSineAxis_get]
    exact (hi i).1 j
  have hcov : item5CenteredCovariance g (fun i => (A i).1) z = item5CenteredCovariance g L z := by
    funext b w
    simp only [item5CenteredCovariance, haxes]
  unfold item5CenteredRow
  change (∏ i, (A i).2) * renormalizedVertexBBFChannel d
    (item5CenteredCovariance g (fun i => (A i).1) z) h.1.val h.2.val = _
  rw [hcov]
  congr 1
  exact Finset.prod_congr rfl fun i _ => (hi i).2

/-- The signed infinite sum for a prepared component at one complete label
and one Wick history is the centered coefficient sum. The retained positions
and the raw child queries are restored at the original common translation. -/
theorem wickHistory_preparedComponent_eq_centered_of_summable [Nontrivial (Fin (r + 1))]
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Fin (r + 1) → Item5InputComponent.Value) (p : Fin 2 → ℝ × ℝ)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (t : Pt) (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt) :
    let L i := (U i).sineLeaf (d := d) i α
    let k := wickSinePivot L pivot
    let e := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root k
    let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z ((d.words root).get (k root))).2 = 0}
    let Y := (i : Fin (r + 1)) → {y : {y : Fin (d.words i).length → JetLeg × Pt //
      (y (k i)).2 = 0} // wickSineRelativeCenter (L i) y.val}
    let X := {x : Fin (r + 1) → Pt // x root = 0}
    let translate (z : Fin (q + q + n) → JetLeg × Pt) := fun k => ((z k).1, (z k).2 + t)
    let test (z : Fin (q + q + n) → JetLeg × Pt) :=
      (fun k => (z k).1) = α ∧ ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j
    let M := sourceRGRawMaskedInput d mask (fun i => (U i).displacedRaw p)
    let A (v : Z) := let z := translate v.val
      if test z then
        jetKernelOneStepInputProduct d M z *
          renormalizedVertexBBFChannel d
            (fun i j => g (z (Fin.castAdd n (Fin.castAdd q i))) (z (Fin.castAdd n (Fin.natAdd q j))))
            h.1.val h.2.val
      else 0
    Summable A →
    (∑' v, A v) = ∑' v : Y × X,
      let z := translate (e.symm ((fun i => (v.1 i).val), v.2)).val
      if test z then item5CenteredRow d h mask g U z else 0 := by
  intro L k e Z Y X translate test M A hA
  have hL (i : Fin (r + 1)) (leaf : WickSineLeaf d i) (hi : L i = some leaf) :=
    (U i).sineLeaf_spec i α p hi
  have hg := wickHistory_rawCoefficient_eq_grouped_of_summable d 1 h mask
    (fun i => (U i).displacedRaw p) L g root pivot t α u
    (fun i leaf hi => (hL i leaf hi).1) (fun i leaf hi => (hL i leaf hi).2) hA
  refine hg.trans (tsum_congr fun v => ?_)
  let z := translate (e.symm ((fun i => (v.1 i).val), v.2)).val
  change (if test z then _ else 0) = if test z then _ else 0
  by_cases ht : test z
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hcenter (i : Fin (r + 1)) (leaf : WickSineLeaf d i) (hi : L i = some leaf) :
        (z ((d.words i).get leaf.moving)).2 = (z ((d.words i).get leaf.fixed)).2 := by
      have hm : ((v.1 i).val.val leaf.moving).2 = 0 := by
        simpa only [wickSineRelativeCenter, hi, Option.elim_some] using (v.1 i).property
      have hf : ((v.1 i).val.val leaf.fixed).2 = 0 := by
        simpa only [k, wickSinePivot, hi, Option.elim_some] using (v.1 i).val.property
      have hz (j : Fin (d.words i).length) :
          (z ((d.words i).get j)).2 = ((v.1 i).val.val j).2 + v.2.val i + t :=
        congrArg (fun w : JetLeg × Pt => w.2 + t)
          (jetKernelOneStepSpatialEquiv_symm_word d root k (fun i => (v.1 i).val) v.2 i j)
      rw [hz, hz, hm, hf]
    have hlabel : Prod.fst ∘ z = α := ht.1
    have hc := item5CenteredRow_eq_rawComponentChannel_of_centered h mask U p g z
    rw [hlabel] at hc
    exact (hc hcenter).symm
  · rw [ite_eq_right ht, ite_eq_right ht]

end TiltedIsing.Impl.RG.Packet3
