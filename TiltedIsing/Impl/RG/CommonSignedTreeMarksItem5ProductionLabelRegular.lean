-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionLabelGrouping

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegular
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLeafSupport

/-! # Production reassembly when no child can have a displaced slope -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem centeredChild_eq_displacedRaw_of_regular
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (U : Item5InputComponent.Value) (i : Fin (r + 1))
    (hi : U.slope = none ∨ (d.words i).length ≠ 2) (z : Fin (q + q + n) → JetLeg × Pt) :
    item5CenteredChild d mask U i z =
      item5CenteredChild d mask ⟨U.displacedRaw p, none⟩ i z := by
  cases hs : U.slope with
  | none =>
    simp only [item5CenteredChild, Item5InputComponent.Value.displacedRaw, hs]
  | some slope =>
    rcases slope with ⟨⟨w, a⟩, c⟩
    have hdegree := hi.resolve_left (by simp only [hs, reduceCtorEq, not_false_eq_true])
    have hL : item5OrientedSlope d i (Prod.fst ∘ z) w a = none := by
      unfold item5OrientedSlope
      dsimp only
      split
      · rename_i h
        obtain ⟨L, _⟩ := h
        exact (hdegree L.length_eq).elim
      · rfl
    simp only [item5CenteredChild, Item5InputComponent.Value.displacedRaw, hs, hL, JetKernel.smul,
      sineSlope_value_eq_zero_of_ne_two p w a hdegree, mul_zero]
    split <;> rfl

/-- Complete labels reassemble directly into the raw contraction when
the selected components have no displaced slopes at their child degrees.
This applies at every arity and also at canonical unary colors retaining
two or more fields. -/
theorem Item5CenteredState.preparedContraction_eq_tsum_centerRows_of_regularComponents
    {D : KernelChart} {j r q n : ℕ} (V : Item5CenteredState D) (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : SourceWord)
    (owner : Fin e.length → Fin (r + 1))
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (d.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let S := Finset.univ.pi (fun i => selection D j (subword e owner i))
    let row (h : ChannelIx d) (b : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent)
        (z : Fin (q + q) → JetLeg × Pt) :=
      item5CenteredRow d h mask g
        (fun i => V.component H Γ (subword e owner i) (b i (Finset.mem_univ i)))
        (jetKernelOneStepOccurrences z l x)
    (∀ b ∈ S, ∀ i,
      (V.component H Γ (subword e owner i) (b i (Finset.mem_univ i))).slope = none ∨
        (d.words i).length ≠ 2) →
    (∀ h b, b ∈ S → Summable (row h b)) →
      jetKernelOneStepContraction d g
        (sourceRGRawMaskedInput d mask (fun i => V.prepared H Γ (subword e owner i))) l x =
        ∑ h : ChannelIx d, ∑ b ∈ S, ∑' z, row h b z := by
  intro S row hregular hs
  rw [jetKernelOneStepContraction]
  calc
    _ = ∑' z : Fin (q + q) → JetLeg × Pt, ∑ h : ChannelIx d, ∑ b ∈ S, row h b z := by
      apply tsum_congr
      intro z
      let y := jetKernelOneStepOccurrences z l x
      let U (b : (i : Fin (r + 1)) → i ∈ Finset.univ → Item5InputComponent) (i : Fin (r + 1)) :=
        V.component H Γ (subword e owner i) (b i (Finset.mem_univ i))
      rw [item5_bbf_eq_sum_channels d heven, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [V.preparedProduct_eq_sum_displacedRaw H Γ e d mask owner y, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      have hc (i : Fin (r + 1)) := centeredChild_eq_displacedRaw_of_regular
        (p := D.p) d mask (U b i) i (hregular b hb i) y
      have hr : row h b z = item5CenteredRow d h mask g
          (fun i => ⟨(U b i).displacedRaw D.p, none⟩) y := by
        let eval (k : (i : Fin (r + 1)) → Option (WickSineLeaf d i) × ℂ) :=
          (∏ i, (k i).2) * renormalizedVertexBBFChannel d
            (item5CenteredCovariance g (fun i => (k i).1) y) h.1.val h.2.val
        exact congrArg eval (funext hc)
      rw [hr, item5_centeredRow_regular]
      rfl
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun h _ => summable_sum (s := S) (hs h))]
      exact Finset.sum_congr rfl (fun h _ => Summable.tsum_finsetSum (hs h))

end TiltedIsing.Impl.RG.Packet3
