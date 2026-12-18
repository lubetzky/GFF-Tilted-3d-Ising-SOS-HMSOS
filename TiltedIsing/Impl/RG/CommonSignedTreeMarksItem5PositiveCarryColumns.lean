-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearUnits

import Mathlib.Tactic

/-! # Column mass of the positive inherited carry -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PositiveTrimColumn

private theorem forward_derivative_of_positiveJet {Z : Item5SamplingWindow}
    (D : KernelChart) (j : ℕ) (c : Item5PositiveTrimColumn 0 Z)
    (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (hi : c.input D j = .bilinear e l x)
    (hw : (c.1.relativeTrimProbe D j c.2.val).weight ≠ 0)
    (hl : 1 ≤ jetWordOrder l) :
    c.toBilinearForward.2 = .inl () := by
  have he := c.recover_bilinear_of_ne_zero D j e l x hi hw
  have h := (congrArg (fun p : Item5RelativeSourceSlot 0 × Item5SourceTrimAddress =>
    p.1.trimInput D j p.2) he).symm.trans hi
  change (c.toBilinearForward.output e l x).trimInput D j (c.toBilinearForward.probe x) = _ at h
  generalize c.toBilinearForward = f at h ⊢
  rcases f with ⟨π, u | ⟨i, a, y⟩⟩
  · cases u
    rfl
  · let o := Item5SourceTrimAddress.bilinearSampleOutput 0 (Prod.fst ∘ l) x i a y
    change (Item5RelativeSourceSlot.bilinear e (o.1 ∘ π.symm) (o.2 ∘ π.symm)).trimInput
      D j (.inr (π, .inr (x, i, a, y))) = _ at h
    rw [Item5RelativeSourceSlot.trimInput_bilinear_sample] at h
    have hz : (fun k : Fin 2 => (((o.1 ∘ π.symm) (π k)).1, JetMultiIndex.zero)) = l :=
      congrArg Prod.snd ((Sigma.mk.inj_iff.mp h).2.eq :
        ((x, e), fun k : Fin 2 => (((o.1 ∘ π.symm) (π k)).1, JetMultiIndex.zero)) =
          ((x, e), l))
    rw [← hz] at hl
    simp [jetWordOrder, JetMultiIndex.zero, JetMultiIndex.order] at hl

private theorem tsum_bilinear_weight_le_of_positiveJet {Z : Item5SamplingWindow}
    (D : KernelChart) (j : ℕ) (e : Item5PinnedSources 0 0) (l : Fin 2 → JetLeg)
    (x : Fin 2 → Pt) (hl : 1 ≤ jetWordOrder l)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) :
    (∑' c : {c : Item5PositiveTrimColumn 0 Z // c.input D j = .bilinear e l x},
      c.val.weight D j κ b t t) ≤ 1 := by
  let r := Item5RelativeSourceSlot.bilinear e l x
  let I := {c : Item5PositiveTrimColumn 0 Z // c.input D j = r}
  let U : Set I := {c | (c.val.1.relativeTrimProbe D j c.val.2.val).weight ≠ 0}
  let W (c : I) := c.val.weight D j κ b t t
  have hU : Function.support W ⊆ U := by
    intro c hc
    change (c.val.1.relativeTrimProbe D j c.val.2.val).weight ≠ 0
    intro h
    exact hc (by simp only [W, weight, h, enorm_zero, mul_zero, ENNReal.zero_div])
  let perm (c : U) := c.val.val.toBilinearForward.1
  have hderiv (c : U) : c.val.val.toBilinearForward = (perm c, .inl ()) :=
    Prod.ext rfl (c.val.val.forward_derivative_of_positiveJet D j e l x c.val.property
      c.property hl)
  have hinj : Function.Injective perm := by
    intro c d h
    let lift (a : U) : {c : Item5PositiveTrimColumn 0 Z //
        c.input D j = r ∧ (c.1.relativeTrimProbe D j c.2.val).weight ≠ 0} :=
      ⟨a.val.val, a.val.property, a.property⟩
    have he : (lift c).val.toBilinearForward = (lift d).val.toBilinearForward := by
      change c.val.val.toBilinearForward = d.val.val.toBilinearForward
      rw [hderiv c, hderiv d, h]
    have he := toBilinearForward_injective_of_input (Z := Z) D j e l x he
    have hcol : c.val.val = d.val.val := congrArg (fun a => a.val) he
    exact Subtype.ext (Subtype.ext hcol)
  have hbound (c : U) : W c.val ≤ ENNReal.ofReal (1 / 2) := by
    let d := c.val.val
    have he := d.recover_bilinear_of_ne_zero D j e l x c.val.property c.property
    change (d.1, d.2.val) = _ at he
    rw [hderiv c] at he
    have hout := congrArg (fun p : Item5RelativeSourceSlot 0 × Item5SourceTrimAddress =>
      p.1.weight κ b t t 0 * ‖(p.1.relativeTrimProbe D j p.2).weight‖ₑ) he
    change d.1.weight κ b t t 0 * ‖(d.1.relativeTrimProbe D j d.2.val).weight‖ₑ /
      (d.input D j).weight κ b t t 0 ≤ _
    rw [c.val.property, hout]
    exact (ENNReal.div_le_iff_le_mul (.inl (r.weight_ne_zero κ b t t hb ht 0))
      (.inl (r.weight_ne_top κ b t t 0))).mpr
      (Item5BilinearForwardIx.derivative_weight_le D j e l x (perm c) hκ hb ht le_rfl)
  change (∑' c : I, W c) ≤ 1
  rw [← tsum_subtype_eq_of_support_subset hU]
  calc
    _ ≤ ∑' _ : U, ENNReal.ofReal (1 / 2) := ENNReal.tsum_le_tsum hbound
    _ ≤ ∑' _ : Equiv.Perm (Fin 2), ENNReal.ofReal (1 / 2) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj (fun _ => ENNReal.ofReal (1 / 2))
    _ = 1 := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, Nat.factorial_two, two_nsmul]
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
      norm_num

/-- On the support of a positive remainder, the original trim has
absolute column mass at most one in common units. Outside the singleton
bilinear it is the identity. In the bilinear sector a derivative input
only reaches the original two permutation columns, each of weight at
most one half. -/
theorem tsum_weight_le_of_carrySupport {m : ℕ} {Z : Item5SamplingWindow}
    (D : KernelChart) (j : ℕ) (r : Item5RelativeSourceSlot m)
    (hjet : r.1 = 0 → m = 0 → 1 ≤ jetWordOrder r.2.2)
    {κ b t : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t) :
    (∑' c : {c : Item5PositiveTrimColumn m Z // c.input D j = r}, c.val.weight D j κ b t t) ≤ 1 := by
  by_cases h : m ≠ 0 ∨ r.1 ≠ 0
  · exact tsum_weight_le_of_identitySector D j r h hκ hb ht le_rfl
  · push Not at h
    obtain ⟨rfl, hn⟩ := h
    rcases r with ⟨n, ⟨x, e⟩, l⟩
    change n = 0 at hn
    subst n
    exact tsum_bilinear_weight_le_of_positiveJet D j e l x (hjet rfl rfl) hκ hb ht

end TiltedIsing.Impl.RG.Packet3.Item5PositiveTrimColumn
