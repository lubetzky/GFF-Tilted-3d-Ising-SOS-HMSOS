-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointWickLabel

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickLabelMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChildSlices
import Mathlib.Tactic

/-! # The complete color sum of a shell-zero ordinary endpoint switch -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (initialEndpointEmptySlice)

/-- At any Wick pin, the original child's cutoff gives its usual
weighted endpoint slice. -/
private theorem ordinaryEndpointPinnedInput_sum {D : KernelChart} {r n : ℕ}
    (X Y : Item5PrimitivePrefix D) (k i : Fin r) (F : Item5Cutoff) (κ τ : ℝ)
    (keep : List (Option ℕ) → Prop) (mask : (Fin (n + 1) → JetLeg) → Prop)
    (l : Fin (n + 1) → JetLeg) (pivot : Fin (n + 1)) :
    (∑' x : {x : Fin (n + 1) → Pt // x pivot = 0},
      ordinaryEndpointPinnedInput X Y k i F κ τ keep mask l x.val) =
      if mask l then Item5OrdinaryRow.slice
        (fun u => ordinaryEndpointChildMass X Y k i F τ keep u.2.1 u.2.2.val)
        κ (infraredScale D.shell 0) l else 0 := by
  let e : RGAnchoredPositionTuple n ≃ {x : Fin (n + 1) → Pt // x pivot = 0} :=
    { toFun := fun x => ⟨fun j => x.val j - x.val pivot, sub_self _⟩
      invFun := fun x => ⟨fun j => x.val j - x.val 0, sub_self _⟩
      left_inv := fun x => Subtype.ext (funext fun j => by
        change x.val j - x.val pivot - (x.val 0 - x.val pivot) = x.val j
        rw [x.property]
        abel)
      right_inv := fun x => Subtype.ext (funext fun j => by
        change x.val j - x.val 0 - (x.val pivot - x.val 0) = x.val j
        rw [x.property]
        abel) }
  rw [← e.tsum_eq]
  by_cases hm : mask l
  · simp only [ordinaryEndpointPinnedInput, hm, ite_true, Item5OrdinaryRow.slice]
    apply tsum_congr
    intro x
    change ENNReal.ofReal (_ * Real.exp (κ * wickSpatialLength
      (wickSpatialSites _ (fun j => x.val j - x.val pivot)))) *
        ordinaryEndpointChildMass X Y k i F τ keep l (fun j => x.val j - x.val pivot) = _
    simp only [sub_eq_add_neg, wickSpatialLength_sites_translate, ordinaryEndpointChildMass_translate]
  · simp [ordinaryEndpointPinnedInput, hm]

private theorem ordinaryEndpointPinnedInput_color_sum {D : KernelChart} {r : ℕ}
    (X Y : Item5PrimitivePrefix D) (k i : Fin r) (F : Item5Cutoff) (κ τ b : ℝ)
    (keep : List (Option ℕ) → Prop) (d : JetKernelOneStepColorDatum r)
    (pivot : Fin (d.family.words i).length) (l : Fin (d.family.words i).length → JetLeg) :
    let E := Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)
    ENNReal.ofReal (sineBranchDegreeWeight b (infraredScale D.shell 0) (d.family.words i).length) *
      (∑' x : {x : Fin (d.family.words i).length → Pt // x pivot = 0},
        ordinaryEndpointPinnedInput X Y k i F κ τ keep (d.mask i) l x.val) =
      if jetKernelOneStepWordColorMask (d.color i) (E l) then
        initialEndpointEmptySlice X Y k i F κ τ b keep (d.degree i) (E l) else 0 := by
  intro E
  let s := infraredScale D.shell 0
  have hl : E l = l ∘ Fin.cast (d.length i).symm := rfl
  have hm : d.mask i l ↔ jetKernelOneStepWordColorMask (d.color i) (E l) := by
    rw [hl]
    constructor
    · intro h j
      exact h (Fin.cast (d.length i).symm j)
    · intro h j
      simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using h (Fin.cast (d.length i) j)
  have hc {u v : ℕ} (h : u = v)
      (p : Fin u) (l : Fin u → JetLeg) (mask : (Fin u → JetLeg) → Prop) :
      (∑' x : {x : Fin u → Pt // x p = 0}, ordinaryEndpointPinnedInput X Y k i F κ τ keep mask l x.val) =
        ∑' x : {x : Fin v → Pt // x (Fin.cast h p) = 0},
          ordinaryEndpointPinnedInput X Y k i F κ τ keep (fun g => mask (g ∘ Fin.cast h))
            (l ∘ Fin.cast h.symm) x.val := by
    subst v
    simp
  rw [hc (d.length i) pivot l (d.mask i),
    ordinaryEndpointPinnedInput_sum]
  have hm' : d.mask i ((l ∘ Fin.cast (d.length i).symm) ∘ Fin.cast (d.length i)) ↔
      jetKernelOneStepWordColorMask (d.color i) (E l) := by
    rwa [show (l ∘ Fin.cast (d.length i).symm) ∘ Fin.cast (d.length i) = l from
      funext (fun j => by simp)]
  have hd := congrArg (sineBranchDegreeWeight b (infraredScale D.shell 0)) (d.length i)
  by_cases hc : jetKernelOneStepWordColorMask (d.color i) (E l)
  · rw [ite_eq_left (hm'.mpr hc), ite_eq_left hc, hd]
    rfl
  · rw [ite_eq_right (fun h => hc (hm'.mp h)), ite_eq_right hc, mul_zero]

/-- The complete marked shell-zero row before the outgoing degree weight. -/
@[expose] noncomputable def ordinaryEndpointPlacedRow
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r : ℕ}
    (κ τ : ℝ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    (d : JetKernelOneStepColorDatum (r + 2)) (k : Fin (r + 2)) (h : ChannelIx d.family)
    (z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt) : ENNReal :=
  let s := infraredScale D.shell 0
  let t := infraredScale D.shell 1
  let H : Hist 0 := fun i => X.history i.val
  let K : Hist 0 := fun i => Y.history i.val
  let l := Prod.fst ∘ z ∘ Fin.natAdd (d.pairs + d.pairs)
  let x := Prod.snd ∘ z ∘ Fin.natAdd (d.pairs + d.pairs)
  let addr := Item5CenteredAddress.ordinaryInheritedAt h (fun _ => .regular) k z
  ENNReal.ofReal (t ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
    (addr.addressChildren (D := D) H K (X.source 0) (Y.source 0) d.mask
      (X.paired 0).value (X.paired 0).value l x
      (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- The complete pinned endpoint comparison at each ordinary color and
channel. Its only remaining sums range over the original child labels. -/
theorem ordinaryEndpointPlacedRow_labels_le_of_shell
    {D : KernelChart} (X Y : Item5PrimitivePrefix D) {r : ℕ}
    (hh : X.history 0 = Y.history 0) (hz : (X.history 0).2 = 0)
    (hpair : X.paired 0 = Y.paired 0)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl 0 (X.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (d : JetKernelOneStepColorDatum (r + 2)) (k : Fin (r + 2))
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (h : ChannelIx d.family) :
    let s := infraredScale D.shell 0
    let select (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    let keep (p i : Fin (r + 2)) (ts : List (Option ℕ)) := i = p → select ts
    let a := d.family
    let n := d.external
    let q := d.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
    let C := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ *
      ((cΓ * s) ^ (q - (r + 1)) * (c₁ / s) ^ (r + 1)) *
      ∏ i, (sineBranchDegreeWeight b s (a.words i).length)⁻¹
    (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
      ordinaryEndpointPlacedRow X Y κ τ F select d k h z.val) ≤
      ENNReal.ofReal C * ∑ p ∈ ordinaryEndpointTagChoices k tag, ∏ i,
        ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then
          initialEndpointEmptySlice X Y k i F κ τ b (keep p i) (d.degree i) l else 0 := by
  intro s select keep a n q pin C
  obtain ⟨root, pivot, hp⟩ := d.retained_pivot_exists pin
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let Labels := Fin (q + q + n) → JetLeg
  let pos (α : Labels) := {z : Z // Prod.fst ∘ z.val = α}
  let row (z : Z) := ordinaryEndpointPlacedRow X Y κ τ F select d k h z.val
  let E i := Equiv.arrowCongr (finCongr (d.length i)) (Equiv.refl JetLeg)
  let B p i (l : Fin (a.words i).length → JetLeg) :=
    if jetKernelOneStepWordColorMask (d.color i) (E i l) then
      initialEndpointEmptySlice X Y k i F κ τ b (keep p i) (d.degree i) (E i l) else 0
  let g i := sineBranchDegreeWeight b s (a.words i).length
  let G := (cΓ * s) ^ (q - (r + 1)) * (c₁ / s) ^ (r + 1)
  let N := ‖((r + 2).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖
  let choices := ordinaryEndpointTagChoices k tag
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hg₀ i : 0 < g i := by unfold g sineBranchDegreeWeight; positivity
  have hG : 0 ≤ G := by unfold G; positivity
  have hα (α : Labels) : (∑' z : pos α, row z.val) ≤
      ENNReal.ofReal C * ∑ p ∈ choices, ∏ i, B p i (α ∘ (a.words i).get) := by
    let input p i := ∑' x : {x : Fin (a.words i).length → Pt // x (pivot i) = 0},
      ordinaryEndpointPinnedInput X Y k i F κ τ (keep p i) (d.mask i)
        (α ∘ (a.words i).get) x.val
    let Zα := {z : Fin (q + q + n) → JetLeg × Pt //
      (z (Fin.natAdd (q + q) pin)).2 = 0 ∧ Prod.fst ∘ z = α}
    let e : pos α ≃ Zα :=
      { toFun := fun z => ⟨z.val.val, z.val.property, z.property⟩
        invFun := fun z => ⟨⟨z.val, z.property.1⟩, z.property.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hw := ordinaryEndpoint_label_tsum_le_of_shell X Y hh hz hpair hκ hτ h₁ hΓ hM hg
      a h d.mask k root pivot pin hp α F tags tag
    have hrow : (∑' z : pos α, row z.val) ≤
        ENNReal.ofReal (N * G) * ∑ p ∈ choices, ∏ i, input p i := by
      rw [← e.symm.tsum_eq (fun z => row z.val), ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
      exact hw
    have hchild p i : ENNReal.ofReal (g i) * input p i = B p i (α ∘ (a.words i).get) :=
      ordinaryEndpointPinnedInput_color_sum X Y k i F κ τ b (keep p i) d (pivot i) _
    refine hrow.trans_eq ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    simp_rw [← hchild, Finset.prod_mul_distrib]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (hg₀ i).le)]
    let v := ∏ i, g i
    have hv : 0 < v := Finset.prod_pos (fun i _ => hg₀ i)
    have he : C = (N * G) * v⁻¹ := by simp only [C, v, Finset.prod_inv_distrib, N, G, a, q, g]
    rw [he, ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) hG), ENNReal.ofReal_inv_of_pos hv]
    change _ = (ENNReal.ofReal (N * G) * (ENNReal.ofReal v)⁻¹) *
      (ENNReal.ofReal v * ∏ i, input p i)
    rw [mul_assoc, ← mul_assoc ((ENNReal.ofReal v)⁻¹),
      mul_comm ((ENNReal.ofReal v)⁻¹),
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hv).ne' ENNReal.ofReal_ne_top, one_mul]
  change (∑' z : Z, row z) ≤ _
  rw [← ENNReal.tsum_fiberwise row (fun z => Prod.fst ∘ z.val), tsum_fintype]
  refine (Finset.sum_le_sum fun α _ => hα α).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  refine (wickCompleteLabels_sum_product a (B p)).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  exact (E i).sum_comp (fun l : Fin (d.degree i + 2) → JetLeg =>
    if jetKernelOneStepWordColorMask (d.color i) l then
      initialEndpointEmptySlice X Y k i F κ τ b (keep p i) (d.degree i) l else 0)

end TiltedIsing.Impl.RG.Packet3
