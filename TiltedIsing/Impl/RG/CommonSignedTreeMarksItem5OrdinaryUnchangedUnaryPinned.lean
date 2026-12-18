-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryComponents

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedTagProduct
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryPinned
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeChild
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Pinned position estimates for the unchanged unary cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrimitivePrefix

/-- The positive ordinary child row before the incoming field divisor.
The current local endpoint remains separate from the original cutoff. -/
@[expose] noncomputable def ordinaryUnchangedUnaryInput {D : KernelChart} (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) : ENNReal :=
  let H : Hist j := fun i => X.history i.val
  (X.addressRemainder j ⟨[], n, l, x⟩).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) +
    if keep [some j] then ‖(D.item5OrdinaryUnaryOldLocal H).value n l x‖ₑ else 0

private theorem ordinaryUnchangedUnaryInput_translate {D : KernelChart} (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n : ℕ}
    (l : Fin n → JetLeg) (x : Fin n → Pt) (u : Pt) :
    X.ordinaryUnchangedUnaryInput j F τ keep n l (fun i => x i + u) =
      X.ordinaryUnchangedUnaryInput j F τ keep n l x := by
  unfold ordinaryUnchangedUnaryInput
  rw [X.addressRemainder_ordinary_recenter j F τ keep l x u]
  split_ifs <;> simp only [item5_ordinaryEnorm_translate]

/-- Summing the actual child at the retained Wick pin transports its
ordinary joined mass to the original complete label slices. This is
an equality on the absolute address masses of a prefix. The mask
continues to see the original ordered child labels. -/
private theorem ordinaryUnchangedUnary_positions
    {D : KernelChart} (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) (κ s τ : ℝ) (keep : List (Option ℕ) → Prop)
    {q n d : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (hd : (a.words 0).length = d + 1) (pin : Fin n)
    (mask : (Fin (d + 1) → JetLeg) → Prop) :
    let e := (Fin.castOrderIso hd.symm).toEquiv.trans (item5UnarySlots a)
    let A (r : Item5OrdinaryRow) := X.ordinaryUnchangedUnaryInput j F τ keep (r.1 + 1) r.2.1 r.2.2.val
    (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
      let l := fun i => (z.val (e i)).1
      let x := fun i => (z.val (e i)).2
      if mask l then
        ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
          X.ordinaryUnchangedUnaryInput j F τ keep (d + 1) l x
      else 0) =
      ∑' l : Fin (d + 1) → JetLeg, if mask l then Item5OrdinaryRow.slice A κ s l else 0 := by
  intro e A
  let v := Fin.natAdd (q + q) pin
  let pivot := e.symm v
  let T := Equiv.arrowCongr e.symm (Equiv.refl (JetLeg × Pt))
  let E := T.subtypeEquiv (p := fun z => (z v).2 = 0) (q := fun y => (y pivot).2 = 0)
    (fun z => by change (z v).2 = 0 ↔ (z (e pivot)).2 = 0; rw [e.apply_symm_apply v])
  let B (l : Fin (d + 1) → JetLeg) (x : Fin (d + 1) → Pt) :=
    X.ordinaryUnchangedUnaryInput j F τ keep (d + 1) l x
  let f (y : {y : Fin (d + 1) → JetLeg × Pt // (y pivot).2 = 0}) :=
    let l := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    if mask l then
      ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
        B l x
    else 0
  change (∑' z, f (E z)) = _
  rw [E.tsum_eq, ← (wickChildPinnedLabelsEquiv pivot).tsum_eq f, ENNReal.tsum_prod']
  apply tsum_congr
  intro l
  by_cases h : mask l
  · rw [ite_eq_left h, Item5OrdinaryRow.slice]
    apply tsum_congr
    intro z
    change (if mask l then
      ENNReal.ofReal (s ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun i => z.val i - z.val pivot)))) *
          B l (fun i => z.val i - z.val pivot) else 0) = _
    simp only [h, ite_true, sub_eq_add_neg, wickSpatialLength_sites_translate]
    exact congrArg (_ * ·) (X.ordinaryUnchangedUnaryInput_translate j F τ keep l z.val
      (-z.val pivot))
  · rw [ite_eq_right h]
    have hz (z : RGAnchoredPositionTuple d) : f (wickChildPinnedLabelsEquiv pivot (l, z)) = 0 := by
      change (if mask l then _ else 0) = 0
      rw [ite_eq_right h]
    simp only [hz, tsum_zero]

/-- The full pinned position and complete label sum of an unchanged unary row is controlled by its allocated predecessor
slices. This is before enumerating canonical colors and field
selections. The entire absolute mass is on the common cutoff. -/
theorem ordinaryUnchangedUnary_completePlacement_le
    {D : KernelChart} (X : Item5PrimitivePrefix D)
    (j : ℕ) (hj : j ≠ 0) (F : Item5Cutoff) {κ s c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    {q n d : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (hd : (a.words 0).length = d + 1) (hdeg : 2 < (a.words 0).length) (h : ChannelIx a) (pin : Fin n)
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (hzeta : 1 + (X.history j).2 ≠ 0)
    {g : JetKernelOneStepPairingData D.p} (S : JetKernelTreeShellControl g κ s c₁ cΓ) :
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let H : Hist j := fun i => X.history i.val
    let Γ := X.source j
    let A (r : Item5OrdinaryRow) :=
      X.ordinaryUnchangedUnaryInput j F τ keep (r.1 + 1) r.2.1 r.2.2.val
    let adj (z : Fin (q + q + n) → JetLeg × Pt) : Item5CenteredAddress a [] :=
      ⟨fun i => i.elim0, h, fun i => z (Fin.castAdd n i), fun _ _ => .regular, .inl 0⟩
    let C := Item5CenteredState.selection D j []
    let B := ‖jetKernelOneStepDatumNormalization a‖ *
      (cΓ * s) ^ q * ‖(1 + KernelChart.z H)⁻¹ ^ ((d + 1) / 2)‖
    (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
      let l := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).1
      let x := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).2
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
        ∑ c ∈ Finset.univ.pi (fun _ : Fin 1 => C),
          let addr : Item5CenteredUnmarkedAddress a [] :=
            ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, c⟩
          (addr.addressChildren (D := D) H Γ mask g.value l x
            (X.addressRemainder j)).cutoffMass F w) ≤
      ENNReal.ofReal B * ∑' l : Fin (d + 1) → JetLeg,
        if mask 0 (l ∘ Fin.cast hd) then Item5OrdinaryRow.slice A κ s l else 0 := by
  classical
  intro w H Γ A adj C B
  let e := (Fin.castOrderIso hd.symm).toEquiv.trans (item5UnarySlots a)
  rw [← X.ordinaryUnchangedUnary_positions j F κ s τ keep a hd pin
    (fun l => mask 0 (l ∘ Fin.cast hd)), ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro z
  let l := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).1
  let x := fun i : Fin n => (z.val (Fin.natAdd (q + q) i)).2
  let L := fun i => (z.val (e i)).1
  let P := fun i => (z.val (e i)).2
  let addr := adj z.val
  let u := Item5RemainderSlot.mk [] (a.words 0).length
    (fun i => (z.val ((a.words 0).get i)).1) (fun i => (z.val ((a.words 0).get i)).2)
  have hz : jetKernelOneStepOccurrences addr.2.2.1 l x = z.val := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [jetKernelOneStepOccurrences, Fin.append_left]
    · rw [jetKernelOneStepOccurrences, Fin.append_right]
  have he (i : Fin (a.words 0).length) : e (Fin.cast hd i) = (a.words 0).get i := by
    change (item5UnarySlots a) (Fin.cast hd.symm (Fin.cast hd i)) = _
    rw [Fin.cast_cast, Fin.cast_eq_self]
    rfl
  have hslot : addr.childSlot l x 0 = u := by
    unfold Item5CenteredAddress.childSlot
    rw [hz]
    rfl
  have hleg : u.legs = L ∘ Fin.cast hd := by
    change (fun i : Fin (a.words 0).length => (z.val ((a.words 0).get i)).1) = _
    funext i
    exact congrArg (fun t => (z.val t).1) (he i).symm
  have hu : u = ⟨[], d + 1, L, P⟩ := by
    exact unarySlot_cast hd _ _
  have hm : addr.2.2.2.2 = .inl 0 := rfl
  have hc : addr.2.2.2.1 0 (Finset.mem_univ 0) = .regular := rfl
  change ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
    Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) * _ ≤ _
  have hMask :
      mask 0 (addr.childSlot l x 0).legs ↔ mask 0 (L ∘ Fin.cast hd) := by
    change mask 0 (fun i => (jetKernelOneStepOccurrences addr.2.2.1 l x ((a.words 0).get i)).1) ↔ _
    rw [hz]
    exact iff_of_eq (congrArg (mask 0) hleg)
  have hsum := item5_unmarkedUnary_sum_components_eq (D := D) a h hdeg H hj hzeta Γ mask g.value l x
    (z.val ∘ Fin.castAdd n) (X.addressRemainder j) F τ keep
  dsimp only at hsum
  rw [hsum]
  let regularAddr : Item5CenteredUnmarkedAddress a [] :=
    ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular⟩
  have hWick := Item5CenteredUnmarkedAddress.wickFactor_eq_ordinaryInherited
    (D := D) regularAddr H Γ mask g.value l x 0
  rw [hWick]
  change _ * (‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖ₑ *
    (if mask 0 (addr.childSlot l x 0).legs then
      ‖(1 + KernelChart.z H)⁻¹ ^ ((addr.childSlot l x 0).degree / 2)‖ₑ *
        X.ordinaryUnchangedUnaryInput j F τ keep (addr.childSlot l x 0).degree
          (addr.childSlot l x 0).legs (addr.childSlot l x 0).positions
      else 0)) ≤ _
  rw [hMask]
  change _ ≤ ENNReal.ofReal B * (if mask 0 (L ∘ Fin.cast hd) then _ else 0)
  by_cases hm₀ : mask 0 (L ∘ Fin.cast hd)
  · simp only [hm₀, ite_true]
    rw [hslot, hu]
    have hspace : Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) ≤
        Real.exp (κ * wickSpatialLength (wickSpatialSites s P)) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hκ
      apply wickSpatialLength_mono
      intro y hy
      obtain ⟨i, _, he⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨e.symm (Fin.natAdd (q + q) i), Finset.mem_univ _, by
        simpa only [P, x, e.apply_symm_apply] using he⟩
    let b (i : Fin q) := z.val (Fin.castAdd n (Fin.castAdd q i))
    let c (i : Fin q) := z.val (Fin.castAdd n (Fin.natAdd q i))
    let Js := (∏ i, s ^ (b (contractionResidualBlack h.2.val i)).1.2.order) *
      ∏ i, s ^ (c (contractionResidualWhite h.2.val i)).1.2.order
    have hJ : s ^ jetWordOrder l * Js = s ^ jetWordOrder L := by
      have hsum := unaryResidual_jetOrder a h z.val
      dsimp only at hsum
      simp only [Js, Finset.prod_pow_eq_pow_sum, ← pow_add, jetWordOrder]
      congr 1
      rw [add_comm, hsum]
      exact (e.sum_comp (fun i => (z.val i).1.2.order)).symm
    have hW := addr.norm_wickFactor_inheritedUnary_le H Γ mask S l x hm hc
    dsimp only at hW
    rw [hz] at hW
    have hJ₁ : (s / 2) ^ jetWordOrder l * Js ≤ s ^ jetWordOrder L := by
      rw [← hJ]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity [S.scale_pos]) (by linarith [S.scale_pos]) _)
        (by dsimp only [Js]; positivity [S.scale_pos])
    let O := (s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))
    let I := s ^ jetWordOrder L * Real.exp (κ * wickSpatialLength (wickSpatialSites s P))
    let W := ‖addr.wickFactor (D := D) H H Γ Γ mask g.value g.value l x‖
    let V := ‖(1 + KernelChart.z H)⁻¹ ^ ((d + 1) / 2)‖
    let R := X.ordinaryUnchangedUnaryInput j F τ keep (d + 1) L P
    have hO : 0 ≤ O := mul_nonneg (pow_nonneg (by positivity [S.scale_pos]) _) (Real.exp_nonneg _)
    have hB : 0 ≤ B := by dsimp only [B]; positivity [S.scale_pos, S.gram_pos]
    have hr : O * (W * V) ≤ B * I := by
      calc
        _ ≤ O * (‖jetKernelOneStepDatumNormalization a‖ * ((cΓ * s) ^ q * Js) * V) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hW (norm_nonneg _)) hO
        _ = B * (((s / 2) ^ jetWordOrder l * Js) *
            Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) := by
          dsimp only [O, B, V]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hJ₁ hspace
          (Real.exp_nonneg _) (by positivity [S.scale_pos])) hB
    simp only [← ofReal_norm]
    change ENNReal.ofReal O * (ENNReal.ofReal W * (ENNReal.ofReal V * R)) ≤
      ENNReal.ofReal B * (ENNReal.ofReal I * R)
    calc
      _ = ENNReal.ofReal (O * (W * V)) * R := by
        rw [ENNReal.ofReal_mul hO, ENNReal.ofReal_mul (norm_nonneg _)]
        dsimp only [W]
        ac_rfl
      _ ≤ ENNReal.ofReal (B * I) * R := mul_le_mul_left (ENNReal.ofReal_le_ofReal hr) _
      _ = _ := by rw [ENNReal.ofReal_mul hB, mul_assoc]
  · simp only [hm₀, ite_false, mul_zero, le_refl]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
