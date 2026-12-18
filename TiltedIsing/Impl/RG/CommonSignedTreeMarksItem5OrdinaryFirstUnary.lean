-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstWickChild

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedPlacement
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryPinned
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryRelativeChild
import Mathlib.Tactic

/-! # All initial ordinary self-contractions on the original cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

private theorem initialUnary_positions
    {D : KernelChart} (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (κ s τ : ℝ) (keep : List (Option ℕ) → Prop)
    {q n d : ℕ} (a : GaussianOccurrenceFamily (Fin 1) (q + q + n))
    (hd : (a.words 0).length = d + 1) (pin : Fin n)
    (mask : (Fin (d + 1) → JetLeg) → Prop) :
    let e := (Fin.castOrderIso hd.symm).toEquiv.trans (item5UnarySlots a)
    let A (r : Item5OrdinaryRow) := (X.addressRemainder 0 r.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)
    (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
      let l := fun i => (z.val (e i)).1
      let x := fun i => (z.val (e i)).2
      if mask l then
        ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
          (X.addressRemainder 0 ⟨[], d + 1, l, x⟩).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ keep)
      else 0) =
      ∑' l : Fin (d + 1) → JetLeg, if mask l then Item5OrdinaryRow.slice A κ s l else 0 := by
  intro e A
  let v := Fin.natAdd (q + q) pin
  let pivot := e.symm v
  let T := Equiv.arrowCongr e.symm (Equiv.refl (JetLeg × Pt))
  let E := T.subtypeEquiv (p := fun z => (z v).2 = 0) (q := fun y => (y pivot).2 = 0)
    (fun z => by change (z v).2 = 0 ↔ (z (e pivot)).2 = 0; rw [e.apply_symm_apply v])
  let f (y : {y : Fin (d + 1) → JetLeg × Pt // (y pivot).2 = 0}) :=
    let l := Prod.fst ∘ y.val
    let x := Prod.snd ∘ y.val
    if mask l then
      ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
        (X.addressRemainder 0 ⟨[], d + 1, l, x⟩).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)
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
        (X.addressRemainder 0 ⟨[], d + 1, l, fun i => z.val i - z.val pivot⟩).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep) else 0) = _
    simp only [h, ite_true, sub_eq_add_neg, wickSpatialLength_sites_translate]
    exact congrArg (_ * ·) (X.addressRemainder_ordinary_recenter 0 F τ keep l z.val (-z.val pivot))
  · rw [ite_eq_right h]
    have hz (z : RGAnchoredPositionTuple d) : f (wickChildPinnedLabelsEquiv pivot (l, z)) = 0 :=
      ite_eq_right h
    simp only [hz, tsum_zero]

private theorem initialUnary_sites {n : ℕ} (s : ℝ) (x : Fin n → Pt) (f : Fin 0 → Pt) :
    wickSpatialSites s (Fin.append x f) = wickSpatialSites s x := by
  unfold wickSpatialSites
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    cases i using Fin.addCases with
    | left i => exact ⟨i, by simpa only [Fin.append_left] using hi⟩
    | right i => exact i.elim0
  · rintro ⟨i, hi⟩
    exact ⟨Fin.castAdd 0 i, by simpa only [Fin.append_left] using hi⟩

private theorem initialUnaryColor_pretrim_le
    {D : KernelChart} (X : Item5PrimitivePrefix D) (hz₀ : (X.history 0).2 = 0)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ)
    (S : JetKernelTreeShellControl (X.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    (d : JetKernelOneStepCanonicalSelfIndex) (pin : Fin d.datum.external) :
    let s := infraredScale D.shell 0
    let A (r : Item5OrdinaryRow) := (X.addressRemainder 0 r.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)
    (∑' l : Fin d.datum.external → JetLeg,
      ∑' x : {x : Fin d.datum.external → Pt // x pin = 0},
        ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          X.ordinaryUnchangedUnaryColorRow F 0 τ keep d l x.val) ≤
      ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
        (cΓ * s) ^ d.datum.pairs) * ∑' l : Fin (d.1 + 2) → JetLeg,
          if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
            Item5OrdinaryRow.slice A κ s (n := d.1 + 1) l else 0 := by
  intro s A
  let a := d.datum
  let H : Hist 0 := fun i => X.history i.val
  let g := X.paired 0
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let W (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) :=
    ENNReal.ofReal ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  have hplace := sum_ordinaryUnchanged_le_placement (D := D) H (X.source 0) a.mask g.value pin
    (X.addressRemainder 0) (fun x => (F.1.lattice 0).internalAt x a.pairs)
    (Item5CenteredState.selection D 0) F w W
  refine hplace.trans ?_
  let I := ChannelIx a.family
  by_cases hExists : Nonempty I
  · obtain ⟨h⟩ := hExists
    have hI := unaryChannel_subsingleton a.family
    rw [Finset.sum_eq_single h]
    · have hsel : Item5CenteredState.selection D 0 ([] : SourceWord) = {.regular} := by
        simp [Item5CenteredState.selection]
      rw [hsel]
      have hpi : Finset.univ.pi (fun _ : Fin 1 => ({.regular} : Finset Item5InputComponent)) =
          {fun _ _ => Item5InputComponent.regular} := by
        ext c
        simp only [Finset.mem_pi, Finset.mem_singleton]
        exact ⟨fun hc => funext fun i => funext fun hi => hc i hi,
          fun he i hi => congrFun (congrFun he i) hi⟩
      rw [hpi, Finset.sum_singleton]
      have hd : (a.family.words 0).length = (d.1 + 1) + 1 := a.length 0
      let E := (Fin.castOrderIso hd.symm).toEquiv.trans (item5UnarySlots a.family)
      let B := ENNReal.ofReal (‖jetKernelOneStepDatumNormalization a.family‖ * (cΓ * s) ^ a.pairs)
      have hpositions := X.initialUnary_positions F κ s τ keep a.family hd pin
        (fun l => d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)))
      change _ = (∑' l : Fin (d.1 + 2) → JetLeg,
        if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
          Item5OrdinaryRow.slice A κ s (n := d.1 + 1) l else 0) at hpositions
      rw [← hpositions, ← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro z
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (a.pairs + a.pairs)
      let x := Prod.snd ∘ z.val ∘ Fin.natAdd (a.pairs + a.pairs)
      let L (i : Fin (d.1 + 2)) := (z.val (E i)).1
      let P (i : Fin (d.1 + 2)) := (z.val (E i)).2
      let addr : Item5CenteredUnmarkedAddress a.family [] :=
        ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd a.external, fun _ _ => .regular⟩
      let marked := addr.withChildLabel 0
      have hc : addr.2.2.2 0 (Finset.mem_univ 0) = .regular := rfl
      have hzero : KernelChart.z H = 0 := hz₀
      change W l x * (addr.addressChildren (D := D) H (X.source 0) a.mask
        g.value l x (X.addressRemainder 0)).cutoffMass F w ≤ _
      rw [addr.cutoffMass_initialUnary_eq_inherited (D := D) H hzero (X.source 0)
        a.mask g.value l x hc (X.addressRemainder 0) F w]
      have hbound := marked.cutoffMass_positiveUnary_le (D := D) H (X.source 0) a.mask S hκ l x
        (X.addressRemainder 0) (X.addressRemainder 0) (X.addressRemainder 0) F w rfl hc
      have hz : jetKernelOneStepOccurrences addr.2.2.1 l x = z.val := by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · rw [jetKernelOneStepOccurrences, Fin.append_left]
          rfl
        · rw [jetKernelOneStepOccurrences, Fin.append_right]
          rfl
      let slot := marked.childSlot l x 0
      have he (k : Fin (a.family.words 0).length) :
          E (Fin.cast hd k) = (a.family.words 0).get k := by
        change (item5UnarySlots a.family)
          (Fin.cast hd.symm (Fin.cast hd k)) = _
        rw [Fin.cast_cast, Fin.cast_eq_self]
        rfl
      have hlegs : slot.legs = L ∘ Fin.cast hd := by
        change (fun k => (jetKernelOneStepOccurrences addr.2.2.1 l x
          ((a.family.words 0).get k)).1) = _
        rw [hz]
        funext k
        exact (congrArg (fun i => (z.val i).1) (he k)).symm
      have hpos : slot.positions = P ∘ Fin.cast hd := by
        change (fun k => (jetKernelOneStepOccurrences addr.2.2.1 l x
          ((a.family.words 0).get k)).2) = _
        rw [hz]
        funext k
        exact (congrArg (fun i => (z.val i).2) (he k)).symm
      have hslot : slot = ⟨[], (a.family.words 0).length, L ∘ Fin.cast hd, P ∘ Fin.cast hd⟩ := by
        change Item5RemainderSlot.mk [] (a.family.words 0).length slot.legs slot.positions = _
        exact congrArg₂ (Item5RemainderSlot.mk [] (a.family.words 0).length) hlegs hpos
      have hslot' : slot = ⟨[], d.1 + 2, L, P⟩ := hslot.trans (by
        rw [unarySlot_cast hd]
        have hL : (L ∘ Fin.cast hd) ∘ Fin.cast hd.symm = L := by
          funext k
          simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
        have hP : (P ∘ Fin.cast hd) ∘ Fin.cast hd.symm = P := by
          funext k
          simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self]
        rw [hL, hP])
      have hplaces := congrArg (fun u : Item5RemainderSlot =>
        wickSpatialSites s (Fin.append u.positions (anchor ∘ u.word.get))) hslot'
      have hord := congrArg (fun u : Item5RemainderSlot => jetWordOrder u.legs) hslot'
      have hmass := congrArg (fun u => (X.addressRemainder 0 u).cutoffMass F w) hslot'
      have hst : wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get)) =
          wickSpatialSites s P := hplaces.trans (initialUnary_sites s P _)
      change ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s (Fin.append x (anchor ∘ ([] : SourceWord).get))))) *
          (marked.addressChildren (D := D) H H (X.source 0) (X.source 0) a.mask g.value g.value l x
            (X.addressRemainder 0) (X.addressRemainder 0) (X.addressRemainder 0)).cutoffMass F w ≤
        ENNReal.ofReal (‖jetKernelOneStepDatumNormalization a.family‖ * (cΓ * s) ^ a.pairs *
          ‖(1 + KernelChart.z H)⁻¹ ^ (slot.degree / 2)‖) *
          (if a.mask 0 slot.legs then ENNReal.ofReal (s ^ jetWordOrder slot.legs *
            Real.exp (κ * wickSpatialLength
              (wickSpatialSites s (Fin.append slot.positions (anchor ∘ slot.word.get))))) *
                (X.addressRemainder 0 slot).cutoffMass F w else 0) at hbound
      rw [initialUnary_sites, hst, hord, hmass, hlegs] at hbound
      change W l x * (marked.addressChildren (D := D) H H (X.source 0) (X.source 0) a.mask
          g.value g.value l x (X.addressRemainder 0) (X.addressRemainder 0)
          (X.addressRemainder 0)).cutoffMass F w ≤
        B * (if a.mask 0 (L ∘ Fin.cast hd) then ENNReal.ofReal (s ^ jetWordOrder L *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s P))) *
            (X.addressRemainder 0 ⟨[], d.1 + 2, L, P⟩).cutoffMass F w else 0)
      simp only [hzero, add_zero, inv_one, one_pow, norm_one, mul_one] at hbound
      exact hbound
    · intro h' _ hn
      exact (hn (hI.allEq _ _)).elim
    · simp
  · let empty : IsEmpty I := not_nonempty_iff.mp hExists
    rw [Finset.sum_of_isEmpty]
    exact bot_le

/-- The unchanged ordinary unary mass at shell zero is paid by the
actual initial address mass. The selected tag stays on that endpoint. -/
theorem ordinaryInitialUnaryMass_le_of_shellControl
    {D : KernelChart} (X : Item5PrimitivePrefix D) (hz₀ : (X.history 0).2 = 0)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl (X.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    (hreserve : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5) :
    let s := infraredScale D.shell 0
    X.ordinaryUnchangedWickMassAtArity F 0 0 κ b τ keep ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        Item5OrdinaryRow.mass (fun r => (X.addressRemainder 0 r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s := by
  intro s
  refine X.ordinaryUnchangedWickMassAtArity_zero_le_of_pinnedMass F 0 hb S.gram_pos τ keep 1
    one_ne_zero (by simpa only [norm_one, mul_one] using hreserve) _ (fun d pin => ?_)
  simpa only [norm_one, one_mul, inv_one, one_pow, mul_one]
    using X.initialUnaryColor_pretrim_le hz₀ F τ keep hκ S d pin

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
