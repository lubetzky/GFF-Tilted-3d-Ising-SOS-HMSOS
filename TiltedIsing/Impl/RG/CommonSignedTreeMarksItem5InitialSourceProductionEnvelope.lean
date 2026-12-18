-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointCoefficient
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5EndpointPathBudget
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimGeometry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnWeight
import Mathlib.Tactic

/-! # Production envelope of the initial positive source kernel -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem item5_sourceEndpoint_addressMass_le_joint
    (U : PosWord → Raw) {κ b s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hs : 0 < s)
    (m : ℕ) (u : Pt) :
    item5SourceAddressMassAtPin
      (fun slot => ‖Item5Expansion.positiveWords U slot.word slot.degree slot.legs slot.positions‖ₑ)
      κ b s s m u ≤ ∑' n, jointSectorMass (Item5Expansion.positiveWords U) κ b s n m := by
  let V := Item5Expansion.positiveWords U
  let J (n : ℕ) := jointSectorMass V κ b s n m
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun n : ℕ => n + 2) (fun _ _ h => Nat.add_right_cancel h) J)
  unfold item5SourceAddressMassAtPin
  apply ENNReal.tsum_le_tsum
  intro n
  unfold J jointSectorMass
  refine le_iSup_of_le u ?_
  apply ENNReal.tsum_le_tsum
  intro e
  apply ENNReal.tsum_le_tsum
  intro l
  apply ENNReal.tsum_le_tsum
  intro x
  let z := Fin.append x (anchor ∘ e.val)
  let d := b ^ (n + 2) / (n + 2).factorial * s ^ (-engineeringDimension (n + 2) (m + 1)) *
    s ^ jetWordOrder l
  let f := ‖V (List.ofFn e.val) (n + 2) l x‖
  have hd : 0 ≤ d := by unfold d; positivity
  have hf : 0 ≤ f := norm_nonneg _
  let L := wickSpatialLength (wickSpatialSites s z)
  let T := conditionalRGPositionTreeLength s z
  change ENNReal.ofReal (d * Real.exp (κ * L)) * ‖V (List.ofFn e.val) (n + 2) l x‖ₑ ≤
    ENNReal.ofReal (f * (b ^ (n + 2) / (n + 2).factorial) *
      s ^ (-engineeringDimension (n + 2) (m + 1)) * s ^ jetWordOrder l * Real.exp (κ * T))
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (mul_nonneg hd (Real.exp_nonneg _))]
  apply ENNReal.ofReal_le_ofReal
  have hLT : L ≤ T := wickSpatialLength_sites_le_endpointLength (by omega) s hs.le z
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hLT hκ)
  calc
    _ = (f * d) * Real.exp (κ * L) := by ring
    _ ≤ (f * d) * Real.exp (κ * T) := mul_le_mul_of_nonneg_left he (mul_nonneg hf hd)
    _ = _ := by unfold d; ring

/-- A positive initial coefficient has one envelope across all physical
anchors and all common cutoffs. The witness reads its modulus at anchor
zero, and extracting order `m + 1` costs its original source radius power. -/
theorem Item5PrimitivePrefix.sourcePrefix_zero_env_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hB : SourceTranslation D.p B.initial)
    {κ b ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (m : ℕ)
    {C : ENNReal}
    (hC : item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b
      (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      let slot := r.atAnchor u
      r.weight κ b s s u * ‖Item5Expansion.positiveWords (B.sourcePrefix 0)
        slot.word slot.degree slot.legs slot.positions‖ₑ)
      (C / ENNReal.ofReal (ρ ^ (m + 1))) := by
  intro s
  let V := Item5Expansion.positiveWords B.initial
  let A (slot : Item5RemainderSlot) := ‖V slot.word slot.degree slot.legs slot.positions‖ₑ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  refine ⟨fun r => r.weight κ b s s 0 * A (r.atAnchor 0), ?_, ?_⟩
  · intro u r
    change r.weight κ b s s u * A (r.atAnchor u) ≤ _
    rw [r.weight_eq_zeroAnchor κ b s s u]
    apply mul_le_mul_right
    let e := r.2.1.2.val
    let f (i : Fin (m + 1)) := item5SourceAt (anchor (e i) + u) (e i).2
    have hf (i) : (f i).2 = (e i).2 ∧ anchor (f i) = anchor (e i) + u :=
      ⟨rfl, item5SourceAt_anchor _ _⟩
    have h := hB m e f u hf (r.1 + 2) r.2.2 r.2.1.1
    let slot : Item5RemainderSlot := ⟨List.ofFn e, r.1 + 2, r.2.2, r.2.1.1⟩
    have hslot : r.atAnchor 0 = slot := by
      rw [r.atAnchor_zero]
      simp only [slot, Item5RelativeSourceSlot.posWord, e, List.ofFn_succ]
    rw [r.atAnchor_eq_translate_zero u, hslot]
    have he : (slot.translateSources u).word = List.ofFn f := by
      rw [Item5RemainderSlot.translateSources, List.map_ofFn]
      rfl
    unfold A
    rw [he]
    simp only [Function.comp_def] at h
    simp only [slot, Item5RemainderSlot.translateSources, List.ofFn_succ, V,
      Item5Expansion.positiveWords, h, ← ofReal_norm, norm_mul, renormalizedLatticeCharacter_norm,
      mul_one, le_refl]
  · rw [← item5SourceAddressMassAtPin_eq_tsum_relative]
    refine (item5_sourceEndpoint_addressMass_le_joint B.initial hκ hb hs m 0).trans ?_
    let w := ENNReal.ofReal (ρ ^ (m + 1))
    have hw : w ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ _)).ne'
    apply (ENNReal.le_div_iff_mul_le (Or.inl hw) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    exact (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (ρ ^ (k + 1)) *
      ∑' n, jointSectorMass V κ b s n k) m).trans hC

private theorem Item5RelativeSourceSlot.weight_mul_endpointLinks_le_of_reserve {m : ℕ}
    (r : Item5RelativeSourceSlot m) (D : KernelChart) (u : Pt)
    {κ κWide b τ : ℝ} (hb : 0 ≤ b) (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide) :
    let s := infraredScale D.shell 0
    r.weight κ b s s u * Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
      [] [] ((r.atAnchor u).endpointLinks s) ≤ r.weight κWide b s s u := by
  classical
  intro s
  let q := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
  let p := r.atAnchor u
  have hp : 0 < p.degree + p.word.length := by
    change 0 < r.1 + 2 + (List.ofFn q.2.val).length
    omega
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hpath := p.endpointPathWeight_le_cover hp hs hτ hκ Finset.univ
  let L := wickSpatialLength (wickSpatialSites s (Fin.append q.1 (anchor ∘ q.2.val)))
  have hsites : wickSpatialLength (wickSpatialSites s p.endpointPositions) = L := by
    change wickSpatialLength (wickSpatialSites s (Fin.append q.1 (anchor ∘ (List.ofFn q.2.val).get))) = _
    rw [Item5RelativeSourceSlot.append_sites_ofFn]
  simp only [hsites] at hpath
  let W := b ^ (r.1 + 2) / (r.1 + 2).factorial *
    s ^ (-engineeringDimension (r.1 + 2) (m + 1)) * s ^ jetWordOrder r.2.2
  have hW : 0 ≤ W := by unfold W; positivity
  let T := ∑ i : Fin (p.endpointLinks s).length,
    conditionalRGScaledEdgeLength s ((p.endpointLinks s).get i).1 ((p.endpointLinks s).get i).2
  have hEmpty (f : Fin ([] : List Item5WickLink).length → ℝ) : ∑ i, f i = 0 :=
    Finset.sum_eq_zero fun i _ => i.elim0
  have hseg : Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] [] (p.endpointLinks s) =
      ENNReal.ofReal (Real.exp (τ * T)) := by
    simp only [Item5AddressFamily.allSegmentsWeight, ite_true, hEmpty, zero_add, T, s]
  change ENNReal.ofReal (W * Real.exp (κ * L)) *
    Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] [] (p.endpointLinks s) ≤
    ENNReal.ofReal (W * Real.exp (κWide * L))
  rw [hseg, ← ENNReal.ofReal_mul (mul_nonneg hW (Real.exp_nonneg _)), mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpath hW)

open Classical in
/-- The selected initial positive occurrences keep their internal
connecting tree. Its exponential is paid by the same wide endpoint
budget that bounds the production coefficients. A tag requiring a distinct
ordinary endpoint rejects this seed. -/
theorem Item5PrimitivePrefix.addressRemainder_zero_source_env_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hB : SourceTranslation D.p B.initial)
    {κ κWide b ρ τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hwide : κ + 12 * τ ≤ κWide) (m : ℕ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    {C : ENNReal}
    (hC : item5EndpointMass (Item5Expansion.positiveWords B.initial) κWide b
      (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      r.weight κ b s s u * (B.addressRemainder 0 (r.atAnchor u)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep))
      (if keep [] then C / ENNReal.ofReal (ρ ^ (m + 1)) else 0) := by
  classical
  intro s
  let X : Item5CenteredState D := ⟨B.ordinary, B.initial⟩
  have hrow (u : Pt) (r : Item5RelativeSourceSlot m) :
      let p := r.atAnchor u
      (B.addressRemainder 0 p).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) =
        ‖p.read X‖ₑ * Item5AddressFamily.allSegmentsWeight D τ keep [] [] (p.endpointLinks s) := by
    intro p
    have hp : p.word ≠ [] := by
      have hlen : p.word.length = m + 1 := List.length_ofFn
      intro h
      rw [h, List.length_nil] at hlen
      omega
    rw [Item5PrimitivePrefix.addressRemainder, ite_eq_right hp]
    simp only [X, s, Item5AddressFamily.cutoffMass, Item5AddressFamily.withEndpointLinks,
      Item5AddressFamily.single, List.append_nil, Fintype.sum_unique]
  by_cases hk : keep []
  · rw [ite_eq_left hk]
    have hκWide : 0 ≤ κWide := by linarith only [hκ, hτ, hwide]
    refine (B.sourcePrefix_zero_env_of_endpointMass hB hκWide hb hρ m hC).of_le ?_ le_rfl
    intro u r
    let p := r.atAnchor u
    have hread : p.read X =
        Item5Expansion.positiveWords (B.sourcePrefix 0) p.word p.degree p.legs p.positions := by
      let q := item5TranslateSourcePlacement (r.1 + 2) m 0 u r.2.1
      let slot (e : SourceWord) : Item5RemainderSlot := ⟨e, r.1 + 2, r.2.2, q.1⟩
      change (slot (List.ofFn q.2.val)).read X =
        Item5Expansion.positiveWords (B.sourcePrefix 0) (List.ofFn q.2.val) (r.1 + 2) r.2.2 q.1
      rw [List.ofFn_succ]
      rfl
    rw [hrow u r, show Item5AddressFamily.allSegmentsWeight D τ keep [] [] (p.endpointLinks s) =
        Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] [] (p.endpointLinks s) by
          simp only [Item5AddressFamily.allSegmentsWeight, hk, ite_true]]
    change _ ≤ r.weight κWide b s s u *
      ‖Item5Expansion.positiveWords (B.sourcePrefix 0) p.word p.degree p.legs p.positions‖ₑ
    rw [← hread]
    calc
      _ = (r.weight κ b s s u * Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
          [] [] (p.endpointLinks s)) * ‖p.read X‖ₑ := by ac_rfl
      _ ≤ _ := mul_le_mul_left (r.weight_mul_endpointLinks_le_of_reserve D u hb hτ hwide) _
  · rw [ite_eq_right hk]
    refine ⟨fun _ => 0, fun u r => ?_, by simp⟩
    change r.weight κ b s s u * (B.addressRemainder 0 (r.atAnchor u)).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep) ≤ 0
    rw [hrow u r]
    simp only [Item5AddressFamily.allSegmentsWeight, hk, ite_false, mul_zero, le_refl]

open Classical in
/-- The chronological initial change has the same paid endpoint envelope.
Its sign is fixed by the chronological order, and the input budget uses
the modulus of the oppositely ordered endpoint difference. -/
theorem Item5PrimitivePrefix.addressRemainderChange_zero_source_env_of_endpointMass
    {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (hX : SourceTranslation D.p X.initial) (hY : SourceTranslation D.p Y.initial)
    {κ κWide b ρ τ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hρ : 0 < ρ) (hτ : 0 ≤ τ)
    (hwide : κ + 12 * τ ≤ κWide) (m : ℕ) (F : Item5Cutoff) (keep : List (Option ℕ) → Prop)
    {C : ENNReal}
    (hC : item5EndpointMass
      (item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial))
      κWide b (infraredScale D.shell 0) ρ ≤ C) :
    let s := infraredScale D.shell 0
    Env (fun u (r : Item5RelativeSourceSlot m) =>
      r.weight κ b s s u * (X.addressRemainderChange Y 0 (r.atAnchor u)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep))
      (if keep [] then C / ENNReal.ofReal (ρ ^ (m + 1)) else 0) := by
  classical
  intro s
  let B : Item5PrimitivePrefix D := { X with
    initial := fun e n l x => X.initial e n l x - Y.initial e n l x }
  have hB : SourceTranslation D.p B.initial := item5_sourceTranslation_sub hY hX
  have hwords : Item5Expansion.positiveWords B.initial =
      item5Difference (Item5Expansion.positiveWords X.initial) (Item5Expansion.positiveWords Y.initial) := by
    funext e n l x
    cases e with
    | nil => exact (sub_self (0 : ℂ)).symm
    | cons e es => rfl
  have hmass : item5EndpointMass (Item5Expansion.positiveWords B.initial) κWide b s ρ ≤ C :=
    hwords.symm ▸ hC
  have hcut (p : Item5RemainderSlot) (hp : p.word ≠ []) :
      (X.addressRemainderChange Y 0 p).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (B.addressRemainder 0 p).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) := by
    rcases p with ⟨_ | ⟨e, es⟩, n, l, x⟩
    · exact (hp rfl).elim
    · rw [addressRemainder, ite_eq_right hp, addressRemainderChange]
      simp only [Item5AddressFamily.cutoffMass, Item5AddressFamily.withEndpointLinks,
        Item5AddressFamily.single, List.append_nil, Fintype.sum_unique, Item5RemainderSlot.read,
        Item5CenteredState.remainder, B, ← ofReal_norm, norm_sub_rev (Y.initial (e, es) n l x)]
  refine (B.addressRemainder_zero_source_env_of_endpointMass hB hκ hb hρ hτ hwide m F keep
    hmass).of_le ?_ le_rfl
  intro u r
  let p := r.atAnchor u
  have hlen : p.word.length = m + 1 := List.length_ofFn
  have hp : p.word ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  exact mul_le_mul_right (hcut p hp).le _

end TiltedIsing.Impl.RG.Packet3
