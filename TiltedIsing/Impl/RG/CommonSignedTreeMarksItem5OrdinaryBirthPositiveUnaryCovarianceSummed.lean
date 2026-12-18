-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnaryCovariance

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryPinned
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryPinned
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryCount
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceCount
import Mathlib.Tactic

/-! # Sum positive-shell ordinary unary cofactor births on the original cutoff -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The covariance selections in the original complete ordinary unary
placement, summed with both residual entry indices. The unary channel
has no tree line. -/
@[expose] noncomputable def ordinaryUnaryCovariancePlacementMass
    {D : KernelChart} (old new : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) : ENNReal :=
  let H : Hist j := fun i => old.history i.val
  let K : Hist j := fun i => new.history i.val
  let s := infraredScale D.shell j
  ∑' c : JetKernelOneStepCanonicalSelfIndex,
    let n := c.datum.external
    let q := c.datum.pairs
    let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) c.datum.nonconstant⟩
    ∑ h : ChannelIx c.datum.family,
      ∑ mark : Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length),
        ∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
          let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
          let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
          ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
            ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))) *
          ∑ C ∈ Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j []),
            let u : Item5CenteredAddress c.datum.family [] :=
              ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, C, .inr (.inr mark)⟩
            (u.addressChildren (D := D) H K (old.source j) (new.source j) c.datum.mask
              (old.paired j).value (new.paired j).value l x (old.addressRemainder j)
              (new.addressRemainder j) (old.addressRemainderChange new j)).cutoffMass F
                (Item5AddressFamily.allSegmentsWeight D τ keep)

/-- Sum all original ordinary unary cofactor placements, retaining the
tags on the new-side child and paying the two marked indices from the
degree reserve. -/
theorem ordinaryUnaryCovariancePlacementMass_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (j : ℕ) (hj : j ≠ 0)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hP : D.item5ShellControl j (P.oldPair j) κ c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) κ c₁ cΓ M)
    (hPQ : P.RelativePairing Q j κ c₁ cΓ M d)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUP : ‖1 + (P.history j).2‖ ≤ U) (hUQ : ‖1 + (Q.history j).2‖ ≤ U)
    (hact : ‖1 + (Q.history j).2‖ * d + ‖(Q.history j).2 - (P.history j).2‖ ≤ activity)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let old := P.toPrimitive.replaceBefore Q.toPrimitive j
    let new := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let s := infraredScale D.shell j
    let ζ := 1 + (Q.history j).2
    let a := 1 / Real.sqrt (2 * ‖ζ‖)
    let lam := Real.sqrt (4 * (U * cΓ / ‖ζ‖)) / b
    a + lam ≤ 4 / 5 →
      ordinaryUnaryCovariancePlacementMass old new j F κ b τ keep ≤
        ENNReal.ofReal activity * ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * lam ^ 2) *
          Item5OrdinaryRow.mass (fun r =>
            new.ordinaryUnchangedUnaryInput j F τ keep (r.1 + 1) r.2.1 r.2.2.val) κ b s s := by
  intro old new s ζ α lam hreserve
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let A (r : Item5OrdinaryRow) :=
    new.ordinaryUnchangedUnaryInput j F τ keep (r.1 + 1) r.2.1 r.2.2.val
  let G := U * cΓ / ‖ζ‖
  let IW (c : JetKernelOneStepCanonicalSelfIndex) :=
    ENNReal.ofReal (b ^ (c.1 + 2) * s ^ (((c.1 + 2 : ℕ) : ℝ) / 2 - 2)) *
      ((c.1 + 2).factorial : ENNReal)⁻¹
  let J (c : JetKernelOneStepCanonicalSelfIndex) :=
    IW c * ∑' l : Fin (c.1 + 2) → JetLeg,
      if c.datum.mask 0 (l ∘ Fin.cast (c.datum.length 0)) then
        Item5OrdinaryRow.slice A κ s (n := c.1 + 1) l else 0
  let W (c : JetKernelOneStepCanonicalSelfIndex) := item5PositiveUnaryColumnWeight c 0 ζ b (4 * G)
  have hcount : (∑' c, W c * J c) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * lam ^ 2) *
        Item5OrdinaryRow.mass A κ b s s := by
    refine le_trans ?_ (Item5OrdinaryRow.tsum_unary_colorSlice_le A κ b s α lam
      (by unfold α; positivity) (by unfold lam; positivity) hreserve)
    apply le_of_eq
    apply tsum_congr
    intro c
    simp only [W, J, G, IW, item5PositiveUnaryColumnWeight, pow_zero, one_mul, α, lam,
      mul_assoc, Function.comp_def]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hcount (ENNReal.ofReal activity))
  unfold ordinaryUnaryCovariancePlacementMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro c
  let d := c.datum
  let n := d.external
  let q := d.pairs
  let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let k := (Fin.castOrderIso (d.length 0).symm).toEquiv.trans (item5UnarySlots d.family)
  let f (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ k
    let x := Prod.snd ∘ z.val ∘ k
    if d.mask 0 (l ∘ Fin.cast (d.length 0)) then
      ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
        new.ordinaryUnchangedUnaryInput j F τ keep (c.1 + 2) l x else 0
  have hpositions : (∑' z : Z, f z) = ∑' l : Fin (c.1 + 2) → JetLeg,
      if d.mask 0 (l ∘ Fin.cast (d.length 0)) then
        Item5OrdinaryRow.slice A κ s (n := c.1 + 1) l else 0 :=
    new.ordinaryUnchangedUnary_positions j F κ s τ keep d.family (d.length 0) pin
      (fun l => d.mask 0 (l ∘ Fin.cast (d.length 0)))
  let C := ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c 0 ζ b G * IW c
  have hlabel (h : ChannelIx d.family)
      (mark : Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length)) (z : Z) :
      let H : Hist j := fun i => old.history i.val
      let K : Hist j := fun i => new.history i.val
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
      let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
      ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
        ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))) *
        (∑ S ∈ Finset.univ.pi (fun _ : Fin 1 => Item5CenteredState.selection D j []),
          let u : Item5CenteredAddress d.family [] :=
            ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, S, .inr (.inr mark)⟩
          (u.addressChildren (D := D) H K (old.source j) (new.source j) d.mask
            (old.paired j).value (new.paired j).value l x (old.addressRemainder j)
            (new.addressRemainder j) (old.addressRemainderChange new j)).cutoffMass F
              (Item5AddressFamily.allSegmentsWeight D τ keep)) ≤ C * f z := by
    intro H K l x
    let v : Item5CenteredAddress d.family [] :=
      ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, .inr (.inr mark)⟩
    let p := v.childSlot l x 0
    let L := Prod.fst ∘ z.val ∘ k
    let P₀ := Prod.snd ∘ z.val ∘ k
    have hz : jetKernelOneStepOccurrences v.2.2.1 l x = z.val := by
      funext i
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
      · rw [jetKernelOneStepOccurrences, Fin.append_left]
        rfl
      · rw [jetKernelOneStepOccurrences, Fin.append_right]
        rfl
    have he (i : Fin (d.family.words 0).length) :
        k (Fin.cast (d.length 0) i) = (d.family.words 0).get i := by
      change item5UnarySlots d.family (Fin.cast (d.length 0).symm (Fin.cast (d.length 0) i)) = _
      rw [Fin.cast_cast, Fin.cast_eq_self]
      rfl
    have hl : p.legs = L ∘ Fin.cast (d.length 0) := by
      change (fun i => (jetKernelOneStepOccurrences v.2.2.1 l x ((d.family.words 0).get i)).1) = _
      rw [hz]
      exact funext fun i => congrArg (fun t => (z.val t).1) (he i).symm
    have hp : p.positions = P₀ ∘ Fin.cast (d.length 0) := by
      change (fun i => (jetKernelOneStepOccurrences v.2.2.1 l x ((d.family.words 0).get i)).2) = _
      rw [hz]
      exact funext fun i => congrArg (fun t => (z.val t).2) (he i).symm
    have hslt : p = ⟨[], c.1 + 2, L, P₀⟩ := by
      have h' : p = ⟨[], (d.family.words 0).length, L ∘ Fin.cast (d.length 0),
          P₀ ∘ Fin.cast (d.length 0)⟩ :=
        congrArg₂ (Item5RemainderSlot.mk [] (d.family.words 0).length) hl hp
      rw [h', unarySlot_cast (d.length 0)]
      congr 1
    have hJ := congrArg (fun r : Item5RemainderSlot => jetWordOrder r.legs) hslt
    have hsites := congrArg (fun r : Item5RemainderSlot => wickSpatialSites s r.positions) hslt
    have hA := congrArg (fun r : Item5RemainderSlot =>
      new.ordinaryUnchangedUnaryInput j F τ keep r.degree r.legs r.positions) hslt
    have hw : ENNReal.ofReal (b ^ (c.1 + 2) * s ^ (((c.1 + 2 : ℕ) : ℝ) / 2 - 2) /
        (c.1 + 2).factorial) = IW c := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, div_eq_mul_inv]
    have hcol := P.ordinaryUnary_covariance_components_le_column Q j hj hκ hb hP hQ hPQ
      hζP hζQ hd hM hΓ hU hUP hUQ hact c h l x (z.val ∘ Fin.castAdd n) mark.1 mark.2 F τ keep
    refine hcol.trans_eq ?_
    change ENNReal.ofReal activity * item5PositiveUnaryColumnWeight c 0 ζ b G *
      (if d.mask 0 p.legs then
        ENNReal.ofReal (b ^ (c.1 + 2) * s ^ (((c.1 + 2 : ℕ) : ℝ) / 2 - 2) / (c.1 + 2).factorial *
          (s ^ jetWordOrder p.legs * Real.exp (κ * wickSpatialLength (wickSpatialSites s p.positions)))) *
            new.ordinaryUnchangedUnaryInput j F τ keep p.degree p.legs p.positions else 0) = C * f z
    have hm : d.mask 0 p.legs ↔ d.mask 0 (L ∘ Fin.cast (d.length 0)) :=
      iff_of_eq (congrArg (d.mask 0) hl)
    by_cases hm₀ : d.mask 0 p.legs
    · rw [ite_eq_left hm₀, ENNReal.ofReal_mul (by positivity), hw, hJ, hsites, hA]
      unfold C f
      rw [ite_eq_left (hm.mp hm₀)]
      ac_rfl
    · rw [ite_eq_right hm₀, mul_zero]
      unfold f
      rw [ite_eq_right (mt hm.mpr hm₀), mul_zero]
  have hch := Fintype.card_le_one_iff_subsingleton.mpr (unaryChannel_subsingleton d.family)
  calc
    _ ≤ ∑ h : ChannelIx d.family, ∑ _mark :
        Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length),
          ∑' z : Z, C * f z :=
      Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun m _ => ENNReal.tsum_le_tsum (hlabel h m)
    _ = ∑ _h : ChannelIx d.family, (q : ENNReal) ^ 2 * (C * ∑' z : Z, f z) := by
      apply Finset.sum_congr rfl
      intro h _
      have hz := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
      simp only [hz, Nat.sub_zero, ENNReal.tsum_mul_left, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, pow_two]
    _ ≤ (q : ENNReal) ^ 2 * (C * ∑' z : Z, f z) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simpa only [one_mul] using mul_le_mul_left
        (Nat.cast_le_one.mpr hch : (Fintype.card (ChannelIx d.family) : ENNReal) ≤ 1)
        ((q : ENNReal) ^ 2 * (C * ∑' z : Z, f z))
    _ ≤ ENNReal.ofReal activity * (W c * J c) := by
      rw [hpositions]
      have he : (q : ENNReal) ^ 2 * (C * ∑' l : Fin (c.1 + 2) → JetLeg,
          if d.mask 0 (l ∘ Fin.cast (d.length 0)) then Item5OrdinaryRow.slice A κ s (n := c.1 + 1) l else 0) =
          ENNReal.ofReal activity * (((q : ENNReal) ^ 2 * item5PositiveUnaryColumnWeight c 0 ζ b G) * J c) := by
        unfold C J
        ac_rfl
      rw [he]
      exact mul_le_mul_right (mul_le_mul_left (unaryCofactor_countedWeight_le c 0 ζ hb) (J c)) _

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
