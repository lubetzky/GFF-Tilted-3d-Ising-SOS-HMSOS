-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryWindowSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryCount

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryExteriorMass
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryScaling
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Absolute inherited unary mass over the actual common cutoff -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PrimitivePrefix

private noncomputable def inheritedUnaryRow {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (d : JetKernelOneStepCanonicalSelfIndex) (l : Fin d.datum.external → JetLeg)
    (x : Fin d.datum.external → Pt) : ENNReal :=
  let a := d.datum
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  ∑ v ∈ Item5CenteredAddress.window (a := a.family) (e := [])
    ((F.1.lattice j).internalAt x a.pairs) (Item5CenteredState.selection D j),
    (v.addressChildren (D := D) H H' (X.source j) (Y.source j) a.mask
      (X.paired j).value (Y.paired j).value l x
      (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)

private theorem ordinaryWickMarkMass_unary_le {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (κ b τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    X.ordinaryWickMarkMass Y F j true κ b τ keep ≤
      Item5OrdinaryRow.mass (fun r =>
        ∑ d ∈ (F.1.lattice j).self (r.1 + 1),
          X.inheritedUnaryRow Y F j τ keep d.val
            (r.2.1 ∘ Fin.cast d.property) (r.2.2.val ∘ Fin.cast d.property)) κ b s t := by
  intro s t
  unfold ordinaryWickMarkMass
  refine le_trans ?_ (Item5OrdinaryRow.mass_exteriorProbes_le D _ κ b s t)
  apply Item5OrdinaryRow.mass_mono
  intro r
  apply Finset.sum_le_sum
  intro π _
  apply mul_le_mul_right
  rw [Finset.sum_filter]
  simp only [Item5FieldRootAddress.window, Finset.sum_sigma, Finset.sum_disjSum]
  simp [Item5FieldColor.siblings, Item5FieldColor.datum, inheritedUnaryRow,
    Item5OrdinaryRow.slot, Item5RemainderSlot.exteriorProbe, jetRelativePermute,
    Function.comp_def]
  exact le_rfl

private theorem completeOccurrence_tsum {q n : ℕ}
    (V : (Fin n → JetLeg) → (Fin n → Pt) → (Fin (q + q) → JetLeg × Pt) → ENNReal)
    (pin : Fin n) :
    (∑' l, ∑' x : {x : Fin n → Pt // x pin = 0}, ∑' z, V l x.val z) =
      ∑' z : {z : Fin (q + q + n) → JetLeg × Pt //
        (z (Fin.natAdd (q + q) pin)).2 = 0},
          V (fun i => (z.val (Fin.natAdd (q + q) i)).1)
            (fun i => (z.val (Fin.natAdd (q + q) i)).2)
            (fun i => z.val (Fin.castAdd n i)) := by
  let E : ((Fin n → JetLeg) × {x : Fin n → Pt // x pin = 0}) ×
      (Fin (q + q) → JetLeg × Pt) ≃
      {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0} :=
    { toFun := fun p => ⟨jetKernelOneStepOccurrences p.2 p.1.1 p.1.2.val, by
        simp only [jetKernelOneStepOccurrences, Fin.append_right, p.1.2.property]⟩
      invFun := fun z =>
        ⟨⟨fun i => (z.val (Fin.natAdd (q + q) i)).1,
          ⟨fun i => (z.val (Fin.natAdd (q + q) i)).2, z.property⟩⟩,
          fun i => z.val (Fin.castAdd n i)⟩
      left_inv := by
        rintro ⟨⟨l, x⟩, z⟩
        simp [jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right]
      right_inv := by
        intro z
        apply Subtype.ext
        funext i
        refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i <;>
          simp [jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right] }
  let f (p : ((Fin n → JetLeg) × {x : Fin n → Pt // x pin = 0}) ×
      (Fin (q + q) → JetLeg × Pt)) := V p.1.1 p.1.2.val p.2
  calc
    _ = ∑' p, f p := by simp only [f, ENNReal.tsum_prod']
    _ = _ := (E.symm.tsum_eq f).symm

private theorem inheritedUnaryRow_pretrim_le {D : KernelChart} (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (τ : ℝ) (keep : List (Option ℕ) → Prop)
    (hh : X.history j = Y.history j) (hg : X.paired j = Y.paired j)
    {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ)
    (S : JetKernelTreeShellControl (X.paired j) κ (infraredScale D.shell j) c₁ cΓ)
    (d : JetKernelOneStepCanonicalSelfIndex) (pin : Fin d.datum.external) :
    let s := infraredScale D.shell j
    let ζ := 1 + (X.history j).2
    let R := fun r : Item5OrdinaryRow => (X.addressRemainderChange Y j r.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ keep)
    (∑' l : Fin d.datum.external → JetLeg,
      ∑' x : {x : Fin d.datum.external → Pt // x pin = 0},
        ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          X.inheritedUnaryRow Y F j τ keep d l x.val) ≤
      ENNReal.ofReal (‖jetKernelOneStepDatumNormalization d.datum.family‖ *
        (cΓ * s) ^ d.datum.pairs * ‖ζ⁻¹ ^ ((d.1 + 2) / 2)‖) *
          ∑' l : Fin (d.1 + 2) → JetLeg,
            if d.datum.mask 0 (fun i => l (Fin.cast (d.datum.length 0) i)) then
              Item5OrdinaryRow.slice R κ s (n := d.1 + 1) l else 0 := by
  intro s ζ R
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  have hlast : H (Fin.last j) = H' (Fin.last j) := hh
  let a := d.datum
  by_cases hExists : Nonempty (ChannelIx a.family)
  · let h : ChannelIx a.family := Classical.choice hExists
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let adj (z : Fin (a.pairs + a.pairs) → JetLeg × Pt) : Item5CenteredAddress a.family [] :=
      ⟨fun k => k.elim0, h, z, fun _ _ => .regular, .inl 0⟩
    let cost (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) :=
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
    let value (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) z :=
      ((adj z).addressChildren (D := D) H H (X.source j) (X.source j) a.mask
        (X.paired j).value (X.paired j).value l x
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j)).cutoffMass F w
    have hrow (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) :
        X.inheritedUnaryRow Y F j τ keep d l x ≤ ∑' z, value l x z := by
      unfold inheritedUnaryRow
      change (∑ v ∈ Item5CenteredAddress.window _ _,
        (v.addressChildren H H' _ _ a.mask (X.paired j).value (Y.paired j).value l x _ _ _).cutoffMass F w) ≤ _
      rw [← hg]
      refine (Item5CenteredAddress.sum_cutoffMass_inheritedUnary_le H H' hlast (X.source j)
        (Y.source j) a.mask (X.paired j).value l x (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) _ _ F τ keep h).trans ?_
      exact ENNReal.sum_le_tsum _
    change (∑' l, ∑' x : {x : Fin a.external → Pt // x pin = 0},
      cost l x.val * X.inheritedUnaryRow Y F j τ keep d l x.val) ≤ _
    calc
      _ ≤ ∑' l, ∑' x : {x : Fin a.external → Pt // x pin = 0},
          cost l x.val * ∑' z, value l x.val z := by
        apply ENNReal.tsum_le_tsum
        intro l
        apply ENNReal.tsum_le_tsum
        intro x
        exact mul_le_mul_right (hrow l x.val) (cost l x.val)
      _ ≤ _ := by
        have hreindex (l : Fin a.external → JetLeg)
            (x : {x : Fin a.external → Pt // x pin = 0}) :
            cost l x.val * ∑' z, value l x.val z = ∑' z, cost l x.val * value l x.val z :=
          (ENNReal.tsum_mul_left).symm
        simp_rw [hreindex]
        rw [completeOccurrence_tsum (fun l x z => cost l x * value l x z) pin]
        exact X.addressRemainderChange_unary_wickMass Y j F hκ τ keep a.family (a.length 0)
          h pin a.mask H (X.source j) S
  · have hzero (l : Fin a.external → JetLeg) (x : Fin a.external → Pt) :
        X.inheritedUnaryRow Y F j τ keep d l x = 0 := by
      unfold inheritedUnaryRow
      apply Finset.sum_eq_zero
      intro v _
      exact (hExists ⟨v.2.1⟩).elim
    simp only [hzero, mul_zero, tsum_zero, zero_le]

/-- The absolute inherited unary sum over the actual cutoff addresses.
Only the earlier allocated mark at the same cutoff enters the bound. -/
theorem ordinaryWickMarkMass_unary_le_of_shellControl {D : KernelChart}
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (τ : ℝ)
    (keep : List (Option ℕ) → Prop)
    (hh : X.history j = Y.history j) (hg : X.paired j = Y.paired j)
    (g : JetKernelOneStepPairingData D.p)
    (S : JetKernelTreeShellControl g κ (infraredScale D.shell j) c₁ cΓ)
    (hp : X.paired j = rescalePairing g (1 + (X.history j).2))
    (hz : (1 + (X.history j).2) ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (X.history j).2‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    let R (r : Item5OrdinaryRow) := (X.addressRemainderChange Y j r.slot).cutoffMass F w
    X.ordinaryWickMarkMass Y F j true κ b τ keep ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        Item5OrdinaryRow.mass R κ b s s := by
  intro s w R
  let ζ := 1 + (X.history j).2
  let α := 1 / Real.sqrt (2 * ‖ζ‖)
  let lam := Real.sqrt cΓ / b
  let Q := X.inheritedUnaryRow Y F j τ keep
  have S' : JetKernelTreeShellControl (X.paired j) κ s (‖ζ‖ * c₁) (‖ζ‖ * cΓ) := by
    rw [hp]
    exact rescalePairing_shellControl S ζ ‖ζ‖ (norm_pos_iff.mpr hz) le_rfl
  have hscalar : 4 * jetKernelOneStepSelfConstant * lam ^ 2 =
      4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2 := by
    dsimp only [lam]
    rw [div_pow, Real.sq_sqrt S.gram_pos.le]
    ring
  rw [← hscalar]
  apply (X.ordinaryWickMarkMass_unary_le Y F j κ b τ keep).trans
  rw [infraredScale_succ]
  let J (d : JetKernelOneStepCanonicalSelfIndex) :=
    ENNReal.ofReal (4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) *
      (ENNReal.ofReal (b ^ (d.1 + 2) * s ^ (((d.1 + 2 : ℕ) : ℝ) / 2 - 2)) *
        ((d.1 + 2).factorial : ENNReal)⁻¹) *
      (∑' l : Fin (d.1 + 2) → JetLeg,
        if d.datum.mask 0 (fun i => l (Fin.cast (d.datum.length 0) i)) then
          Item5OrdinaryRow.slice R κ s (n := d.1 + 1) l else 0)
  refine le_trans ?_ (Item5OrdinaryRow.tsum_unary_colorSlice_le R κ b s α lam
    (by dsimp [α]; positivity) (by dsimp [lam]; positivity) hreserve)
  let B := fun n : ℕ => {d : JetKernelOneStepCanonicalSelfIndex // d.datum.external = n + 1}
  let U (n : ℕ) (d : B n) (z : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :=
    Item5OrdinaryRow.weight ⟨n, z⟩ κ b s (s / 2) *
      Q d.val (z.1 ∘ Fin.cast d.property) (z.2.val ∘ Fin.cast d.property)
  have hpoint (n : ℕ) (d : B n) : (∑' z, U n d z) ≤ J d.val := by
    obtain ⟨d, hd⟩ := d
    let pin : Fin d.datum.external := Fin.cast hd.symm 0
    let e : ((Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) ≃
        ((Fin d.datum.external → JetLeg) × {x : Fin d.datum.external → Pt // x pin = 0}) :=
      (Equiv.arrowCongr (Fin.castOrderIso hd.symm).toEquiv (Equiv.refl JetLeg)).prodCongr
        ((Equiv.arrowCongr (Fin.castOrderIso hd.symm).toEquiv (Equiv.refl Pt)).subtypeEquiv
          (fun x => by
            change x 0 = 0 ↔ x (Fin.cast hd (Fin.cast hd.symm 0)) = 0
            rw [Fin.cast_cast, Fin.cast_eq_self]))
    let C : ENNReal :=
      ENNReal.ofReal (b ^ d.datum.external *
        (s / 2) ^ ((d.datum.external : ℝ) / 2 - 2)) * (d.datum.external.factorial : ENNReal)⁻¹
    let K (z : (Fin d.datum.external → JetLeg) × {x : Fin d.datum.external → Pt // x pin = 0}) :=
      ENNReal.ofReal ((s / 2) ^ jetWordOrder z.1 *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s z.2.val))) * Q d z.1 z.2.val
    have hU (z : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :
        U n ⟨d, hd⟩ z = C * K (e z) := by
      have hL : wickSpatialSites s (z.2.val ∘ Fin.cast hd) = wickSpatialSites s z.2.val := by
        unfold wickSpatialSites
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨Fin.cast hd i, hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨Fin.cast hd.symm i, by rwa [Fin.cast_cast, Fin.cast_eq_self]⟩
      have hJ : jetWordOrder (z.1 ∘ Fin.cast hd) = jetWordOrder z.1 :=
        (Fin.castOrderIso hd).toEquiv.sum_comp (fun i => (z.1 i).2.order)
      change _ = C * (ENNReal.ofReal ((s / 2) ^ jetWordOrder (z.1 ∘ Fin.cast hd) *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s (z.2.val ∘ Fin.cast hd)))) * _)
      have hC : C = ENNReal.ofReal (b ^ (n + 1) *
          (s / 2) ^ (((n + 1 : ℕ) : ℝ) / 2 - 2)) * ((n + 1).factorial : ENNReal)⁻¹ :=
        congrArg (fun k : ℕ => ENNReal.ofReal (b ^ k * (s / 2) ^ ((k : ℝ) / 2 - 2)) *
          (k.factorial : ENNReal)⁻¹) hd
      dsimp only [U, Item5OrdinaryRow.weight]
      rw [hL, hJ, hC, mul_assoc]
      rfl
    simp_rw [hU]
    rw [ENNReal.tsum_mul_left, e.tsum_eq, ENNReal.tsum_prod']
    apply (mul_le_mul_right (X.inheritedUnaryRow_pretrim_le Y F j τ keep hh hg hκ S' d pin) C).trans_eq
    rw [← mul_assoc]
    congr 1
    let wOut := b ^ d.datum.external * (s / 2) ^ ((d.datum.external : ℝ) / 2 - 2)
    let wIn := b ^ (d.1 + 2) * s ^ (((d.1 + 2 : ℕ) : ℝ) / 2 - 2)
    let dOut := (d.datum.external.factorial : ℝ)
    let dIn := ((d.1 + 2).factorial : ℝ)
    let G := ‖jetKernelOneStepDatumNormalization d.datum.family‖ *
      (‖ζ‖ * cΓ * s) ^ d.datum.pairs * ‖ζ⁻¹ ^ ((d.1 + 2) / 2)‖
    let L := 4 * α ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)
    have hOut : 0 < dOut := by dsimp [dOut]; exact_mod_cast Nat.factorial_pos _
    have hIn : 0 < dIn := by dsimp [dIn]; exact_mod_cast Nat.factorial_pos _
    have hL : 0 ≤ L := by dsimp [L, α, lam]; positivity
    have hw : 0 ≤ wOut := by dsimp [wOut]; positivity [S.scale_pos]
    change (ENNReal.ofReal wOut * (d.datum.external.factorial : ENNReal)⁻¹) * ENNReal.ofReal G =
      ENNReal.ofReal L * (ENNReal.ofReal wIn * ((d.1 + 2).factorial : ENNReal)⁻¹)
    have hc₁ : ENNReal.ofReal (wOut / dOut) =
        ENNReal.ofReal wOut * (d.datum.external.factorial : ENNReal)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hOut]
      simp only [dOut, ENNReal.ofReal_natCast, div_eq_mul_inv]
    have hc₂ : ENNReal.ofReal (wIn / dIn) =
        ENNReal.ofReal wIn * ((d.1 + 2).factorial : ENNReal)⁻¹ := by
      rw [ENNReal.ofReal_div_of_pos hIn]
      simp only [dIn, ENNReal.ofReal_natCast, div_eq_mul_inv]
    rw [← hc₁, ← hc₂, ← ENNReal.ofReal_mul (div_nonneg hw hOut.le), ← ENNReal.ofReal_mul hL]
    exact congrArg ENNReal.ofReal (item5_unary_datum_engineering d ζ hz hb S.scale_pos S.gram_pos)
  have hInject : Function.Injective (fun u : Σ n : ℕ, B n => u.2.val) := by
    rintro ⟨n, d⟩ ⟨k, e⟩ he
    have hn : n = k := Nat.succ.inj (d.property.symm.trans ((congrArg (fun t => t.datum.external) he).trans e.property))
    subst k
    exact congrArg (Sigma.mk n) (Subtype.ext he)
  calc
    _ ≤ ∑' n, ∑' d : B n, ∑' z, U n d z := by
      unfold Item5OrdinaryRow.mass
      rw [ENNReal.tsum_sigma']
      apply ENNReal.tsum_le_tsum
      intro n
      have hs (z : (Fin (n + 1) → JetLeg) × RGAnchoredPositionTuple n) :
          (if (⟨n, z⟩ : Item5OrdinaryRow).1 = 0 then 0 else
            Item5OrdinaryRow.weight ⟨n, z⟩ κ b s (s / 2) *
              ∑ d ∈ (F.1.lattice j).self (n + 1),
                Q d.val (z.1 ∘ Fin.cast d.property) (z.2.val ∘ Fin.cast d.property)) ≤
              ∑' d : B n, U n d z := by
        split
        · exact bot_le
        · rw [Finset.mul_sum]
          exact ENNReal.sum_le_tsum _
      exact (ENNReal.tsum_le_tsum hs).trans_eq ENNReal.tsum_comm
    _ ≤ ∑' n, ∑' d : B n, J d.val :=
      ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (hpoint n))
    _ ≤ ∑' d, J d := by
      exact (ENNReal.tsum_sigma' (f := fun u : Σ n, B n => J u.2.val)).symm.le.trans
        (ENNReal.tsum_comp_le_tsum_of_injective hInject J)

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
