-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnarySplit
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthPositiveUnarySelectedColumn
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthEmptySelectedSlices

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnchangedUnaryComponents
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCount
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioDegreeReserve
import Mathlib.Tactic

/-! # Sum selected ordinary unary birth columns over the complete labels -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel

/-- The complete placements of one selected unary component reindex to
the original ordered child word, pinned at the retained field. -/
theorem ordinaryBirth_selectedUnary_color_le
    {D : KernelChart} (j : ℕ) (P Q : Item5PrimitivePrefix D)
    (d : JetKernelOneStepCanonicalSelfIndex) (h : ChannelIx d.datum.family)
    (pin : Fin d.datum.external) (c : Item5InputComponent)
    (hc : c ∈ Item5CenteredState.selection D (j + 1) [])
    (F : Item5Cutoff) (τ R : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hR : 0 ≤ R) :
    let t := j + 1
    let X := P.replaceBefore Q t
    let Y := P.replaceBefore Q (t + 1)
    let H : Hist t := fun i => X.history i.val
    let K : Hist t := fun i => Y.history i.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell t
    let n := d.datum.external
    let q := d.datum.pairs
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    JetKernelTreeShellControl (X.paired t) κ s c₁ (‖ζ‖ * cΓ) →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s < ⊤ →
    (∑' z : {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0},
      let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
      let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
      let v : Item5CenteredAddress d.datum.family [] :=
        ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => c, .inl 0⟩
      ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
        ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))) *
        (v.addressChildren (D := D) H K (X.source t) (Y.source t) d.datum.mask
          (X.paired t).value (Y.paired t).value l x (X.addressRemainder t)
          (Y.addressRemainder t) (X.addressRemainderChange Y t)).cutoffMass F w) ≤
      (ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.1 + 2)) * item5PositiveUnaryColumnWeight d 0 ζ b cΓ) *
        ∑' l : Fin (d.1 + 2) → JetLeg, if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
          emptyBirthSelectedLabelMass X H K F κ τ b R keep c d.1 l else 0 := by
  intro t X Y H K ζ ξ s n q w hζ hξ hmax S hfin
  let a := d.datum.family
  let k := (a.words 0).length
  let N := d.1 + 2
  let W := item5UnarySlots a
  let p := W.symm (Fin.natAdd (q + q) pin)
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let J := {y : Fin k → Pt // y p = 0}
  let T := (Equiv.arrowCongr W.symm (Equiv.refl (JetLeg × Pt))).subtypeEquiv
    (p := fun z => (z (Fin.natAdd (q + q) pin)).2 = 0) (q := fun y => (y p).2 = 0)
    (fun z => by
      change _ ↔ (z (W p)).2 = 0
      rw [show W p = Fin.natAdd (q + q) pin from W.apply_symm_apply _]
      rfl)
  let E : Z ≃ ((Fin k → JetLeg) × J) := T.trans
    { toFun := fun y => (Prod.fst ∘ y.val, ⟨Prod.snd ∘ y.val, y.property⟩)
      invFun := fun y => ⟨fun i => (y.1 i, y.2.val i), y.2.property⟩
      left_inv := by intro y; apply Subtype.ext; funext i; exact Prod.eta _
      right_inv := by intro y; cases y; rfl }
  let A (l : Fin k → JetLeg) (x : Fin k → Pt) :=
    emptyBirthRelativeMass X H K (X.source t) (Y.source t) a d.datum.mask 0 c
      (l ∘ W.symm) x F κ τ keep
  let C := item5PositiveUnaryColumnWeight d 0 ζ b cΓ
  let G := ENNReal.ofReal (sineBranchDegreeWeight b s N)
  let V := ‖ζ⁻¹ ^ (N / 2)‖ₑ
  let Rsv := ENNReal.ofReal ((17 / 16 : ℝ) ^ N)
  have hζ' : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ)
  have hξ' : ξ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hξ)
  have hV : V ≠ 0 := enorm_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hζ'))
  have hV' : V ≠ ⊤ := enorm_ne_top
  apply (ENNReal.mul_le_mul_iff_right hV hV').mp
  rw [← ENNReal.tsum_mul_left]
  refine (ENNReal.tsum_le_tsum (g := fun z : Z => (C * G) * A (E z).1 (E z).2.val) ?_).trans ?_
  · intro z
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let z₀ := z.val ∘ Fin.castAdd n
    have he : jetKernelOneStepOccurrences z₀ l x = z.val := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact Fin.append_left _ _ i
      · exact Fin.append_right _ _ i
    have hpin : (jetKernelOneStepOccurrences z₀ l x ((a.words 0).get p)).2 = 0 := by
      rw [he, show (a.words 0).get p = W p from rfl, show W p = Fin.natAdd (q + q) pin from W.apply_symm_apply _]
      exact z.property
    have hcol := ordinaryBirth_selectedUnary_column_le (Nat.succ_ne_zero j) P Q d h z₀ l x p hpin
      (fun _ _ => c) hc F τ keep hκ hb hζ hξ hmax S
    have hl : (E z).1 ∘ W.symm = Prod.fst ∘ z.val := by
      funext i
      change (z.val (W (W.symm i))).1 = (z.val i).1
      rw [W.apply_symm_apply]
    have hx : (E z).2.val = Prod.snd ∘ z.val ∘ (a.words 0).get := rfl
    unfold A
    rw [hl, hx]
    have hr := congrArg (fun u : Fin (q + q + n) → JetLeg × Pt =>
      (C * G) * emptyBirthRelativeMass X H K (X.source t) (Y.source t)
        a d.datum.mask 0 c (Prod.fst ∘ u) (Prod.snd ∘ u ∘ (a.words 0).get) F κ τ keep) he
    exact hcol.trans_eq hr
  · let g (y : (Fin k → JetLeg) × J) := (C * G) * A y.1 y.2.val
    rw [show (∑' z : Z, g (E z)) = ∑' y, g y from E.tsum_eq g, ENNReal.tsum_prod']
    simp only [g, ENNReal.tsum_mul_left]
    have hs (l : Fin k → JetLeg) :
        ∑' x : J, A l x.val ≤ V *
          (Rsv * if d.datum.mask 0 l then emptyBirthRelativeLabelSlice X H K F κ τ R keep c l else 0) := by
      let α := l ∘ W.symm
      have hα : α ∘ (a.words 0).get = l := by
        funext i
        change l (W.symm (W i)) = l i
        rw [W.symm_apply_apply]
      have hdeg : 2 < k := by
        have htot := d.datum.total_degree
        simp only [Fin.sum_univ_one] at htot
        change 2 < (d.datum.family.words 0).length
        rw [d.datum.length 0, htot]
        exact (show 2 < 1 + 1 + 2 by decide).trans_le
          (Nat.add_le_add (Nat.add_le_add d.pairs_pos d.pairs_pos) d.datum.nonconstant)
      have hzero : (item5CenteredChild a d.datum.mask
          ((Item5CenteredState.localState D).component H (X.source t) [] c) 0
            (fun u => (α u, 0))).1 = none :=
        congrArg Prod.fst (item5_centeredChild_unary_of_selection a 0 hdeg d.datum.mask H
          (Nat.succ_ne_zero j) hζ' (X.source t) c hc _)
      have hsum := emptyBirthRelativeMass_pinned_sum_le X H K (X.source t) (Y.source t)
        hζ' hξ' (hmax.trans (by norm_num)) a d.datum.mask 0 hdeg.le p c α F κ τ b R hb hR keep hfin
      rw [hzero, Option.elim, ENNReal.ofReal_one, one_mul, hα] at hsum
      have hk : k = N := d.datum.length 0
      have hv : ‖ζ⁻¹ ^ (k / 2)‖ₑ = V := congrArg (fun m : ℕ => ‖ζ⁻¹ ^ (m / 2)‖ₑ) hk
      have hr : ENNReal.ofReal ((17 / 16 : ℝ) ^ k) = Rsv := congrArg
        (fun m : ℕ => ENNReal.ofReal ((17 / 16 : ℝ) ^ m)) hk
      rw [← hv, ← hr]
      exact hsum
    refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hs)).trans_eq ?_
    let L (l : Fin k → JetLeg) := if d.datum.mask 0 l then
      emptyBirthRelativeLabelSlice X H K F κ τ R keep c l else 0
    change (C * G) * (∑' l, V * (Rsv * L l)) = _
    simp only [ENNReal.tsum_mul_left]
    let e : (Fin k → JetLeg) ≃ (Fin N → JetLeg) :=
      Equiv.arrowCongr (finCongr (d.datum.length 0)) (Equiv.refl JetLeg)
    have hL (l : Fin N → JetLeg) :
        G * L (e.symm l) = if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
          emptyBirthSelectedLabelMass X H K F κ τ b R keep c d.1 l else 0 := by
      have he : e.symm l = l ∘ Fin.cast (d.datum.length 0) := rfl
      have hcast {m m' : ℕ} (hm : m = m') (v : Fin m' → JetLeg) :
          emptyBirthRelativeLabelSlice X H K F κ τ R keep c (v ∘ Fin.cast hm) =
            emptyBirthRelativeLabelSlice X H K F κ τ R keep c v := by
        subst m'
        rfl
      unfold L
      rw [he]
      by_cases hm : d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0))
      · rw [ite_eq_left hm, ite_eq_left hm]
        exact congrArg (G * ·) (hcast (d.datum.length 0) l)
      · simp only [hm, ite_false, mul_zero]
    simp_rw [← hL, ENNReal.tsum_mul_left]
    rw [show (∑' l : Fin N → JetLeg, L (e.symm l)) = ∑' l, L l from e.symm.tsum_eq L]
    change (C * G) * (V * (Rsv * ∑' l, L l)) = V * ((Rsv * C) * (G * ∑' l, L l))
    ac_rfl

namespace Item5PrescribedExpansion

/-- All original selected unary placements are bounded by the ordinary
selected label mass, with the ratio allowance included in both counting
bases. The input mass and all its tags are evaluated at the same cutoff. -/
theorem ordinaryUnarySelectedPlacementMass_le_of_shell
    {D : KernelChart} (j : ℕ) (P Q : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (τ R : ℝ) (keep : List (Option ℕ) → Prop)
    {κ b c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hR : 0 ≤ R) :
    let t := j + 1
    let X := P.replaceBefore Q t
    let Y := P.replaceBefore Q (t + 1)
    let H : Hist t := fun i => X.history i.val
    let K : Hist t := fun i => Y.history i.val
    let ζ := 1 + KernelChart.z H
    let ξ := 1 + KernelChart.z K
    let s := infraredScale D.shell t
    let a := (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖))
    let lam := (17 / 16 : ℝ) * (Real.sqrt cΓ / b)
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    JetKernelTreeShellControl (X.paired t) κ s c₁ (‖ζ‖ * cΓ) →
    Item5OrdinaryRow.mass (emptyBirthPredecessorRows X t F τ keep) κ b s s < ⊤ →
    a + lam ≤ 4 / 5 →
    ordinaryUnarySelectedPlacementMass X Y t F κ b τ keep ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * lam ^ 2) *
        (∑' n, ∑ l, ∑ c ∈ Item5CenteredState.selection D t [],
          emptyBirthSelectedLabelMass X H K F κ τ b R keep c n l) := by
  intro t X Y H K ζ ξ s a lam hζ hξ hmax S hfin hreserve
  let U := Item5CenteredState.selection D t []
  let L (f : ℕ) (l : Fin (f + 2) → JetLeg) :=
    ∑ c ∈ U, emptyBirthSelectedLabelMass X H K F κ τ b R keep c f l
  let W (d : JetKernelOneStepCanonicalSelfIndex) :=
    ENNReal.ofReal (4 * a ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2))
  have hweight (d : JetKernelOneStepCanonicalSelfIndex) :
      ENNReal.ofReal ((17 / 16 : ℝ) ^ (d.1 + 2)) * item5PositiveUnaryColumnWeight d 0 ζ b cΓ =
        W d := by
    let a₀ : ℝ := 17 / 16
    have hle := Nat.le_of_lt_succ (Finset.mem_range.mp d.2.1.property)
    have hpow : a₀ ^ (d.1 + 2) =
        a₀ ^ (d.1 - d.2.1.val) * a₀ ^ (d.2.1.val + 2) := by
      rw [← pow_add]
      congr 1
      omega
    unfold item5PositiveUnaryColumnWeight W
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change a₀ ^ (d.1 + 2) * _ =
      4 * (a₀ * (1 / Real.sqrt (2 * ‖ζ‖))) ^ (d.1 - d.2.1.val) *
        (a₀ * (Real.sqrt cΓ / b)) ^ (d.2.1.val + 2)
    rw [hpow, mul_pow, mul_pow, pow_zero, one_mul]
    ring
  have hcount := item5_sourceUnary_colorSlice_le L (fun _ => 1) a lam
    (by unfold a; positivity) (by unfold lam; positivity) hreserve
  simp only [mul_one, one_mul, tsum_fintype] at hcount
  refine le_trans ?_ hcount
  unfold ordinaryUnarySelectedPlacementMass
  apply ENNReal.tsum_le_tsum
  intro d
  let n := d.datum.external
  let q := d.datum.pairs
  let pin : Fin n := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.datum.nonconstant⟩
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let A (h : ChannelIx d.datum.family) (z : Z)
      (C : (i : Fin 1) → i ∈ Finset.univ → Item5InputComponent) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let v : Item5CenteredAddress d.datum.family [] :=
      ⟨fun u => u.elim0, h, z.val ∘ Fin.castAdd n, C, .inl 0⟩
    (v.addressChildren (D := D) H K (X.source t) (Y.source t) d.datum.mask
      (X.paired t).value (Y.paired t).value l x (X.addressRemainder t)
      (Y.addressRemainder t) (X.addressRemainderChange Y t)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep)
  let O (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
      ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))))
  let S₀ := fun l : Fin (d.1 + 2) → JetLeg =>
    if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then L d.1 l else 0
  let B := W d * ∑ l, S₀ l
  change (∑ h : ChannelIx d.datum.family, ∑' z : Z,
    O z * ∑ C ∈ Finset.univ.pi (fun _ : Fin 1 => U), A h z C) ≤ B
  have hcol (h : ChannelIx d.datum.family) :
      (∑' z : Z, O z * ∑ C ∈ Finset.univ.pi (fun _ : Fin 1 => U), A h z C) ≤ B := by
    let v (c : Item5InputComponent) :
        (i : Fin 1) → i ∈ Finset.univ → Item5InputComponent := fun _ _ => c
    have he (C : (i : Fin 1) → i ∈ Finset.univ → Item5InputComponent) :
        C = v (C 0 (Finset.mem_univ 0)) := by
      funext i hi
      have h0 : i = 0 := Subsingleton.elim _ _
      subst i
      rfl
    have hsum (z : Z) :
        (∑ C ∈ Finset.univ.pi (fun _ : Fin 1 => U), A h z C) = ∑ c ∈ U, A h z (v c) := by
      refine (Finset.sum_congr rfl fun C _ => congrArg (A h z) (he C)).trans ?_
      exact item5_sum_unary_components U (fun c => A h z (v c))
    simp_rw [hsum, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    let L₀ (c : Item5InputComponent) (l : Fin (d.1 + 2) → JetLeg) :=
      if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then
        emptyBirthSelectedLabelMass X H K F κ τ b R keep c d.1 l else 0
    calc
      _ ≤ ∑ c ∈ U, W d * ∑ l, L₀ c l := by
        apply Finset.sum_le_sum
        intro c hc
        have hx := ordinaryBirth_selectedUnary_color_le j P Q d h pin c hc F τ R keep
          hκ hb hR hζ hξ hmax S hfin
        refine hx.trans_eq ?_
        change _ * (∑' l, L₀ c l) = W d * ∑ l, L₀ c l
        rw [hweight, tsum_fintype]
      _ = B := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro l _
        unfold S₀ L₀ L
        split_ifs <;> simp
  have hcard := Fintype.card_le_one_iff_subsingleton.mpr (unaryChannel_subsingleton d.datum.family)
  refine (Finset.sum_le_sum (fun h _ => hcol h)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simpa only [one_mul] using mul_le_mul_left
    (Nat.cast_le_one.mpr hcard : (Fintype.card (ChannelIx d.datum.family) : ENNReal) ≤ 1) B

end Item5PrescribedExpansion
end TiltedIsing.Impl.RG.Packet3
