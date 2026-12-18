-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryBirthInitialUnary

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstUnary
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryUnaryPinned
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceCount
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

/-! # The ordinary unary covariance birth at shell zero -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

private theorem initialUnaryBirth_label_le {D : KernelChart}
    (P Q : Item5PrescribedExpansion D) (hP₀ : (P.history 0).2 = 0) (hQ₀ : (Q.history 0).2 = 0)
    {κ b c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hP : D.item5ShellControl 0 (P.oldPair 0) κ c₁ cΓ M)
    (hQ : D.item5ShellControl 0 (Q.oldPair 0) κ c₁ cΓ M)
    (hPQ : P.RelativePairing Q 0 κ c₁ cΓ M d)
    (c : JetKernelOneStepCanonicalSelfIndex) (v : Item5CenteredAddress c.datum.family [])
    (l : Fin c.datum.external → JetLeg) (x : Fin c.datum.external → Pt)
    (hc : v.2.2.2.1 0 (Finset.mem_univ 0) = .regular)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
    let H : Hist 0 := fun j => X.history j.val
    let K : Hist 0 := fun j => Y.history j.val
    let s := infraredScale D.shell 0
    let n := c.datum.external
    let p := v.childSlot l x 0
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (v.addressChildren (D := D) H K (X.source 0) (Y.source 0) c.datum.mask
        (X.paired 0).value (Y.paired 0).value l x
        (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F w ≤
      if v.2.2.2.2.isRight then
        ENNReal.ofReal d * item5PositiveUnaryColumnWeight c 0 1 b cΓ *
          ((ENNReal.ofReal (b ^ (c.1 + 2) * s ^ (((c.1 + 2 : ℕ) : ℝ) / 2 - 2)) *
            ((c.1 + 2).factorial : ENNReal)⁻¹) *
            if c.datum.mask 0 p.legs then
              ENNReal.ofReal (s ^ jetWordOrder p.legs *
                Real.exp (κ * wickSpatialLength (wickSpatialSites s p.positions))) *
                (Y.addressRemainder 0 p).cutoffMass F w else 0)
      else 0 := by
  intro X Y H K s n p w
  let cost := ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2)) *
    (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))
  let A := v.addressChildren (D := D) H K (X.source 0) (Y.source 0) c.datum.mask
    (X.paired 0).value (Y.paired 0).value l x
    (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)
  let W := v.wickFactor (D := D) H K (X.source 0) (Y.source 0) c.datum.mask
    (X.paired 0).value (Y.paired 0).value l x
  change cost * A.cutoffMass F w ≤ _
  have hj (j : Fin (0 + 1)) : j.val = 0 := by have h := j.isLt; omega
  have hh : H = fun j : Fin (0 + 1) => P.history j.val := by
    funext j
    change X.history j.val = P.history j.val
    rw [hj j]
    rfl
  have hk : K = fun j : Fin (0 + 1) => Q.history j.val := by
    funext j
    change Y.history j.val = Q.history j.val
    rw [hj j]
    rfl
  have hx : X.source 0 = P.source 0 := rfl
  have hy : Y.source 0 = Q.source 0 := rfl
  have hg : X.paired 0 = P.toPrimitive.paired 0 := rfl
  have hg' : Y.paired 0 = Q.toPrimitive.paired 0 := rfl
  have hzK : KernelChart.z K = 0 := by rw [hk]; exact hQ₀
  have hlen := (renormalizedVertexBBF_residual_degree v.2.1.1.property v.2.1.2.val).1
  rcases hm : v.2.2.2.2 with k | k
  · have hk₀ : k = 0 := by
      apply Fin.ext
      have h := k.isLt
      simp only [Fin.val_zero]
      omega
    subst k
    have hzero := v.cutoffMass_ordinaryBirthInitialChild_eq_zero P.toPrimitive Q.toPrimitive
      hP₀ hQ₀ c.datum.mask l x 0 hm hc F τ keep
    change A.cutoffMass F w = 0 at hzero
    rw [hzero, mul_zero]
    exact bot_le
  · rcases k with k | ⟨i, k⟩
    · exact (by have h := k.isLt; omega : False).elim
    · have he := v.cutoffMass_ordinaryInitialUnary_covariance_eq (D := D) H K hzK (X.source 0) (Y.source 0)
        c.datum.mask (X.paired 0).value (Y.paired 0).value l x hc (.inr (i, k)) hm
        (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0) F w
      change A.cutoffMass F w = ‖W‖ₑ *
        (if c.datum.mask 0 p.legs then (Y.addressRemainder 0 p).cutoffMass F w else 0) at he
      rw [he]
      simp only [Sum.isRight_inr, ite_true]
      by_cases hmask : c.datum.mask 0 p.legs
      · simp only [hmask, ite_true, ← mul_assoc]
        apply mul_le_mul_left
        have hnormP : ‖1 + (P.history 0).2‖ ≤ 1 := by simp [hP₀]
        have hnormQ : ‖1 + (Q.history 0).2‖ ≤ 1 := by simp [hQ₀]
        have h := v.weighted_wickFactor_unaryCovariance_le_of_budget P Q 0 (U := 1) (activity := d)
          hκ hb hP hQ hPQ
          (by simp [hP₀]) (by simp [hQ₀]) hd hM hΓ le_rfl hnormP hnormQ
          (by simp [hP₀, hQ₀]) c l x hc i k hm
        have hdim (f : ℕ) : -engineeringDimension f 0 = (f : ℝ) / 2 - 2 := by
          simp [engineeringDimension]
        have hfac (f : ℕ) : 0 < (f.factorial : ℝ) := by positivity
        have hreal (f : ℕ) (s : ℝ) (hs : 0 ≤ s) (v : ℝ) :
            ENNReal.ofReal (b ^ f * s ^ ((f : ℝ) / 2 - 2) / f.factorial * v) =
              ENNReal.ofReal (b ^ f * s ^ ((f : ℝ) / 2 - 2)) *
                (f.factorial : ENNReal)⁻¹ * ENNReal.ofReal v := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (hfac f), ENNReal.ofReal_natCast,
            div_eq_mul_inv]
        have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
        dsimp only at h
        simp only [List.length_nil, hdim, hQ₀, add_zero, norm_one, inv_one,
          one_pow, enorm_one, mul_one, one_mul, div_one, Item5PrimitivePrefix.initialUnary_sites] at h
        have hcost : cost = ENNReal.ofReal (b ^ n * (s / 2) ^ ((n : ℝ) / 2 - 2) / n.factorial *
            ((s / 2) ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x)))) :=
          (hreal n (s / 2) (by positivity) _).symm
        have hW : W = v.wickFactor (D := D) (j := 0) (fun j => P.history j.val) (fun j => Q.history j.val)
            (P.source 0) (Q.source 0) c.datum.mask (P.toPrimitive.paired 0).value
            (Q.toPrimitive.paired 0).value l x := by unfold W; rw [hh, hk, hx, hy, hg, hg']
        have hsites : wickSpatialSites s (Fin.append p.positions (anchor ∘ p.word.get)) =
            wickSpatialSites s p.positions := by
          have hsites' (e : SourceWord) (he : e = []) :
              wickSpatialSites s (Fin.append p.positions (anchor ∘ e.get)) =
                wickSpatialSites s p.positions := by
            subst e
            exact Item5PrimitivePrefix.initialUnary_sites s p.positions _
          exact hsites' p.word (by simp [p, Item5CenteredAddress.childSlot, subword])
        have h' : cost * ‖W‖ₑ ≤
            ENNReal.ofReal d * item5PositiveUnaryColumnWeight c 0 1 b cΓ *
              ENNReal.ofReal (b ^ (c.1 + 2) * s ^ (((c.1 + 2 : ℕ) : ℝ) / 2 - 2) /
                (c.1 + 2).factorial * (s ^ jetWordOrder p.legs *
                  Real.exp (κ * wickSpatialLength
                    (wickSpatialSites s (Fin.append p.positions (anchor ∘ p.word.get)))))) := by
          rw [hcost, hW]
          exact h
        rw [hsites, hreal _ s hs] at h'
        simpa only [mul_assoc] using h'
      · simp [hmask]

private theorem initialUnaryBirth_marks_le
    {q n : ℕ} {a : GaussianOccurrenceFamily (Fin 1) (q + q + n)}
    (h : ChannelIx a) (row : Item5WickMark h → ENNReal) (C : ENNReal)
    (hrow : ∀ v, row v ≤ if v.isRight then C else 0) :
    (∑ v, row v) ≤ (q : ENNReal) ^ 2 * C := by
  have hlen := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  refine (Finset.sum_le_sum fun v _ => hrow v).trans_eq ?_
  change (∑ v : Fin 1 ⊕
    (Fin h.1.val.toList.length ⊕
      (Fin (q - h.1.val.toList.length) × Fin (q - h.1.val.toList.length))),
    if v.isRight then C else 0) = _
  rw [Fintype.sum_sum_type]
  simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false, Finset.sum_const_zero,
    zero_add, Sum.isRight_inr, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hlen, Nat.sub_zero, zero_add,
    nsmul_eq_mul, Nat.cast_mul, pow_two]

/-- The original ordinary unary birth at shell zero is bounded by the
new initial address mass times the one-entry relative activity. The
two entry indices are paid from the contracted degree reserve. -/
theorem ordinaryWickMarkMass_unary_initialBirth_le_of_shell
    {D : KernelChart} (P Q : Item5PrescribedExpansion D)
    (hP₀ : (P.history 0).2 = 0) (hQ₀ : (Q.history 0).2 = 0)
    {κ b c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hP : D.item5ShellControl 0 (P.oldPair 0) κ c₁ cΓ M)
    (hQ : D.item5ShellControl 0 (Q.oldPair 0) κ c₁ cΓ M)
    (hPQ : P.RelativePairing Q 0 κ c₁ cΓ M d)
    (hreserve : 1 / Real.sqrt 2 + Real.sqrt (4 * cΓ) / b ≤ 4 / 5)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
    let s := infraredScale D.shell 0
    X.ordinaryWickMarkMass Y F 0 true κ b τ keep ≤
      ENNReal.ofReal d * ENNReal.ofReal (16 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        Item5OrdinaryRow.mass (fun r => (Y.addressRemainder 0 r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s := by
  intro X Y s
  let w := Item5AddressFamily.allSegmentsWeight D τ keep
  let A (r : Item5OrdinaryRow) := (Y.addressRemainder 0 r.slot).cutoffMass F w
  let α := 1 / Real.sqrt 2
  let lam := Real.sqrt (4 * cΓ) / b
  let IW (c : JetKernelOneStepCanonicalSelfIndex) :=
    ENNReal.ofReal (b ^ (c.1 + 2) * s ^ (((c.1 + 2 : ℕ) : ℝ) / 2 - 2)) *
      ((c.1 + 2).factorial : ENNReal)⁻¹
  let J (c : JetKernelOneStepCanonicalSelfIndex) :=
    IW c * ∑' l : Fin (c.1 + 2) → JetLeg,
      if c.datum.mask 0 (l ∘ Fin.cast (c.datum.length 0)) then
        Item5OrdinaryRow.slice A κ s (n := c.1 + 1) l else 0
  let W (c : JetKernelOneStepCanonicalSelfIndex) := item5PositiveUnaryColumnWeight c 0 1 b (4 * cΓ)
  have hW (c : JetKernelOneStepCanonicalSelfIndex) :
      W c = ENNReal.ofReal (4 * α ^ (c.1 - c.2.1.val) * lam ^ (c.2.1.val + 2)) := by
    simp [W, item5PositiveUnaryColumnWeight, α, lam]
  have hcount : (∑' c, W c * J c) ≤
      ENNReal.ofReal (16 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        Item5OrdinaryRow.mass A κ b s s := by
    have hcoef : 4 * jetKernelOneStepSelfConstant * lam ^ 2 =
        16 * jetKernelOneStepSelfConstant * cΓ / b ^ 2 := by
      unfold lam
      rw [div_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [← hcoef]
    have h := Item5OrdinaryRow.tsum_unary_colorSlice_le A κ b s α lam
      (by unfold α; positivity) (by unfold lam; positivity) hreserve
    refine le_trans ?_ h
    apply le_of_eq
    apply tsum_congr
    intro c
    rw [hW, ← mul_assoc]
    rfl
  refine (X.ordinaryWickMarkMass_unary_le_completeMarkedPlacement Y F 0 κ b τ keep).trans ?_
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hcount (ENNReal.ofReal d))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro c
  let a := c.datum
  let n := a.external
  let q := a.pairs
  let pin : Fin n := ⟨0, lt_of_lt_of_le (by norm_num : 0 < 2) a.nonconstant⟩
  let Z := {z : Fin (q + q + n) → JetLeg × Pt // (z (Fin.natAdd (q + q) pin)).2 = 0}
  let k := (Fin.castOrderIso (a.length 0).symm).toEquiv.trans (item5UnarySlots a.family)
  let f (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ k
    let x := Prod.snd ∘ z.val ∘ k
    if a.mask 0 (l ∘ Fin.cast (a.length 0)) then
      ENNReal.ofReal (s ^ jetWordOrder l * Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
        (Y.addressRemainder 0 ⟨[], c.1 + 2, l, x⟩).cutoffMass F w else 0
  have hpositions : (∑' z : Z, f z) = ∑' l : Fin (c.1 + 2) → JetLeg,
      if a.mask 0 (l ∘ Fin.cast (a.length 0)) then Item5OrdinaryRow.slice A κ s (n := c.1 + 1) l else 0 :=
    Y.initialUnary_positions F κ s τ keep a.family (a.length 0) pin (fun l => a.mask 0 (l ∘ Fin.cast (a.length 0)))
  let r (h : ChannelIx a.family) (mark : Item5WickMark h) (z : Z) :=
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let v : Item5CenteredAddress a.family [] :=
      ⟨fun i => i.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, mark⟩
    ENNReal.ofReal (b ^ n * infraredScale D.shell 1 ^ ((n : ℝ) / 2 - 2)) * (n.factorial : ENNReal)⁻¹ *
      ENNReal.ofReal (infraredScale D.shell 1 ^ jetWordOrder l *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x))) *
      (v.addressChildren (D := D) (fun i : Fin 1 => X.history i.val) (fun i : Fin 1 => Y.history i.val)
        (X.source 0) (Y.source 0) a.mask (X.paired 0).value (Y.paired 0).value l x
        (X.addressRemainder 0) (Y.addressRemainder 0) (X.addressRemainderChange Y 0)).cutoffMass F w
  let C := ENNReal.ofReal d * item5PositiveUnaryColumnWeight c 0 1 b cΓ * IW c
  have hpoint (h : ChannelIx a.family) (mark : Item5WickMark h) (z : Z) :
      r h mark z ≤ if mark.isRight then C * f z else 0 := by
    let l := Prod.fst ∘ z.val ∘ Fin.natAdd (q + q)
    let x := Prod.snd ∘ z.val ∘ Fin.natAdd (q + q)
    let v : Item5CenteredAddress a.family [] :=
      ⟨fun i => i.elim0, h, z.val ∘ Fin.castAdd n, fun _ _ => .regular, mark⟩
    let p := v.childSlot l x 0
    let L := Prod.fst ∘ z.val ∘ k
    let P' := Prod.snd ∘ z.val ∘ k
    have hz : jetKernelOneStepOccurrences v.2.2.1 l x = z.val := by
      funext i
      refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
      · rw [jetKernelOneStepOccurrences, Fin.append_left]
        rfl
      · rw [jetKernelOneStepOccurrences, Fin.append_right]
        rfl
    have he (i : Fin (a.family.words 0).length) :
        k (Fin.cast (a.length 0) i) = (a.family.words 0).get i := by
      change item5UnarySlots a.family (Fin.cast (a.length 0).symm (Fin.cast (a.length 0) i)) = _
      rw [Fin.cast_cast, Fin.cast_eq_self]
      rfl
    have hl : p.legs = L ∘ Fin.cast (a.length 0) := by
      change (fun i => (jetKernelOneStepOccurrences v.2.2.1 l x ((a.family.words 0).get i)).1) = _
      rw [hz]
      funext i
      exact congrArg (fun t => (z.val t).1) (he i).symm
    have hp : p.positions = P' ∘ Fin.cast (a.length 0) := by
      change (fun i => (jetKernelOneStepOccurrences v.2.2.1 l x ((a.family.words 0).get i)).2) = _
      rw [hz]
      funext i
      exact congrArg (fun t => (z.val t).2) (he i).symm
    have hslt : p = ⟨[], c.1 + 2, L, P'⟩ := by
      have h' : p = ⟨[], (a.family.words 0).length, L ∘ Fin.cast (a.length 0),
          P' ∘ Fin.cast (a.length 0)⟩ :=
        congrArg₂ (Item5RemainderSlot.mk [] (a.family.words 0).length) hl hp
      rw [h', unarySlot_cast (a.length 0)]
      congr 1
    have hJ := congrArg (fun r : Item5RemainderSlot => jetWordOrder r.legs) hslt
    have hsites := congrArg (fun r : Item5RemainderSlot => wickSpatialSites s r.positions) hslt
    have hA := congrArg (fun r => (Y.addressRemainder 0 r).cutoffMass F w) hslt
    have hh := initialUnaryBirth_label_le P Q hP₀ hQ₀ hκ hb hΓ hM hd hP hQ hPQ c v l x rfl F τ keep
    dsimp only at hh
    have hscale : infraredScale D.shell 1 = s / 2 := infraredScale_succ D.shell 0
    unfold r
    rw [hscale]
    refine hh.trans_eq ?_
    change (if mark.isRight then _ * (IW c * (if a.mask 0 p.legs then
      ENNReal.ofReal (s ^ jetWordOrder p.legs * Real.exp (κ * wickSpatialLength (wickSpatialSites s p.positions))) *
        (Y.addressRemainder 0 p).cutoffMass F w else 0)) else 0) = _
    have hchild :
        (if a.mask 0 p.legs then
          ENNReal.ofReal (s ^ jetWordOrder p.legs * Real.exp (κ * wickSpatialLength (wickSpatialSites s p.positions))) *
            (Y.addressRemainder 0 p).cutoffMass F w else 0) = f z := by
      unfold f
      exact if_congr (iff_of_eq (congrArg (a.mask 0) hl))
        (by rw [hJ, hsites, hA]; rfl) rfl
    exact if_congr Iff.rfl (by rw [hchild]; unfold C; ac_rfl) rfl
  have hsel : Item5CenteredState.selection D 0 ([] : SourceWord) = {.regular} := by
    simp [Item5CenteredState.selection]
  have hpi : Finset.univ.pi (fun _ : Fin 1 => ({.regular} : Finset Item5InputComponent)) =
      {fun _ _ => Item5InputComponent.regular} := by
    ext c
    simp only [Finset.mem_pi, Finset.mem_singleton]
    exact ⟨fun hc => funext fun i => funext fun hi => hc i hi,
      fun he i hi => congrFun (congrFun he i) hi⟩
  have hch := (Fintype.card_le_one_iff_subsingleton.mpr (unaryChannel_subsingleton a.family))
  calc
    _ = ∑ h : ChannelIx a.family, ∑ mark : Item5WickMark h, ∑' z : Z, r h mark z := by
      simp only [hsel, hpi, Finset.sum_singleton, r, mul_assoc]
      rfl
    _ ≤ ∑ _h : ChannelIx a.family, (q : ENNReal) ^ 2 * (C * ∑' z : Z, f z) := by
      apply Finset.sum_le_sum
      intro h _
      rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      refine (ENNReal.tsum_le_tsum fun z => initialUnaryBirth_marks_le h (fun v => r h v z)
        (C * f z) (fun v => hpoint h v z)).trans_eq ?_
      change (∑' z : Z, (q : ENNReal) ^ 2 * (C * f z)) = _
      simp only [ENNReal.tsum_mul_left]
    _ ≤ (q : ENNReal) ^ 2 * (C * ∑' z : Z, f z) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simpa only [one_mul] using mul_le_mul_left
        (Nat.cast_le_one.mpr hch : (Fintype.card (ChannelIx a.family) : ENNReal) ≤ 1)
        ((q : ENNReal) ^ 2 * (C * ∑' z : Z, f z))
    _ ≤ ENNReal.ofReal d * (W c * J c) := by
      rw [hpositions]
      have he : (q : ENNReal) ^ 2 * (C * ∑' l : Fin (c.1 + 2) → JetLeg,
          if a.mask 0 (l ∘ Fin.cast (a.length 0)) then Item5OrdinaryRow.slice A κ s (n := c.1 + 1) l else 0) =
          ENNReal.ofReal d * (((q : ENNReal) ^ 2 * item5PositiveUnaryColumnWeight c 0 1 b cΓ) * J c) := by
        unfold C J
        ac_rfl
      rw [he]
      exact mul_le_mul_right (mul_le_mul_left (unaryCofactor_countedWeight_le c 0 1 hb) (J c)) _

/-- The joined endpoint budgets pay the full shell-zero unary birth
on the common cutoff, retaining a required interaction activity. -/
theorem ordinaryWickMarkMass_unary_initialBirth_le_of_admissible
    {D : KernelChart} (P Q : Item5PrescribedExpansion D) (J : ℕ)
    (F : Item5Cutoff) (tags : Set (Option ℕ))
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q aIn : ℝ} {a : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hwide : κ + 12 * τ ≤ κWide)
    (hb : 0 < b) (hbb : b ≤ bWide) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hδ₁ : δ ≤ 1) (hq : 0 ≤ q)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hQ : Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hPQ : P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J)
    (hTags : Q.OrdinaryEndpointBudget κWide bWide J tags q) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive 0
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive 1
    let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ u ∈ ts, u ∈ tags
    ∀ tag : Bool, X.ordinaryWickMarkMass Y F 0 true κ b τ (keep tag) ≤
      ENNReal.ofReal ((16 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        (if tag then q else 1) * a 0) := by
  intro X Y keep tag
  let s := infraredScale D.shell 0
  let u := if tag then q else 1
  let C := 16 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  have hu : 0 ≤ u := by cases tag <;> simp [u, hq]
  have hC : 0 ≤ C := div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) hΓ.le) (sq_nonneg _)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hw : κ ≤ κWide := by linarith
  obtain ⟨ha, _, _, hrel⟩ := hPQ.2.2.2 0 (Nat.zero_le J)
  have hroot : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hret : 1 / Real.sqrt 2 ≤ (3 / 4 : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hroot])
  have hreserve : 1 / Real.sqrt 2 + Real.sqrt (4 * cΓ) / b ≤ 4 / 5 := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num, mul_div_assoc]
    linarith only [hret, hdegree]
  have h := ordinaryWickMarkMass_unary_initialBirth_le_of_shell P Q hP.1 hQ.1 hκ hb hΓ hM ha
    (KernelChart.item5ShellControl_initial_lowerRate hκ hw (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2)
    (KernelChart.item5ShellControl_initial_lowerRate hκ hw (hQ.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2)
    (hrel.lowerRate hw) hreserve F τ (keep tag)
  have hY := Y.addressRemainder_zero_ordinary_mass_le F (b := b) (keep tag) hτ hwide
  have hp : Item5OrdinaryRow.mass (fun r => (Y.addressRemainder 0 r.slot).cutoffMass F
      (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b s s ≤ ENNReal.ofReal u := by
    refine hY.trans ?_
    by_cases hk : keep tag [none]
    · rw [ite_eq_left hk]
      have hn := joinedEndpoint_le_of_degree Q.ordinary hb.le hbb hs (κ := κWide)
      refine hn.trans ?_
      cases tag
      · exact hQ.2.1.trans (ENNReal.ofReal_le_ofReal hδ₁)
      · obtain ⟨k, hk, ht⟩ := hk rfl
        exact hTags.1 (List.mem_singleton.mp hk ▸ ht)
    · rw [ite_eq_right hk]
      exact bot_le
  refine h.trans ((mul_le_mul_right hp (ENNReal.ofReal (a 0) * ENNReal.ofReal C)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (mul_nonneg ha hC)]
  congr 1
  change a 0 * C * u = C * u * a 0
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
