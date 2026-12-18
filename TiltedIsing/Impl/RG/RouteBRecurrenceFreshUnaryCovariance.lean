-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshUnaryRatio
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceGeometry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryForward
import all TiltedIsing.Impl.RG.RouteBFieldGrouped
import all TiltedIsing.Impl.RG.RouteBRecurrenceUnary
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryCovarianceAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CovarianceBirthBudget
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceAdmissible
import Mathlib.Tactic

/-! # Tested finite-cutoff unary cofactor rows -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5PrimitivePrefix Item5PrescribedExpansion
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- Keep the ordered tests on the same source tuple through the original
cofactor fibre and the new-side predecessor sum. -/
theorem packet9_testedUnaryCovarianceRows_le_predecessor
    {D : KernelChart} {m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (Test : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (hr : 1 / Real.sqrt (2 * ‖1 + (Y.history j).2‖) +
      Real.sqrt (4 * (U * cΓ / ‖1 + (Y.history j).2‖)) / b ≤ 4 / 5) :
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let R := Q.addressRemainder j
    let A := P.sourceWickAddresses Q j true
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let ζ := 1 + (Y.history j).2
    let c := U * cΓ / ‖ζ‖
    (∑' (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
      if P.sourceWickMarkKind Q j true (v.1.atAnchor 0) v.2 = .child then 0
      else item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2) u v *
        packet9RelativeSourceTest Test u v.1) ≤
      ENNReal.ofReal activity * ENNReal.ofReal
        ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * (4 * c) / b ^ 2)) *
      (∑' (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (R (r.atAnchor 0)).Ix),
        item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s u v *
          packet9RelativeSourceTest Test u v.1) := by
  intro P Q R A T s ζ c
  let child (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (R (r.atAnchor 0)).Ix) :=
    item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s u v *
      packet9RelativeSourceTest Test u v.1
  let raw := item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2)
  let fee := ENNReal.ofReal activity *
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * (4 * c) / b ^ 2))
  refine (ENNReal.tsum_le_tsum fun u => ?_).trans_eq ENNReal.tsum_mul_left
  let cap := ∑' v, child u v
  have h : Env (fun (_ : Pt) => child u) cap := ⟨child u, fun _ _ => le_rfl, le_rfl⟩
  let B := Item5UnaryCofactorProbeLabel D m
  let L := Item5UnaryCofactorExteriorLabel m
  let I := Item5UnaryCofactorRelativeIndex m R
  let J := Item5PrimitivePrefix.UnaryCofactorCutoffColumn P Q j m
  let G := Item5UnaryCofactorProbeLabel.exteriorEquiv D m
  let C (l : L) := (R (l.1.predecessor.atAnchor 0)).Ix
  let B' (k : B) := P.fieldMarksChildIx Q j (P.addressRemainder j) R
    (P.addressRemainderChange Q j) ((k.1.atAnchor 0).exteriorProbe D k.2.1).slot k.2.2.address
  choose E hE using fun k : B =>
    X.exists_unaryCofactor_cutoffColumn_le_of_budget Y j m hκ hb hX hY hXY
      hζX hζY hd hM hΓ hU hUX hUY hact k
  let E₁ : J ≃ Σ k : B, (B' k) :=
    ⟨fun v => ⟨⟨v.1, v.2.1, v.2.2.1⟩, v.2.2.2⟩, fun v => ⟨v.1.1, v.1.2.1, v.1.2.2, v.2⟩,
      fun ⟨_, _, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
  let E₃ : I ≃ Σ l : L, C l :=
    ⟨fun v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩, fun v => ⟨⟨v.1.1, v.2⟩, v.1.2⟩,
      fun ⟨⟨_, _⟩, _, _⟩ => rfl, fun ⟨⟨_, _, _⟩, _⟩ => rfl⟩
  obtain ⟨f₀, hf₀, hfp⟩ := Item5PrimitivePrefix.sigma_recursive_embedding G (B := B') (C := C) E
  let f : I ↪ J := (E₃.toEmbedding.trans f₀).trans E₁.symm.toEmbedding
  let row (v : J) := raw u v.original * packet9RelativeSourceTest Test u v.original.1
  let bound (o : Item5PositiveUnaryColumnIndex m R) :=
    if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
      ENNReal.ofReal activity * item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b c *
        child u o.predecessor else 0
  let out (_ : Pt) (v : Item5UnaryCofactorColumn m R) := bound v.1
  have hc : 0 ≤ c := by unfold c; positivity
  have hen := item5_unaryCofactorExterior_env
    (item5_unaryCofactorColumn_env_of_le (out := out) h ζ hb hc hr (fun _ _ => le_rfl))
  let embed : I ↪ Item5UnaryCofactorExteriorIndex m R :=
    ⟨Item5UnaryCofactorRelativeIndex.exterior, Item5UnaryCofactorRelativeIndex.exterior_injective⟩
  let total := fee * cap
  have H : Env (fun (_ : Pt) v => row (f v)) total := by
    refine (Item5PrescribedExpansion.Env.comp_embedding hen embed).of_le ?_ le_rfl
    let pack : (Σ k : B, C (G k)) ≃ I :=
      (Equiv.sigmaCongr G (fun _ => Equiv.refl _)).trans E₃.symm
    intro _ v
    obtain ⟨⟨k, i⟩, rfl⟩ := pack.surjective v
    have he : E₃ (pack ⟨k, i⟩) = ⟨G k, i⟩ := E₃.apply_symm_apply _
    have hv : f (pack ⟨k, i⟩) = E₁.symm ⟨k, E k (.inr i)⟩ :=
      congrArg E₁.symm ((congrArg f₀ he).trans (hfp k i))
    have hm := hE k u F w (.inr i)
    let o := ((G k).1.column (A := R) i).1
    let mask := o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0))
    let price := ENNReal.ofReal activity * item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b c
    let predecessor := item5RelativeOccurrenceRow R (T.remainder Q j m) F w κ b s s u o.predecessor
    let fac : ENNReal := (o.1.datum.external.factorial : ENNReal)⁻¹
    have hraw : raw u (E₁.symm ⟨k, E k (.inr i)⟩).original ≤
        fac * ((if mask then price else 0) * predecessor) := hm
    have htests :
        packet9RelativeSourceTest Test u (E₁.symm ⟨k, E k (.inr i)⟩).original.1 =
          packet9RelativeSourceTest Test u o.predecessor.1 := by
      unfold packet9RelativeSourceTest o E₁ G UnaryCofactorCutoffColumn.original
        Item5UnaryCofactorProbeLabel.exterior Item5PositiveUnaryColumnIndex.predecessor
        Item5PositiveUnaryLabel.predecessor Item5RelativeSourceSlot.unaryInput
      rfl
    have hm' : row (E₁.symm ⟨k, E k (.inr i)⟩) ≤ fac * bound o := by
      unfold row
      rw [htests]
      refine (mul_le_mul_left hraw _).trans_eq ?_
      let test := packet9RelativeSourceTest Test u o.predecessor.1
      change fac * ((if mask then price else 0) * predecessor) * test =
        fac * (if mask then price * (predecessor * test) else 0)
      split_ifs
      · ac_rfl
      · simp only [zero_mul, mul_zero]
    let t := embed (pack ⟨k, i⟩)
    have ho : t.1.1 = o := rfl
    refine (congrArg row hv).le.trans (hm'.trans_eq ?_)
    change (o.1.datum.external.factorial : ENNReal)⁻¹ * bound o =
      (t.1.1.1.datum.external.factorial : ENNReal)⁻¹ * bound t.1.1
    rw [ho]
  have hJ : Env (fun (_ : Pt) => row) total := H.fiber f (fun _ v =>
    Item5PrimitivePrefix.row_le_recursive_fibre f row v (by
      rcases hf₀ (E₁ v) with ⟨k, i, hv⟩ | ⟨i, hv⟩
      · left
        have hv' := (E₁.symm_apply_apply v).symm.trans (congrArg E₁.symm hv)
        have hzero := hE k u F w (Sum.inl i)
        have of_local {a c : ENNReal} {α : Type} {f : α → ENNReal}
            (hf : a ≤ c * (Sum.elim (fun _ : Unit => 0) f (.inl i))) : a = 0 := by
          have hz : a ≤ 0 := by simpa only [Sum.elim_inl, mul_zero] using hf
          exact le_antisymm hz zero_le
        have hz : raw u (E₁.symm ⟨k, E k (.inl i)⟩).original = 0 := by
          with_reducible exact of_local hzero
        rw [hv']
        unfold row
        exact (congrArg (· * packet9RelativeSourceTest Test u
          (E₁.symm ⟨k, E k (.inl i)⟩).original.1) hz).trans (zero_mul _)
      · right
        refine ⟨E₃.symm i, E₁.injective ?_⟩
        have he : E₁ (f (E₃.symm i)) = f₀ (E₃ (E₃.symm i)) := E₁.apply_symm_apply _
        exact (he.trans (congrArg f₀ (E₃.apply_symm_apply i))).trans hv))
  have hresult := hJ.fiber UnaryCofactorCutoffColumn.original (fun _ a => by
    have hcover := P.sourceWickUnary_covariance_row_le_cutoff_fibre Q j m F w κ b s (s / 2) u a
    let test := packet9RelativeSourceTest Test u a.1
    have he (v : {v : J // v.original = a}) :
        row v.val = raw u v.val.original * test := by
      unfold row test
      rw [v.property]
    change (if P.sourceWickMarkKind Q j true (a.1.atAnchor 0) a.2 = .child then 0 else
      raw u a * test) ≤ ∑' v : {v : J // v.original = a}, row v.val
    simp only [he, ENNReal.tsum_mul_right]
    split_ifs with hc
    · exact zero_le
    · have hf : raw u a ≤ ∑' v : {v : J // v.original = a}, raw u v.val.original := by
        change (if P.sourceWickMarkKind Q j true (a.1.atAnchor 0) a.2 ≠ .child then raw u a else 0) ≤
          ∑' v : {v : J // v.original = a}, raw u v.val.original at hcover
        exact (ite_eq_left hc).symm.le.trans hcover
      exact mul_le_mul_left hf test)
  exact hresult.tsum_le u

/-- Restore the engineering factor at the output of the unary cofactor.
The mass on the right is the new-prefix incoming tested mass. -/
theorem packet9_testedUnaryCovarianceRows_le_incoming
    {D : KernelChart} {m : ℕ} (X Y : Item5PrescribedExpansion D) (j : ℕ) (F : Item5Cutoff)
    (Test : Fin (m + 1) → CoefficientRgEdge → ℂ) (τ : ℝ) (hLaw : SourceLaw Y.toPrimitive.initial)
    {κ b c₁ cΓ M d U activity : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) κ c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) κ c₁ cΓ M)
    (hXY : X.RelativePairing Y j κ c₁ cΓ M d)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ d) (hM : 0 ≤ M) (hΓ : 0 < cΓ) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * d + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (hr : 1 / Real.sqrt (2 * ‖1 + (Y.history j).2‖) +
      Real.sqrt (4 * (U * cΓ / ‖1 + (Y.history j).2‖)) / b ≤ 4 / 5) :
    let P := X.toPrimitive
    let Q := Y.toPrimitive
    let R := Q.addressRemainder j
    let A := P.sourceWickAddresses Q j true
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let ζ := 1 + (Y.history j).2
    let c := U * cΓ / ‖ζ‖
    ENNReal.ofReal ((s / 2) ^ (2 - ((m + 1 : ℕ) : ℝ))) *
      (∑' (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
      if P.sourceWickMarkKind Q j true (v.1.atAnchor 0) v.2 = .child then 0
      else item5RelativeOccurrenceRow A (T.wick P Q j true m) F w κ b s (s / 2) u v *
        packet9RelativeSourceTest Test u v.1) ≤
      ENNReal.ofReal (activity * (jetKernelOneStepSelfConstant * (4 * c) / b ^ 2)) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) R) Test κ b s := by
  intro P Q R A T s w ζ c
  let p : ℝ := 2 - ((m + 1 : ℕ) : ℝ)
  let K := jetKernelOneStepSelfConstant * (4 * c) / b ^ 2
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hK : 0 ≤ K := by unfold K c; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hactivity : 0 ≤ activity :=
    (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have hrows := packet9_testedUnaryCovarianceRows_le_predecessor X Y j F Test w hκ hb hX hY hXY
    hζX hζY hd hM hΓ hU hUX hUY hact hr
  have hinput := testedRelativeOccurrenceSum_eq_cutoff (D := D) R (T.remainder Q j m) Test F τ
    (κ := κ) hs hb.le (by
      intro e n l x hn
      rw [List.ofFn_succ]
      exact Q.addressRemainder_positive_cutoffMass_eq_zero_of_odd hLaw j _ _ n l x hn F w)
  refine (mul_le_mul_right hrows _).trans_eq ?_
  rw [hinput]
  have hpow : (s / 2) ^ p * ((2 : ℝ)⁻¹) ^ (m + 1) * s ^ (((m + 1 : ℕ) : ℝ) - 2) = 1 / 4 := by
    have hp : ((m + 1 : ℕ) : ℝ) - 2 = -p := by unfold p; ring
    rw [hp, Real.div_rpow hs.le (by norm_num), ← Real.rpow_natCast,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ = (s ^ p * s ^ (-p)) * ((2 : ℝ) ^ (-p) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, one_mul,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show -p + -((m + 1 : ℕ) : ℝ) = -2 by unfold p; ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two]
        norm_num
  let B := packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True) R) Test κ b s
  rw [show 4 * jetKernelOneStepSelfConstant * (4 * c) / b ^ 2 = 4 * K by unfold K; ring]
  change ENNReal.ofReal ((s / 2) ^ p) *
    (ENNReal.ofReal activity * ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (m + 1) * (4 * K)) *
      (ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) - 2)) * B)) = ENNReal.ofReal (activity * K) * B
  suffices ENNReal.ofReal ((s / 2) ^ p) *
      (ENNReal.ofReal activity * ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (m + 1) * (4 * K)) *
        ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) - 2))) = ENNReal.ofReal (activity * K) by
    simpa only [mul_assoc] using congrArg (· * B) this
  rw [← ENNReal.ofReal_mul hactivity, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = ((s / 2) ^ p * ((2 : ℝ)⁻¹) ^ (m + 1) * s ^ (((m + 1 : ℕ) : ℝ) - 2)) *
      (activity * (4 * K)) := by ring
    _ = _ := by rw [hpow]; ring

/-- On the chronological pair, the unary cofactor uses the
admissible old-unit covariance prices and the original source tests. -/
theorem packet9_testedFreshUnaryCovarianceRows_le_of_admissible
    {D : KernelChart} (X Y : Item5PrescribedExpansion D) {m : ℕ} (j J : ℕ) (hj : j ≤ J)
    (F : Item5Cutoff) (Test : Fin (m + 1) → CoefficientRgEdge → ℂ) (τ : ℝ)
    {κ κWide b bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ}
    (hκ : 0 ≤ κ) (hκWide : κ ≤ κWide) (hb : 0 < b) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (hsmall : Cz * δ ^ 2 ≤ 1 / 96)
    (hX : X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hXY : X.DifferenceBudget Y κWide bWide ρ c₁ cΓ M η aIn a J) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let A := old.sourceWickAddresses new j true
    let T := D.item5PositiveAddressTransport
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    ENNReal.ofReal (t ^ (2 - ((m + 1 : ℕ) : ℝ))) *
      (∑' (u : Pt) (v : Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix),
        if old.sourceWickMarkKind new j true (v.1.atAnchor 0) v.2 = .child then 0 else
          item5RelativeOccurrenceRow A (T.wick old new j true m) F w κ b s t u v *
            packet9RelativeSourceTest Test u v.1) ≤
      ENNReal.ofReal (((193 / 96) * a j) * (8 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
          (new.addressRemainder j)) Test κ b s := by
  intro old new A T s t w
  let P := X.replaceBefore Y j
  let Q := X.replaceBefore Y (j + 1)
  have hP : P.toPrimitive = old := X.toPrimitive_replaceBefore Y j
  have hQ : Q.toPrimitive = new := X.toPrimitive_replaceBefore Y (j + 1)
  have hPJ : P.history j = X.history j := ite_eq_right (Nat.lt_irrefl j)
  have hQJ : Q.history j = Y.history j := ite_eq_left (Nat.lt_succ_self j)
  have hPX : P.oldPair j = X.oldPair j := ite_eq_right (Nat.lt_irrefl j)
  have hQY : Q.oldPair j = Y.oldPair j := ite_eq_left (Nat.lt_succ_self j)
  obtain ⟨hx, hy, hrel, hζX, hζY, ha, hratio, hprice⟩ :=
    X.covarianceBirth_ratioPrice_le_of_admissible Y hX hY hXY hsmall hj
  have rate (t : ℕ) (g : JetKernelOneStepPairingData D.p)
      (hg : D.item5ShellControl t g κWide c₁ cΓ M) : D.item5ShellControl t g κ c₁ cΓ M := by
    cases t with
    | zero => exact KernelChart.item5ShellControl_initial_lowerRate hκ hκWide hg
    | succ t => exact KernelChart.item5ShellControl_positive_lowerRate t hκ hκWide hg
  have hPcap : D.item5ShellControl j (P.oldPair j) κ c₁ cΓ M := by
    rw [hPX]
    exact rate j _ hx
  have hQcap : D.item5ShellControl j (Q.oldPair j) κ c₁ cΓ M := by
    rw [hQY]
    exact rate j _ hy
  have hPQ : P.RelativePairing Q j κ c₁ cΓ M (a j) := by
    simpa only [RelativePairing, hPX, hQY] using RelativePairing.lowerRate hκWide hrel
  have hr := (ratio_norm_bounds ((hY.2.2.2.2.2.2 j hj).2.1.trans hsmall)).1
  obtain ⟨hc, hreserve⟩ := Item5PrescribedExpansion.cofactor_reserve_of_ratio hb hΓ.le hr hdegree
  have hLaw : SourceLaw Q.toPrimitive.initial := hY.2.2.1
  have hstep := packet9_testedUnaryCovarianceRows_le_incoming P Q j F Test τ hLaw
    (activity := (193 / 96) * a j) hκ hb hPcap hQcap hPQ
    (by rw [hPJ]; exact hζX) (by rw [hQJ]; exact hζY) ha hM hΓ (by norm_num : (1 : ℝ) ≤ 97 / 96)
    (by rw [hPJ]; exact (le_max_left ..).trans hratio)
    (by rw [hQJ]; exact (le_max_right ..).trans hratio)
    (by rw [hPJ, hQJ]; exact hprice) (by rw [hQJ]; exact hreserve)
  dsimp only at hstep
  rw [hP, hQ, hQJ] at hstep
  rw [show t = s / 2 from infraredScale_succ D.shell j]
  refine hstep.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  let c := (97 / 96 : ℝ) * cΓ / ‖1 + (Y.history j).2‖
  change (193 / 96 : ℝ) * a j * (jetKernelOneStepSelfConstant * (4 * c) / b ^ 2) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hc jetKernelOneStepSelfConstant_nonneg]

end TiltedIsing.Impl.RG.Weak51
end
