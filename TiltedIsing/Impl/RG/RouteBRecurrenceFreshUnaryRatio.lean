-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshBranchCover

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffMap
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCutoffEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumnFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCoordinates
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryForward
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitCoordinates
import all TiltedIsing.Impl.RG.RouteBFieldGrouped
import all TiltedIsing.Impl.RG.RouteBRecurrenceUnary
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioDegreeReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnaryRatioCutoffFibre
import Mathlib.Tactic

/-! # Ordered source tests on the fresh unary ratio columns -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5PrimitivePrefix
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The ratio column and its image carry the same ordered source
edges when the parent anchor is restored. -/
theorem packet9_unaryRatioCutoffMap_sourceTest_eq
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (u : Pt)
    (c : Item5PositiveUnaryExteriorIndex m (X.addressRemainder j))
    (a : Σ r : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j true (r.atAnchor 0)).Ix)
    (h : X.unaryRatioCutoffMap Y j m c = some a) :
    packet9RelativeSourceTest A u a.1 = packet9RelativeSourceTest A u c.1.predecessor.1 := by
  let R := X.addressRemainder j
  let col (v : Σ k : Item5PositiveUnaryLabel m, (R (k.predecessor.atAnchor 0)).Ix) := v.1.column v.2
  cases hc : Function.partialInv col c with
  | none =>
    change (Option.bind (Function.partialInv col c) _) = some a at h
    rw [hc] at h
    cases h
  | some v =>
    have hcol : col v = c := (Item5PositiveUnaryLabel.column_injective.isPartialInv v c).mp hc
    subst c
    obtain ⟨k, i⟩ := v
    by_cases hn : Nonempty (ChannelIx k.color.datum.family)
    · rw [X.unaryRatioCutoffMap_column Y j k hn.some i] at h
      have ha := Option.some.inj h
      subst a
      unfold packet9RelativeSourceTest col unaryRatioOriginal Item5PositiveUnaryLabel.column
        Item5PositiveUnaryColumnIndex.predecessor Item5PositiveUnaryLabel.predecessor
        Item5RelativeSourceSlot.unaryInput item5TranslateSourcePlacement
      rfl
    · change (Option.bind (Function.partialInv col (col ⟨k, i⟩)) _) = some a at h
      rw [Function.partialInv_left (f := col) Item5PositiveUnaryLabel.column_injective] at h
      simp only [Option.bind_some, dite_eq_right hn, reduceCtorEq] at h

/-- The fresh unary child rows use the forward ratio columns with
their original tests and the geometric allowance in field degree. -/
theorem packet9_testedFreshUnaryChildRows_le_forward
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (κ b τ : ℝ) :
    let P := X.replaceBefore Y j
    let Q := X.replaceBefore Y (j + 1)
    let U := P.sourceWickAddresses Q j true
    let s := infraredScale D.shell j
    let T := D.item5PositiveAddressTransport
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let H : Hist j := fun i => P.history i.val
    let ζ := 1 + (P.history j).2
    let ξ := 1 + (Q.history j).2
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (∑' (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
      if P.sourceWickMarkKind Q j true (a.1.atAnchor 0) a.2 = .child then
        item5RelativeOccurrenceRow U (T.wick P Q j true m) F w κ b s (s / 2) u a *
          packet9RelativeSourceTest A u a.1
      else 0) ≤
      ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖) *
        (∑' (u : Pt) (v : Item5PositiveUnaryExteriorIndex m (P.addressRemainder j)),
          (v.1.1.datum.external.factorial : ENNReal)⁻¹ *
            (ENNReal.ofReal ((17 / 16 : ℝ) ^ (v.1.1.1 + 2)) *
              Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j)
                (T.remainder P j m) F w κ b s u v.1) *
            packet9RelativeSourceTest A u v.1.predecessor.1) := by
  intro P Q U s T w H ζ ξ hζ hξ hζ'
  let d := ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖)
  let I := Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix
  let C := Item5PositiveUnaryExteriorIndex m (P.addressRemainder j)
  let map : C → Option I := P.unaryRatioCutoffMap Q j m
  let raw := item5RelativeOccurrenceRow U (T.wick P Q j true m) F w κ b s (s / 2)
  let selected (a : I) : Prop := P.sourceWickMarkKind Q j true (a.1.atAnchor 0) a.2 = .child
  let read (u : Pt) (a : I) := if selected a then raw u a * packet9RelativeSourceTest A u a.1 else 0
  let price (u : Pt) (v : C) :=
    (v.1.1.datum.external.factorial : ENNReal)⁻¹ *
      (ENNReal.ofReal ((17 / 16 : ℝ) ^ (v.1.1.1 + 2)) *
        Item5PositiveUnaryColumnIndex.row H (P.source j) (P.paired j)
          (T.remainder P j m) F w κ b s u v.1) *
      packet9RelativeSourceTest A u v.1.predecessor.1
  have hcount (u : Pt) : (∑' a : I, read u a) ≤ d * ∑' v : C, price u v := by
    have he : Env (fun (_ : Pt) v => d * price u v) (∑' v : C, d * price u v) :=
      ⟨fun v => d * price u v, fun _ _ => le_rfl, le_rfl⟩
    have hrow : Env (fun (_ : Pt) => read u) (∑' v : C, d * price u v) := by
      apply Env.of_partialFibres he map
      intro _ a
      by_cases ha : selected a
      · have he := X.sourceWickUnary_ratio_row_le_exterior_fibre Y j m F w κ b s (s / 2) u a
        change (if selected a then raw u a else 0) ≤
          ∑' v : {v // map v = some a}, (map v.val).elim 0 (raw u) at he
        rw [ite_eq_left ha] at he
        rw [show read u a = raw u a * packet9RelativeSourceTest A u a.1 from ite_eq_left ha]
        refine (mul_le_mul' he le_rfl).trans ?_
        rw [← ENNReal.tsum_mul_right]
        refine ENNReal.tsum_le_tsum fun v => ?_
        rw [packet9_unaryRatioCutoffMap_sourceTest_eq P Q j A u v.val a v.property]
        have hf := X.unaryRatioExterior_le_forward Y j m F w κ b s hζ hξ hζ' u v.val
        change _ ≤ d * _ at hf
        exact (mul_le_mul_left hf _).trans_eq (by unfold price; ac_rfl)
      · rw [show read u a = 0 from ite_eq_right ha]
        exact zero_le
    rw [← ENNReal.tsum_mul_left]
    exact hrow.tsum_le u
  exact (ENNReal.tsum_le_tsum hcount).trans_eq ENNReal.tsum_mul_left

/-- The forward degree reserve can be summed with the ordered tests
inside the predecessor coefficients at each absolute anchor. -/
theorem packet9_testedFreshUnaryForward_le_predecessor
    {D : KernelChart} {m j : ℕ} (H : Hist j)
    (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) {g : JetKernelOneStepPairingData D.p}
    {κ b s c₁ cΓ a : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ (‖1 + KernelChart.z H‖ * cΓ))
    (hκ : 0 ≤ κ) (hb : 0 < b) (hζ : 1 + KernelChart.z H ≠ 0) (ha : 0 < a)
    (hreserve : a * (1 / Real.sqrt (2 * ‖1 + KernelChart.z H‖) + Real.sqrt cΓ / b) ≤ 4 / 5)
    (R : Item5RemainderSlot → Item5AddressFamily)
    (pull : ∀ (u : Pt) (r : Item5RelativeSourceSlot m), (R (r.atAnchor 0)).Ix ≃ (R (r.atAnchor u)).Ix)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) :
    (∑' (u : Pt) (v : Item5PositiveUnaryExteriorIndex m R),
      (v.1.1.datum.external.factorial : ENNReal)⁻¹ *
        (ENNReal.ofReal (a ^ (v.1.1.1 + 2)) *
          Item5PositiveUnaryColumnIndex.row H Γ g pull F w κ b s u v.1) *
        packet9RelativeSourceTest A u v.1.predecessor.1) ≤
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
      (4 * jetKernelOneStepSelfConstant * cΓ / (b / a) ^ 2)) *
      (∑' (u : Pt) (z : Σ r : Item5RelativeSourceSlot m, (R (r.atAnchor 0)).Ix),
        item5RelativeOccurrenceRow R pull F w κ b s s u z *
          packet9RelativeSourceTest A u z.1) := by
  let ζ := 1 + KernelChart.z H
  let ζ' := ζ / (a : ℂ) ^ 2
  let b' := b / a
  let d := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) *
    (4 * jetKernelOneStepSelfConstant * cΓ / b' ^ 2))
  let I := Σ r : Item5RelativeSourceSlot m, (R (r.atAnchor 0)).Ix
  let C := Item5PositiveUnaryExteriorIndex m R
  let input (u : Pt) (z : I) :=
    item5RelativeOccurrenceRow R pull F w κ b s s u z * packet9RelativeSourceTest A u z.1
  let forward (u : Pt) (v : Item5PositiveUnaryColumnIndex m R) :=
    ENNReal.ofReal (a ^ (v.1.1 + 2)) *
      (Item5PositiveUnaryColumnIndex.row H Γ g pull F w κ b s u v *
        packet9RelativeSourceTest A u v.predecessor.1)
  have hΓ : 0 < cΓ := pos_of_mul_pos_right S.gram_pos (norm_nonneg _)
  have hnorm : ‖ζ'‖ = ‖ζ‖ / a ^ 2 := by
    dsimp only [ζ']
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hroot : Real.sqrt (2 * ‖ζ'‖) = Real.sqrt (2 * ‖ζ‖) / a := by
    rw [hnorm, ← mul_div_assoc, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
  have hres : 1 / Real.sqrt (2 * ‖ζ'‖) + Real.sqrt cΓ / b' ≤ 4 / 5 := by
    refine le_trans ?_ hreserve
    refine le_of_eq ?_
    rw [hroot, show b' = b / a from rfl, div_div_eq_mul_div, div_div_eq_mul_div]
    ring
  have hcount (u : Pt) : (∑' v : C,
      (v.1.1.datum.external.factorial : ENNReal)⁻¹ * forward u v.1) ≤
      d * ∑' z : I, input u z := by
    have hI : Env (fun (_ : Pt) => input u) (∑' z : I, input u z) :=
      ⟨input u, fun _ _ => le_rfl, le_rfl⟩
    have hW : Env (fun (_ : Pt) => forward u) (d * ∑' z : I, input u z) := by
      apply item5_positiveUnaryColumn_env_of_le hI ζ' (div_pos hb ha) hΓ.le hres
      intro _ o
      have h := Item5PositiveUnaryColumnIndex.row_le H Γ S hκ hb hζ pull F w u o
      have h' := mul_le_mul_left h (packet9RelativeSourceTest A u o.predecessor.1)
      have hweight := item5_unaryRatio_columnWeight_eq o.1 (m + 1) ζ b cΓ ha
      by_cases hm : o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0))
      · rw [ite_eq_left hm, hweight]
        exact (mul_le_mul_right (by
          simpa only [ite_eq_left hm, input, mul_assoc, Item5PositiveUnaryColumnIndex.predecessor] using h') _).trans_eq
            (by rw [mul_assoc])
      · simpa only [ite_eq_right hm, zero_mul, mul_zero, forward] using
          mul_le_mul_right h' (ENNReal.ofReal (a ^ (o.1.1 + 2)))
    exact (item5_positiveUnaryExterior_env hW).tsum_le u
  refine le_trans ?_ ((ENNReal.tsum_le_tsum hcount).trans_eq ENNReal.tsum_mul_left)
  refine ENNReal.tsum_le_tsum fun u => ENNReal.tsum_le_tsum fun v => ?_
  exact le_of_eq (by unfold forward; ac_rfl)

/-- With the successor engineering factor, the fresh unary child
costs the same self-contraction constant at the reserved degree unit,
multiplied by the actual primitive divisor variation. -/
theorem packet9_testedFreshUnaryChildRows_le_incoming
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (hY : SourceLaw Y.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) {κ b τ c₁ cΓ : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 < b) :
    let P := X.replaceBefore Y j
    let Q := X.replaceBefore Y (j + 1)
    let U := P.sourceWickAddresses Q j true
    let s := infraredScale D.shell j
    let T := D.item5PositiveAddressTransport
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    let ζ := 1 + (P.history j).2
    let ξ := 1 + (Q.history j).2
    (95 / 96 : ℝ) ≤ ‖ζ‖ → (95 / 96 : ℝ) ≤ ‖ξ‖ → ‖ζ‖ ≤ 97 / 96 →
    (17 / 16 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b) ≤ 4 / 5 →
    JetKernelTreeShellControl (P.paired j) κ s c₁ (‖ζ‖ * cΓ) →
    ENNReal.ofReal ((s / 2) ^ (2 - ((m + 1 : ℕ) : ℝ))) *
      (∑' (u : Pt) (a : Σ r : Item5RelativeSourceSlot m, (U (r.atAnchor 0)).Ix),
        if P.sourceWickMarkKind Q j true (a.1.atAnchor 0) a.2 = .child then
          item5RelativeOccurrenceRow U (T.wick P Q j true m) F w κ b s (s / 2) u a *
            packet9RelativeSourceTest A u a.1 else 0) ≤
      ENNReal.ofReal (18 * ‖(Q.history j).2 - (P.history j).2‖ *
          (jetKernelOneStepSelfConstant * cΓ / (b / (17 / 16)) ^ 2)) *
        packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
          (P.addressRemainder j)) A κ b s := by
  intro P Q U s T w ζ ξ hζ hξ hζ' hreserve S
  let H : Hist j := fun i => P.history i.val
  let d := 18 * ‖(Q.history j).2 - (P.history j).2‖
  let a : ℝ := 17 / 16
  let p : ℝ := 2 - ((m + 1 : ℕ) : ℝ)
  let K := jetKernelOneStepSelfConstant * cΓ / (b / a) ^ 2
  have hs : 0 < s := S.scale_pos
  have ha : 0 < a := by norm_num [a]
  have hz : 1 + KernelChart.z H ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 95 / 96).trans_le hζ)
  have hΓ : 0 ≤ cΓ := (pos_of_mul_pos_right S.gram_pos (norm_nonneg _)).le
  have hK : 0 ≤ K := by unfold K; positivity [jetKernelOneStepSelfConstant_nonneg]
  have hrows := packet9_testedFreshUnaryChildRows_le_forward X Y j A F κ b τ hζ hξ hζ'
  have hforward := packet9_testedFreshUnaryForward_le_predecessor H (P.source j) S hκ hb hz ha hreserve
    (P.addressRemainder j) (T.remainder P j m) A F w
  have hinput := testedRelativeOccurrenceSum_eq_cutoff (D := D) (P.addressRemainder j)
    (T.remainder P j m) A F τ (κ := κ) hs hb.le (by
      intro e n l x hn
      rw [List.ofFn_succ]
      exact P.addressRemainder_positive_cutoffMass_eq_zero_of_odd hY j _ _ n l x hn F w)
  refine (mul_le_mul' le_rfl (hrows.trans (mul_le_mul' le_rfl hforward))).trans_eq ?_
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
  have hd : 0 ≤ d := by unfold d; positivity
  let B := packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
    (P.addressRemainder j)) A κ b s
  rw [show 4 * jetKernelOneStepSelfConstant * cΓ / (b / a) ^ 2 = 4 * K by
    unfold K
    ring]
  change ENNReal.ofReal ((s / 2) ^ p) *
    (ENNReal.ofReal d * (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (m + 1) * (4 * K)) *
      (ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) - 2)) * B))) = ENNReal.ofReal (d * K) * B
  suffices ENNReal.ofReal ((s / 2) ^ p) *
      (ENNReal.ofReal d * (ENNReal.ofReal (((2 : ℝ)⁻¹) ^ (m + 1) * (4 * K)) *
        ENNReal.ofReal (s ^ (((m + 1 : ℕ) : ℝ) - 2)))) = ENNReal.ofReal (d * K) by
    simpa only [mul_assoc] using congrArg (· * B) this
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hd,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  calc
    _ = ((s / 2) ^ p * ((2 : ℝ)⁻¹) ^ (m + 1) * s ^ (((m + 1 : ℕ) : ℝ) - 2)) * (d * (4 * K)) := by ring
    _ = _ := by rw [hpow]; ring

end TiltedIsing.Impl.RG.Weak51
end
