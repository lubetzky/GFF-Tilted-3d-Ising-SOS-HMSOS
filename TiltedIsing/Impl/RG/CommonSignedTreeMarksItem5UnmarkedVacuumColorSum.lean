-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumNormalization
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedArity

import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # The complete vacuum color and history count on the original cutoff -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The actual local and recursive input of an unmarked vacuum child
in source-pinned coordinates. -/
@[expose] noncomputable def unmarkedVacuumChildMass {D : KernelChart} {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
    (u : Pt) (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (F : Item5Cutoff) (i : Fin (r + 1)) : ENNReal :=
  let H : Hist j := fun t => X.history t.val
  let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
  let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
  ‖(Item5CenteredState.localState D).childPart H (X.source j)
      S.word (c i) d.family d.mask i p.1 (.inr ())‖ₑ +
    if c i = .regular ∧ d.mask i S.legs then
      ‖(1 + KernelChart.z H)⁻¹ ^ (S.degree / 2)‖ₑ *
        (X.addressRemainder j S).cutoffMass F (fun _ _ _ => 1) else 0

/-- For every arity and ordered allocation, sum the complete unmarked
vacuum rows over all histories, colors and relative configurations.
The vacuum counting estimate uses the same normalized child arrays. -/
theorem sum_unmarkedVacuumCutoff_allColors_le_of_labelSlices {D : KernelChart} {r m : ℕ}
    (X : Item5PrimitivePrefix D) (j : ℕ) (word : SourceWord) (hword : word.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (u : Pt) (F : Item5Cutoff) {b c₁ cΓ M : ℝ}
    (hb : 0 < b) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) 0 c₁ cΓ M)
    (A : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (hA : ∀ i, (∑' n, ∑ l, A i n l) < ⊤) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z (fun k : Fin (j + 1) => X.history k.val)
    let θ := Real.sqrt (cΓ / ‖ζ‖) / b
    let row (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
        (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :=
      let a := (item5UnmarkedVacuumRootedLabelEquiv d u).symm ⟨owner, ⟨h, c⟩, z, x⟩
      if ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2) then
        (X.vacuumLabelRows j (item5VacuumPinnedWord a.1) ⟨r, d⟩ a.2).cutoffMass F (fun _ _ _ => 1)
      else 0
    ζ ≠ 0 → 4 * θ ≤ 1 / 2 →
    (∀ (d : SourceRGVacuumColorDatum (r + 1)) (_h : ChannelIx d.family) (i : Fin (r + 1)),
      let Z k := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner k
      ∃ U V : Z i → ENNReal,
        (∑' z, V z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
          (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0) ∧
        ∀ (z : ∀ k, Z k), c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2) →
          (∀ (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            Item5VacuumRootedLabel.childRequestWeight S b s *
              X.unmarkedVacuumChildMass j d owner c z u x F i ≤ U (z i)) ∧
          ENNReal.ofReal ((Item5VacuumRootedLabel.parentOrientations X j d owner z c i).elim
            1 (fun _ => M * s)) * U (z i) ≤ V (z i)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' d, ∑ h : ChannelIx d.family, ∑' z, ∑' x, row d h z x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
        ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)) *
        ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, ∑' n, ∑ l, A i n l := by
  intro s t ζ θ row hζ hreserve hchildren
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  let lam := c₁ / cΓ
  let alloc := (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
    ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ)
  let cost (d : SourceRGVacuumColorDatum (r + 1)) :=
    ((r + 1).factorial : ℝ)⁻¹ * lam ^ r * ∏ i, θ ^ (d.degree i + 2)
  let mass (d : SourceRGVacuumColorDatum (r + 1)) i :=
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0
  let price (d : SourceRGVacuumColorDatum (r + 1)) :=
    ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
      ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2))
  have halloc : 0 ≤ alloc := by unfold alloc; positivity
  have hrow (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) :
      scale * (∑' z, ∑' x, row d h z x) ≤
        ENNReal.ofReal alloc * ENNReal.ofReal (cost d) * ∏ i, mass d i := by
    choose U V hV hpoint using hchildren d h
    let g i := b ^ (d.degree i + 2) / (d.degree i + 2).factorial *
      s ^ (-engineeringDimension (d.degree i + 2) (item5AllocationSlots owner i).length)
    let C := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
      ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - r) * (c₁ / s) ^ r) *
      ∏ i, (ENNReal.ofReal (g i))⁻¹
    let N i := ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ
    have hzrow (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg)
        d.family d.vacuumPivot owner i) : (∑' x, row d h z x) ≤ C * ∏ i, V i (z i) := by
      by_cases hc : ∀ i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)
      · simpa only [row, ite_eq_left hc] using X.tsum_vacuumLabelRows_cutoffMass_le_of_chargedChildren
          j d owner h c z u F hb h₁ hΓ.le hM hg hc (fun i => U i (z i)) (fun i => V i (z i))
          (fun x i => (hpoint i z (hc i)).1 x) (fun i => (hpoint i z (hc i)).2)
      · simp only [row, ite_eq_right hc, tsum_zero, zero_le]
    let Z i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    have hsum : (∑' z : ∀ i, Z i, ∏ i, V i (z i)) ≤ (∏ i, N i) * ∏ i, mass d i := by
      rw [TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod fun i _ => hV i
    have hhist : r ≤ vacuumPairs d := by
      have hd := d.sum_degree_eq
      have hn : (∑ _i : Fin (r + 1), 2) ≤ ∑ i, (d.degree i + 2) :=
        Finset.sum_le_sum fun _ _ => Nat.le_add_left 2 _
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hn
      change (r + 1) * 2 ≤ ∑ i, (d.degree i + 2) at hn
      change (∑ i, (d.degree i + 2)) = vacuumPairs d + vacuumPairs d at hd
      omega
    have hcoef : scale * C * (∏ i, N i) = ENNReal.ofReal (alloc * cost d) := by
      unfold scale
      rw [show t = s / 2 from infraredScale_succ D.shell j]
      exact Item5VacuumRootedLabel.inheritedVacuum_colorFactor d word hword owner ζ hb hs h₁ hΓ hζ hhist
    refine (mul_le_mul_right (ENNReal.tsum_le_tsum hzrow) scale).trans ?_
    rw [ENNReal.tsum_mul_left, ← mul_assoc]
    refine (mul_le_mul_right hsum (scale * C)).trans_eq ?_
    rw [← mul_assoc, hcoef, ENNReal.ofReal_mul halloc]
  have hprice (d : SourceRGVacuumColorDatum (r + 1)) :
      (Fintype.card (ChannelIx d.family) : ENNReal) * ENNReal.ofReal (cost d) = price d := by
    unfold cost price
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.card_eq_fintype_card]
    change _ = (Fintype.card (ChannelIx d.family) : ℝ) / _ * _ * _
    ring
  change scale * (∑' d, ∑ h, ∑' z, ∑' x, row d h z x) ≤ _
  rw [← ENNReal.tsum_mul_left]
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑' d, ENNReal.ofReal alloc * (price d * ∏ i, mass d i) := by
      refine ENNReal.tsum_le_tsum fun d => (Finset.sum_le_sum fun h _ => hrow d h).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hprice]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, mul_assoc]
      exact mul_le_mul_right (Item5VacuumRootedLabel.vacuumColor_count_le_of_normalizedSlices
        (div_nonneg (Real.sqrt_nonneg _) hb.le) (div_nonneg h₁ hΓ.le) hreserve hb hs A hA) _

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
