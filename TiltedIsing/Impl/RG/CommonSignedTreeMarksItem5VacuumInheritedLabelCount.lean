-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedColorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedArity

import Mathlib.Tactic

/-! # Complete-color summation for a selected vacuum child -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Count complete colors and signed histories for a fixed ordered
allocation and selected child. The normalized label arrays can come
from either the initial endpoints or the recursive predecessor. -/
theorem sum_inheritedAllocation_le_of_labelSlices {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1)) (c : Fin (r + 1) → Item5InputComponent)
    (k : Fin (r + 1)) (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (A : Bool → (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal) :
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let ζ := 1 + (X.history j).2
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let l i := (item5AllocationSlots owner i).length
    let B flag i := ∑' n, ∑ l, A flag i n l
    let row (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
      (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
      (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}) :=
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
        (item5VacuumPinnedWord out.1) ⟨⟨r, d⟩, out.2⟩
    ζ ≠ 0 →
    4 * (Real.sqrt (cΓ / ‖ζ‖) / b) ≤ 1 / 2 →
    (∀ flag i, B flag i < ⊤) →
    (∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) flag i,
      let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
      ∃ U V : Z i → ENNReal,
        (∑' z, V z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
          (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A flag i (d.degree i) l else 0) ∧
        ∀ (z : ∀ t, Z t), c i ∈ Item5CenteredState.selection D j
            ((item5AllocationSlots owner i).map (z i).2) →
          (∀ (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0}),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass X Y j d u v F κ τ i (keep flag) ≤ U (z i)) ∧
          ENNReal.ofReal ((parentOrientations X j d owner z c i).elim 1 (fun _ => M * s)) * U (z i) ≤ V (z i)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' z, ∑' x, row d h z x) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
        ((m + 1).factorial : ℝ)⁻¹ * ∏ i, ((l i).factorial : ℝ)) *
      ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
      (if tag then ∑ p, ∏ i, B (i == p) i else ∏ i, B false i) := by
  intro s t ζ keep l B row hζ hreserve hfinite hlabels
  let θ := Real.sqrt (cΓ / ‖ζ‖) / b
  let lam := c₁ / cΓ
  let scale := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  let alloc := (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
    ∏ i, ((l i).factorial : ℝ)
  let cost (d : SourceRGVacuumColorDatum (r + 1)) :=
    ((r + 1).factorial : ℝ)⁻¹ * lam ^ r * ∏ i, θ ^ (d.degree i + 2)
  let budget := ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hθ : 0 ≤ θ := div_nonneg (Real.sqrt_nonneg _) hb.le
  have hlam : 0 ≤ lam := div_nonneg hc₁ hcΓ.le
  have ha : 0 ≤ alloc := by unfold alloc; positivity
  have hc (d : SourceRGVacuumColorDatum (r + 1)) : 0 ≤ cost d := by unfold cost; positivity
  let mass (d : SourceRGVacuumColorDatum (r + 1)) flag i :=
    ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A flag i (d.degree i) l else 0
  let prod (d : SourceRGVacuumColorDatum (r + 1)) (flag : Fin (r + 1) → Bool) :=
    ∏ i, mass d (flag i) i
  let price (d : SourceRGVacuumColorDatum (r + 1)) :=
    ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
      ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2))
  have hrow (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) :
      scale * (∑' z, ∑' x, row d h z x) ≤ ENNReal.ofReal alloc * ENNReal.ofReal (cost d) *
        (if tag then ∑ p, prod d (fun i => i == p) else prod d (fun _ => false)) := by
    have hm := tsum_weightedVacuumRow_inherited_le_of_labelSlices X Y j d e he owner h c k F tags
      tag u hκ hτ hb hc₁ hcΓ hM hg A hζ (fun flag i => by
        obtain ⟨U, V, hV, hbound⟩ := hlabels d h flag i
        exact ⟨U, V, hV, fun z hz => hbound z (hz i)⟩)
    rw [← ENNReal.ofReal_mul ha]
    exact hm
  have hprice (d : SourceRGVacuumColorDatum (r + 1)) :
      (Fintype.card (ChannelIx d.family) : ENNReal) * ENNReal.ofReal (cost d) = price d := by
    unfold cost price
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.card_eq_fintype_card]
    change _ = (Fintype.card (ChannelIx d.family) : ℝ) / _ * _ * _
    ring
  have hcount (flag : Fin (r + 1) → Bool) : (∑' d, price d * prod d flag) ≤ budget * ∏ i, ∑' n, ∑ l, A (flag i) i n l :=
    (vacuumColor_count_le_of_normalizedSlices hθ hlam hreserve hb hs
      (fun i => A (flag i) i) (fun i => hfinite (flag i) i))
  change scale * (∑' d, ∑ h, ∑' z, ∑' x, row d h z x) ≤ _
  rw [← ENNReal.tsum_mul_left]
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑' d, ENNReal.ofReal alloc * (price d *
        (if tag then ∑ p, prod d (fun i => i == p) else prod d (fun _ => false))) := by
      apply ENNReal.tsum_le_tsum
      intro d
      refine (Finset.sum_le_sum fun h _ => hrow d h).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hprice]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, mul_assoc]
      apply mul_le_mul_right
      cases tag
      · exact hcount (fun _ => false)
      · simp only [ite_true, Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_le_sum fun p _ => hcount (fun i => i == p)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
