-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceColor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedArity

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumMarkedColorCount
import Mathlib.Tactic

/-! # Sum the marked vacuum color weights on the original label slices -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- The same degree reserve pays for the line and cofactor choices.
The remaining color sum is the vacuum count on the original label arrays. -/
theorem vacuumCovariance_count_le_of_normalizedSlices :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r : ℕ} {θ lam b s : ℝ}, 0 ≤ θ → 0 ≤ lam → 4 * θ ≤ 1 / 4 → 0 < b → 0 < s →
      ∀ (A : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal),
      (∀ i, (∑' n, ∑ l, A i n l) < ⊤) →
      (∑' d : SourceRGVacuumColorDatum (r + 1),
        ENNReal.ofReal ((↑(r + (vacuumPairs d - r) ^ 2) : ℝ) *
          ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
            ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2))) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A i (d.degree i) l else 0) ≤
      ENNReal.ofReal (C * (lam ^ r * (1 / 2 : ℝ) ^ r)) * ∏ i, ∑' n, ∑ l, A i n l := by
  obtain ⟨C, hC, hcount⟩ := item5_vacuumColor_markedCount_le_of_labelActivities
  refine ⟨C, hC, ?_⟩
  intro r θ lam b s hθ hlam hreserve hb hs A hfinite
  let g n := sineBranchDegreeWeight b s n
  let B (i : Fin (r + 1)) (n : ℕ) (l : Fin n → JetLeg) :=
    if h : 2 ≤ n then (A i (n - 2) (l ∘ Fin.cast (Nat.sub_add_cancel h))).toReal / g n else 0
  have hg (n : ℕ) : 0 < g n := by unfold g sineBranchDegreeWeight; positivity
  have hB : ∀ i n l, 0 ≤ B i n l := by
    intro i n l
    unfold B
    split
    · exact div_nonneg ENNReal.toReal_nonneg (hg n).le
    · rfl
  have hA (i : Fin (r + 1)) (n : ℕ) (l : Fin (n + 2) → JetLeg) :
      ENNReal.ofReal (g (n + 2) * B i (n + 2) l) = A i n l := by
    have hfin := ((Finset.single_le_sum (f := A i n) (fun _ _ => zero_le)
      (Finset.mem_univ l)).trans (ENNReal.le_tsum (f := fun n => ∑ l, A i n l) n)).trans_lt (hfinite i)
    dsimp only [B]
    rw [dite_eq_left (by omega : 2 ≤ n + 2)]
    have hcast :
        ∀ (n' : ℕ) (h : n' + 2 = n + 2), A i n' (l ∘ Fin.cast h) = A i n l := by
      intro n' h
      have he : n' = n := by omega
      subst n'
      simp
    rw [hcast, mul_div_cancel₀ _ (hg (n + 2)).ne']
    exact ENNReal.ofReal_toReal hfin.ne
  have hactivity (i : Fin (r + 1)) : wickSineLabelActivity b s (B i) = ∑' n, ∑ l, A i n l := by
    rw [wickSineLabelActivity_eq_degreeWeights_of_nonneg b s (B i) hb hs (hB i)]
    apply tsum_congr
    intro n
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun l _ => mul_nonneg (hg _).le (hB i _ l))]
    exact Finset.sum_congr rfl fun l _ => hA i n l
  have h := hcount θ lam b s hθ hlam hreserve hb hs B hB
  simp_rw [show sineBranchDegreeWeight b s = g from rfl, hA, hactivity] at h
  exact h

/-- Sum the original scalar covariance rows over Wick histories and complete
colors at one ordered allocation and component tuple. The polynomial mark
count is paid at the degree margin, including when there is only one child. -/
theorem sum_weightedVacuumCovariance_allColors_le_of_labelSlices :
    ∃ L : ℝ, 0 < L ∧ ∀ {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrescribedExpansion D) (j : ℕ)
    (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1))
    (c : Fin (r + 1) → Item5InputComponent)
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M changeCost U activity : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (hX : D.item5ShellControl j (X.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hY : D.item5ShellControl j (Y.oldPair j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (hXY : X.RelativePairing Y j ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M changeCost)
    (hζX : 1 + (X.history j).2 ≠ 0) (hζY : 1 + (Y.history j).2 ≠ 0)
    (hd : 0 ≤ changeCost) (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hU : 1 ≤ U)
    (hUX : ‖1 + (X.history j).2‖ ≤ U) (hUY : ‖1 + (Y.history j).2‖ ≤ U)
    (hact : ‖1 + (Y.history j).2‖ * changeCost + ‖(Y.history j).2 - (X.history j).2‖ ≤ activity)
    (A : Bool → (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal),
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let ζ := 1 + (Y.history j).2
    let θ := Real.sqrt ((U * cΓ) / ‖ζ‖) / b
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let tol := ENNReal.ofReal (L * activity * ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r))
    let alloc := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ))
    let mass (flag : Bool) i := ∑' n, ∑ l, A flag i n l
    let row (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family)
        (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i)
        (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
        (k : Fin h.1.val.toList.length ⊕
          (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))) :=
      let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
      let out := (item5VacuumRootedLabelEquiv d u).symm v
      Item5Observation.weightedVacuumRow old new j F κ τ tag tags (item5VacuumPinnedWord out.1)
        ⟨⟨r, d⟩, out.2⟩
    4 * θ ≤ 1 / 4 →
    (∀ flag i, mass flag i < ⊤) →
    (∀ (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) flag i,
      let Z t := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner t
      let K := Fin h.1.val.toList.length ⊕
        (Fin (vacuumPairs d - h.1.val.toList.length) × Fin (vacuumPairs d - h.1.val.toList.length))
      ∃ E B : Z i → ENNReal,
        (∑' z, B z) ≤ ‖ζ⁻¹ ^ ((d.degree i + 2) / 2)‖ₑ *
          (∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A flag i (d.degree i) l else 0) ∧
        ∀ (z : ∀ t, Z t), c i ∈ Item5CenteredState.selection D j
            ((item5AllocationSlots owner i).map (z i).2) →
          (∀ x (k : K),
            let v : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
            let S := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
            childRequestWeight S b s * childMass old new j d u v F κ τ i (keep flag) ≤ E (z i)) ∧
          ENNReal.ofReal ((parentOrientations old j d owner z c i).elim 1 (fun _ => M * s)) * E (z i) ≤ B (z i)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' d : SourceRGVacuumColorDatum (r + 1), ∑ h : ChannelIx d.family, ∑' z, ∑' x, ∑ k, row d h z x k) ≤
      alloc * tol * (if tag then ∑ p, ∏ i, mass (i == p) i else ∏ i, mass false i) := by
  obtain ⟨L, hL, hcount⟩ := vacuumCovariance_count_le_of_normalizedSlices
  refine ⟨L, hL, ?_⟩
  intro D r m X Y j e he owner c F tags tag u κ τ b c₁ cΓ M changeCost U activity
    hκ hτ hb hX hY hXY hζX hζY hd h₁ hΓ hM hU hUX hUY hact A
    old new s t ζ θ keep tol alloc mass row hreserve hfinite hA
  let lam := c₁ / cΓ
  let factor := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  let colorMass (d : SourceRGVacuumColorDatum (r + 1)) (flag : Fin (r + 1) → Bool) :=
    ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A (flag i) i (d.degree i) l else 0
  let cardWeight (d : SourceRGVacuumColorDatum (r + 1)) :=
    ((r + 1).factorial : ℝ)⁻¹ * lam ^ r * ∏ i, θ ^ (d.degree i + 2)
  let markCount (d : SourceRGVacuumColorDatum (r + 1)) := (↑(r + (vacuumPairs d - r) ^ 2) : ℝ)
  let price (d : SourceRGVacuumColorDatum (r + 1)) :=
    ENNReal.ofReal (markCount d *
      ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
        ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2)))
  have hactivity : 0 ≤ activity :=
    (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
  have halloc : 0 ≤ (2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
      ∏ i, (((item5AllocationSlots owner i).length).factorial : ℝ) := by positivity
  have hpair (d : SourceRGVacuumColorDatum (r + 1)) (h : ChannelIx d.family) :
      factor * (∑' z, ∑' x, ∑ k, row d h z x k) ≤
        alloc * (ENNReal.ofReal activity * ENNReal.ofReal (markCount d * cardWeight d)) *
          (if tag then ∑ p, colorMass d (fun i => i == p) else colorMass d (fun _ => false)) := by
    have hrow := sum_weightedVacuumCovariance_le_of_labelSlices X Y j d e he owner h c F tags tag u
      hκ hτ hb hX hY hXY hζX hζY hd h₁ hΓ hM hU hUX hUY hact A (fun flag i => by
        obtain ⟨E, B, hB, hpoint⟩ := hA d h flag i
        exact ⟨E, B, hB, fun z hz => hpoint z (hz i)⟩)
    have hweight : 0 ≤ markCount d := by unfold markCount; positivity
    dsimp only at hrow
    rw [ENNReal.ofReal_mul hactivity, ENNReal.ofReal_mul halloc] at hrow
    refine hrow.trans_eq ?_
    have heq : ENNReal.ofReal (markCount d * cardWeight d) =
        ENNReal.ofReal (markCount d) * ENNReal.ofReal (cardWeight d) :=
      ENNReal.ofReal_mul hweight
    rw [heq]
    let products := if tag then ∑ p, colorMass d (fun i => i == p) else colorMass d (fun _ => false)
    change ENNReal.ofReal activity * ENNReal.ofReal ((r : ℝ) + (vacuumPairs d - r : ℕ) ^ 2) *
      (alloc * ENNReal.ofReal (cardWeight d)) * products =
        alloc * (ENNReal.ofReal activity * (ENNReal.ofReal (markCount d) *
          ENNReal.ofReal (cardWeight d))) * products
    simp only [markCount, Nat.cast_add, Nat.cast_pow]
    ac_rfl
  have hprice (d : SourceRGVacuumColorDatum (r + 1)) :
      (Fintype.card (ChannelIx d.family) : ENNReal) *
        ENNReal.ofReal (markCount d * cardWeight d) = price d := by
    unfold price cardWeight
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rw [Nat.card_eq_fintype_card]
    change _ = markCount d * ((Fintype.card (ChannelIx d.family) : ℝ) / _ * _ * _)
    ring
  let cost := ENNReal.ofReal (L * (lam ^ r * (1 / 2 : ℝ) ^ r))
  have hcolor (flag : Fin (r + 1) → Bool) :
      (∑' d, price d * colorMass d flag) ≤ cost * ∏ i, mass (flag i) i := by
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    exact hcount (div_nonneg (Real.sqrt_nonneg _) hb.le) (div_nonneg h₁ hΓ.le)
      hreserve hb hs (fun i => A (flag i) i) (fun i => hfinite (flag i) i)
  change factor * _ ≤ _
  rw [← ENNReal.tsum_mul_left]
  simp only [Finset.mul_sum]
  calc
    _ ≤ ∑' d, (alloc * ENNReal.ofReal activity) *
        (price d * (if tag then ∑ p, colorMass d (fun i => i == p) else colorMass d (fun _ => false))) := by
      apply ENNReal.tsum_le_tsum
      intro d
      refine (Finset.sum_le_sum fun h _ => hpair d h).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hprice]
      ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      have ht : ENNReal.ofReal activity * cost = tol := by
        unfold cost tol lam
        rw [← ENNReal.ofReal_mul hactivity]
        congr 1
        ring
      rw [← ht, ← mul_assoc alloc (ENNReal.ofReal activity) cost,
        mul_assoc (alloc * ENNReal.ofReal activity) cost]
      apply mul_le_mul_right
      cases tag
      · exact hcolor (fun _ => false)
      · simp only [ite_true, Finset.mul_sum]
        rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact Finset.sum_le_sum fun p _ => hcolor (fun i => i == p)

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
