-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceBirthExitCofactor
public import TiltedIsing.Impl.RG.RouteBVacuumLineBirthSum

import Mathlib.Tactic

/-! # The covariance-mark sum in a fixed final scalar channel -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- In a fixed scalar channel, both covariance marks have the same
child budget. Summing the marks costs the number of lines plus the
square of the residual degree. -/
theorem packet9_vacuumCovarianceBirth_testedMarkSum_le_of_childMass
    {D : KernelChart} {r m : ℕ} (P Q : Item5PrescribedExpansion D) (j : ℕ)
    (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin (m + 1) → Fin (r + 1))
    (h : ChannelIx d.family) (c : Fin (r + 1) → Item5InputComponent)
    (F : Item5Cutoff) (keep : Fin (r + 1) → List (Option ℕ) → Prop)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    {κ τ κWide c₁ cΓ M δ θ : ℝ}
    (hκ : 0 ≤ κ + τ) (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (h₁ : 0 ≤ c₁) (hΓ : 0 ≤ cΓ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hP : D.item5ShellControl j (P.oldPair j) κWide c₁ cΓ M)
    (hQ : D.item5ShellControl j (Q.oldPair j) κWide c₁ cΓ M)
    (hScaledP : D.item5ShellControl j (P.toPrimitive.paired j) κWide c₁ cΓ M)
    (hScaledQ : D.item5ShellControl j (Q.toPrimitive.paired j) κWide c₁ cΓ M)
    (hPQ : P.RelativePairing Q j κWide c₁ cΓ M δ)
    (hζP : 1 + (P.history j).2 ≠ 0) (hζQ : 1 + (Q.history j).2 ≠ 0) :
    let X := P.toPrimitive.replaceBefore Q.toPrimitive j
    let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
    let I i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let Space := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let N := vacuumPairs d - h.1.val.toList.length
    let Mark := Fin h.1.val.toList.length ⊕ (Fin N × Fin N)
    let V (z : ∀ i, I i) (x : Space) (v : Mark) : Item5VacuumRootedLabel d m :=
      ⟨owner, ⟨h, c, .inr v⟩, z, x⟩
    let s := infraredScale D.shell j
    let L z := Item5VacuumRootedLabel.parentOrientations X j d owner z c
    let charge (z : ∀ i, I i) i := ENNReal.ofReal ((L z i).elim 1 (fun _ => M * s) *
      s ^ jetWordOrder (Prod.fst ∘ (z i).1.val))
    ∀ (B : ∀ i, Pt → I i → ENNReal) (ordinary : ∀ i, I i → ENNReal) (cap : Fin (r + 1) → ENNReal),
    let T (i : Fin (r + 1)) x (z : I i) := B i x z *
      ∏ p : Fin (item5AllocationSlots owner i).length, ‖A (item5AllocationSlotsEquiv owner i p).val
        (item5TranslateSource x (z.2 (item5AllocationSlotsEquiv owner i p)))‖ₑ
    (∀ (z : ∀ i, I i) i, c i ∈ Item5CenteredState.selection D j ((item5AllocationSlots owner i).map (z i).2)) →
    (∀ (u : Pt) (z : ∀ i, I i) (x : Space) (v : Mark) i, charge z i *
      Item5VacuumRootedLabel.childMass X Y j d u (V z x v) F κ τ i (keep i) ≤
      B i (item5BranchAbsolutePivot u z x i) (z i)) →
    (∀ i ∉ Set.range owner, ∀ x z, T i x z ≤ ordinary i z) →
    (∀ i ∉ Set.range owner, (∑' z, ordinary i z) ≤ cap i) →
    (∀ i ∈ Set.range owner, (∑' x, ∑' z, T i x z) ≤ cap i) →
    let ζ := max 1 (max ‖1 + (P.history j).2‖ ‖1 + (Q.history j).2‖)
    let activity := ‖1 + (Q.history j).2‖ * δ + ‖(Q.history j).2 - (P.history j).2‖
    (∑' (u : Pt) (z : ∀ i, I i) (x : Space),
      let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
      ∑ v : Mark, Item5VacuumRootedLabel.parentMass X Y j d u (V z x v) (κ + τ) *
        (∏ i, Item5VacuumRootedLabel.childMass X Y j d u (V z x v) F κ τ i (keep i)) *
        ∏ q, ‖A q (p.2.val q)‖ₑ) ≤
      ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ *
        ENNReal.ofReal ((h.1.val.toList.length + N ^ 2 : ℕ) * (activity * (ζ * (cΓ * s)) ^ N)) *
      ((∏ i, cap i) *
        (ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
            (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
          ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s))) := by
  intro X Y I Space N Mark V s L charge B ordinary cap T hc hdom hfree hfreeSum hpins ζ activity
  let normalizer := ‖Item5VacuumRootedLabel.parentNormalizer d owner‖ₑ
  let pivots := ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∈ Set.range owner},
      (cΓ * s) ^ (1 - θ) * (c₁ / s) ^ θ) *
    ENNReal.ofReal (∏ _v : {v : {v : Fin (r + 1) // v ≠ owner 0} // v.val ∉ Set.range owner}, c₁ / s)
  let children := (∏ i, cap i) * pivots
  let gram := (ζ * (cΓ * s)) ^ N
  let row (u : Pt) (z : ∀ i, I i) (x : Space) (v : Mark) :=
    let p := (item5PinnedBranchEquiv d.family d.vacuumPivot owner u).symm (z, x)
    Item5VacuumRootedLabel.parentMass X Y j d u (V z x v) (κ + τ) *
      (∏ i, Item5VacuumRootedLabel.childMass X Y j d u (V z x v) F κ τ i (keep i)) *
      ∏ q, ‖A q (p.2.val q)‖ₑ
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hζ : 1 ≤ ζ := le_max_left _ _
  have hact : 0 ≤ activity := by unfold activity; positivity
  have hgram : 0 ≤ gram := by unfold gram; positivity
  have hline (v : Fin h.1.val.toList.length) :
      (∑' (u : Pt) (z : ∀ i, I i) (x : Space), row u z x (.inl v)) ≤
        normalizer * ENNReal.ofReal (activity * gram) * children := by
    have H := packet9_vacuumLineBirth_testedSum_le_of_childMass P Q j d owner h c v F keep A
      hκ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hScaledP hScaledQ hPQ B ordinary cap hc
      (fun u z x i => hdom u z x (.inl v) i) hfree hfreeSum hpins
    change _ ≤ normalizer * ENNReal.ofReal ((cΓ * s) ^ N) *
      ((∏ i, cap i) * (ENNReal.ofReal (if v = v then activity else 1) * pivots)) at H
    rw [ite_eq_left (rfl : v = v)] at H
    have hcost : (cΓ * s) ^ N ≤ gram := by
      unfold gram
      exact pow_le_pow_left₀ (by positivity)
        (le_mul_of_one_le_left (by positivity) hζ) _
    refine H.trans ?_
    rw [ENNReal.ofReal_mul hact]
    unfold children
    calc
      _ ≤ normalizer * ENNReal.ofReal gram *
          ((∏ i, cap i) * (ENNReal.ofReal activity * pivots)) := by gcongr
      _ = _ := by ac_rfl
  have hlines :
      (∑' (u : Pt) (z : ∀ i, I i) (x : Space), ∑ v : Fin h.1.val.toList.length, row u z x (.inl v)) ≤
        normalizer * ENNReal.ofReal ((h.1.val.toList.length : ℝ) * (activity * gram)) * children := by
    simp_rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine (Finset.sum_le_sum fun v _ => hline v).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    ac_rfl
  have hcofactors :
      (∑' (u : Pt) (z : ∀ i, I i) (x : Space), ∑ v : Fin N × Fin N, row u z x (.inr v)) ≤
        normalizer * ENNReal.ofReal ((N : ℝ) ^ 2 * (activity * gram)) * children := by
    by_cases hN : N = 0
    · simp [hN]
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hr : k + 1 = vacuumPairs d - h.1.val.toList.length := hk.symm
    let e := finCongr hk
    have H := packet9_vacuumCofactorBirth_testedSum_le_of_childMass P Q j d owner h c hr F keep A
      hκ hRate hWide hθ hθ' h₁ hΓ hM hδ hP hQ hScaledQ hPQ hζP hζQ B ordinary cap hc
      (fun u z x i => hdom u z x (.inr (e.symm 0, e.symm 0)) i) hfree hfreeSum hpins
    refine le_trans (le_of_eq ?_) (H.trans ?_)
    · refine tsum_congr fun u => tsum_congr fun z => tsum_congr fun x => ?_
      rw [Fintype.sum_prod_type]
      rw [← e.symm.sum_comp (fun a => ∑ b : Fin N, row u z x (.inr (a, b)))]
      exact Finset.sum_congr rfl fun a _ => (e.symm.sum_comp (fun b => row u z x (.inr (e.symm a, b)))).symm
    · have hρ : max ‖1 + (P.history j).2‖ ‖1 + (Q.history j).2‖ ≤ ζ := le_max_right _ _
      have hpow : (cΓ * s) * (max ‖1 + (P.history j).2‖ ‖1 + (Q.history j).2‖ * cΓ * s) ^ k ≤ gram := by
        calc
          _ ≤ (ζ * (cΓ * s)) * (ζ * (cΓ * s)) ^ k := by
            have hbase := le_mul_of_one_le_left (show 0 ≤ cΓ * s by positivity) hζ
            have hres : max ‖1 + (P.history j).2‖ ‖1 + (Q.history j).2‖ * cΓ * s ≤ ζ * (cΓ * s) := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_right hρ (by positivity)
            exact mul_le_mul hbase (pow_le_pow_left₀ (by positivity) hres _)
              (by positivity) (by positivity)
          _ = gram := by unfold gram; rw [hk, pow_succ, mul_comm]
      change normalizer * ENNReal.ofReal (((k + 1 : ℕ) : ℝ) ^ 2 *
        (activity * (cΓ * s) * (max ‖1 + (P.history j).2‖ ‖1 + (Q.history j).2‖ * cΓ * s) ^ k)) * children ≤ _
      rw [show k + 1 = N from hk.symm, mul_assoc activity]
      gcongr
  change (∑' (u : Pt) (z : ∀ i, I i) (x : Space), ∑ v : Mark, row u z x v) ≤ _
  simp only [Mark, Fintype.sum_sum_type, ENNReal.tsum_add]
  refine (add_le_add hlines hcofactors).trans_eq ?_
  rw [← add_mul, ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← add_mul, Nat.cast_add, Nat.cast_pow]

end TiltedIsing.Impl.RG.Weak51
end
