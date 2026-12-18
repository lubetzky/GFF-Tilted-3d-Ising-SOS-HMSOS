-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumCovarianceIntegration
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedColorFactor

import Mathlib.Tactic
import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # The covariance contribution at a complete vacuum color -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- The sum of actual covariance-marked vacuum rows at a fixed allocation
and complete color. The ordinary bounds on both sides price the complete
signed Wick history, and the new-side child divisor is counted once per pair. -/
theorem sum_weightedVacuumCovariance_le_of_labelSlices {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrescribedExpansion D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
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
    (A : Bool → (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal) :
    let old := X.toPrimitive.replaceBefore Y.toPrimitive j
    let new := X.toPrimitive.replaceBefore Y.toPrimitive (j + 1)
    let pairs := vacuumPairs d
    let K := Fin h.1.val.toList.length ⊕
      (Fin (pairs - h.1.val.toList.length) × Fin (pairs - h.1.val.toList.length))
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let Z i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let v (z : ∀ i, Z i) (x : P) (k : K) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inr k⟩, z, x⟩
    let out (z : ∀ i, Z i) (x : P) (k : K) := (item5VacuumRootedLabelEquiv d u).symm (v z x k)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z (fun a : Fin (j + 1) => Y.history a.val)
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let S (z : ∀ i, Z i) (x : P) i := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let selected (z : ∀ i, Z i) := ∀ i, c i ∈ Item5CenteredState.selection D j
      ((item5AllocationSlots owner i).map (z i).2)
    let ord i := (item5AllocationSlots owner i).length
    let n i := d.degree i + 2
    let mass (flag : Bool) i := ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A flag i (d.degree i) l else 0
    (∀ flag i, ∃ U V : Z i → ENNReal,
      (∑' z, V z) ≤ ‖ζ⁻¹ ^ (n i / 2)‖ₑ * mass flag i ∧
      ∀ z, selected z →
        (∀ x k, childRequestWeight (S z x i) b s * childMass old new j d u (v z x k) F κ τ i (keep flag) ≤ U (z i)) ∧
        ENNReal.ofReal ((parentOrientations old j d owner z c i).elim 1 (fun _ => M * s)) * U (z i) ≤ V (z i)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' z, ∑' x, ∑ k, Item5Observation.weightedVacuumRow old new j F κ τ tag tags
        (item5VacuumPinnedWord (out z x k).1) ⟨⟨r, d⟩, (out z x k).2⟩) ≤
      ENNReal.ofReal (activity * ((r : ℝ) + (pairs - r : ℕ) ^ 2)) *
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
        ((m + 1).factorial : ℝ)⁻¹ * (∏ i, ((ord i).factorial : ℝ)) *
        (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
          ∏ i, (Real.sqrt ((U * cΓ) / ‖ζ‖) / b) ^ n i)) *
        (if tag then ∑ p, ∏ i, mass (i == p) i else ∏ i, mass false i) := by
  intro old new pairs K P Z v out s t ζ keep S selected ord n mass hchildren
  choose U₀ V hV hpoint using hchildren
  let Q := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  let markPrice := ENNReal.ofReal (activity * ((r : ℝ) + (pairs - r : ℕ) ^ 2))
  let coef := markPrice * ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
    ((m + 1).factorial : ℝ)⁻¹ * (∏ i, ((ord i).factorial : ℝ)) *
    (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
      ∏ i, (Real.sqrt ((U * cΓ) / ‖ζ‖) / b) ^ n i))
  let g i := b ^ n i / (n i).factorial * s ^ (-engineeringDimension (n i) (ord i))
  let C := markPrice * (‖parentNormalizer d owner‖ₑ *
    ENNReal.ofReal (((U * cΓ) * s) ^ (pairs - r) * ((U * c₁) / s) ^ r) *
    ∏ i, (ENNReal.ofReal (g i))⁻¹)
  let row z (x : P) (k : K) := Item5Observation.weightedVacuumRow old new j F κ τ tag tags
    (item5VacuumPinnedWord (out z x k).1) ⟨⟨r, d⟩, (out z x k).2⟩
  let q (flag : Fin (r + 1) → Bool) (z : ∀ i, Z i) := ∏ i, V (flag i) i (z i)
  have hmark : 0 ≤ activity * ((r : ℝ) + (pairs - r : ℕ) ^ 2) := by
    have hn := (add_nonneg (mul_nonneg (norm_nonneg _) hd) (norm_nonneg _)).trans hact
    positivity
  have hrow (z : ∀ i, Z i) : (∑' x, ∑ k, row z x k) ≤
      C * (if tag then ∑ p, q (fun i => i == p) z else q (fun _ => false) z) := by
    by_cases hc : selected z
    · have hit := sum_weightedVacuumCovariance_le_of_childBounds X Y j d owner h c z F tags tag u
        hκ hτ hb hX hY hXY hζX hζY hd h₁ hΓ.le hM hU hUX hUY hact
        (fun flag i => U₀ flag i (z i)) (fun flag i => V flag i (z i)) hc
        (fun flag i => (hpoint flag i z hc).1) (fun flag i => (hpoint flag i z hc).2)
      dsimp only at hit
      have hC : C = ‖parentNormalizer d owner‖ₑ * ENNReal.ofReal (activity *
          ((r : ℝ) + (pairs - r : ℕ) ^ 2) *
          ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (pairs - r))) *
          ∏ i, (ENNReal.ofReal (g i))⁻¹ := by
        have he : ENNReal.ofReal (activity *
            ((r : ℝ) + (pairs - r : ℕ) ^ 2) *
            ((U * (c₁ / s)) ^ r * (U * (cΓ * s)) ^ (pairs - r))) =
            markPrice * ENNReal.ofReal (((U * cΓ) * s) ^ (pairs - r) * ((U * c₁) / s) ^ r) := by
          rw [ENNReal.ofReal_mul hmark, show U * (c₁ / s) = (U * c₁) / s by ring,
            show U * (cΓ * s) = (U * cΓ) * s by ring, mul_comm ((U * c₁ / s) ^ r)]
        unfold C
        rw [he]
        ac_rfl
      rw [hC]
      simpa only [d.length, g, n, ord, q, row, v, out, s, pairs] using hit
    · have hz (x : P) (k : K) : row z x k = 0 := by
        unfold row
        rw [weightedVacuumRow_eq_parentMass_mul_childMass old new j d u (v z x k) F κ τ tag tags]
        exact ite_eq_right hc
      simp only [hz, Finset.sum_const_zero, tsum_zero, zero_le]
  let N i := ‖ζ⁻¹ ^ (n i / 2)‖ₑ
  have hsum (flag : Fin (r + 1) → Bool) : (∑' z, q flag z) ≤
      (∏ i, N i) * ∏ i, mass (flag i) i := by
    unfold q
    rw [TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i _ => hV (flag i) i
  have hhist : r ≤ vacuumPairs d := by
    have h := d.sum_degree_eq
    have hf : (∑ _i : Fin (r + 1), 2) ≤ ∑ i, (d.degree i + 2) :=
      Finset.sum_le_sum fun _ _ => Nat.le_add_left 2 _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hf
    change (r + 1) * 2 ≤ ∑ i, (d.degree i + 2) at hf
    change (∑ i, (d.degree i + 2)) = vacuumPairs d + vacuumPairs d at h
    omega
  have hcoef : Q * C * (∏ i, N i) = coef := by
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hUpos : 0 < U := zero_lt_one.trans_le hU
    have hr := inheritedVacuum_colorFactor d e he owner ζ hb hs
      (mul_nonneg hUpos.le h₁) (mul_pos hUpos hΓ) hζY hhist
    dsimp only at hr
    rw [show (U * c₁) / (U * cΓ) = c₁ / cΓ from mul_div_mul_left _ _ hUpos.ne'] at hr
    unfold Q C coef
    rw [show t = s / 2 from infraredScale_succ D.shell j]
    have heq : ENNReal.ofReal ((s / 2) ^ (-engineeringDimension 0 (m + 1))) *
        (‖parentNormalizer d owner‖ₑ *
          ENNReal.ofReal (((U * cΓ) * s) ^ (pairs - r) * ((U * c₁) / s) ^ r) *
          ∏ i, (ENNReal.ofReal (g i))⁻¹) * (∏ i, N i) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ)⁻¹ *
          (∏ i, ((ord i).factorial : ℝ)) * (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
            ∏ i, (Real.sqrt ((U * cΓ) / ‖ζ‖) / b) ^ n i)) := hr
    rw [← heq]
    ac_rfl
  change Q * (∑' z, ∑' x, ∑ k, row z x k) ≤ _
  refine (mul_le_mul_right (ENNReal.tsum_le_tsum hrow) Q).trans ?_
  cases tag
  · change Q * (∑' z, C * q (fun _ => false) z) ≤ coef * ∏ i, mass false i
    rw [ENNReal.tsum_mul_left, ← mul_assoc]
    exact (mul_le_mul_right (hsum (fun _ => false)) _).trans_eq (by rw [← mul_assoc, hcoef])
  · change Q * (∑' z, C * ∑ p, q (fun i => i == p) z) ≤ coef * ∑ p, ∏ i, mass (i == p) i
    rw [ENNReal.tsum_mul_left, ← mul_assoc, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable),
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ =>
      (mul_le_mul_right (hsum (fun i => i == p)) _).trans_eq (by rw [← mul_assoc, hcoef])

end TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel
