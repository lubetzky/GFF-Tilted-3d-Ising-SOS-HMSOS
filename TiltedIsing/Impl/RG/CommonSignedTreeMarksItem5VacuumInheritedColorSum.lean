-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedChannelBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedColorFactor
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEmptyColorSlices
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumPositiveColorSlices

import Mathlib.Tactic
import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # The weighted vacuum cutoff at a fixed allocation and complete color -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5VacuumRootedLabel

/-- Sum the actual inherited row over free pivots and all relative
placements at a fixed history and color. In every tagged product exactly
one child's own label array carries the tag restriction. -/
theorem tsum_weightedVacuumRow_inherited_le_of_labelSlices {D : KernelChart} {r m : ℕ}
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (d : SourceRGVacuumColorDatum (r + 1))
    (e : SourceWord) (he : e.length = m + 1)
    (owner : Fin (m + 1) → Fin (r + 1)) (h : ChannelIx d.family)
    (c : Fin (r + 1) → Item5InputComponent) (k : Fin (r + 1))
    (F : Item5Cutoff) (tags : Set (Option ℕ)) (tag : Bool) (u : Pt)
    {κ τ b c₁ cΓ M : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 < b)
    (h₁ : 0 ≤ c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hg : D.item5ShellControl j (X.paired j) ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M)
    (A : Bool → (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal) :
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let Z i := Item5ChildAllocation (L := JetLeg) d.family d.vacuumPivot owner i
    let v (z : ∀ i, Z i) (x : P) : Item5VacuumRootedLabel d m := ⟨owner, ⟨h, c, .inl k⟩, z, x⟩
    let out (z : ∀ i, Z i) (x : P) := (item5VacuumRootedLabelEquiv d u).symm (v z x)
    let s := infraredScale D.shell j
    let t := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z (fun a : Fin (j + 1) => X.history a.val)
    let keep (flag : Bool) (ts : List (Option ℕ)) := flag = true → ∃ p ∈ ts, p ∈ tags
    let S (z : ∀ i, Z i) (x : P) i := item5RootedBranchChildRequest d.family d.vacuumPivot owner u z x i
    let selected (z : ∀ i, Z i) := ∀ i, c i ∈ Item5CenteredState.selection D j
      ((item5AllocationSlots owner i).map (z i).2)
    let ord i := (item5AllocationSlots owner i).length
    let n i := d.degree i + 2
    let mass (flag : Bool) i := ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then A flag i (d.degree i) l else 0
    ζ ≠ 0 →
    (∀ flag i, ∃ U V : Z i → ENNReal,
      (∑' z, V z) ≤ ‖ζ⁻¹ ^ (n i / 2)‖ₑ * mass flag i ∧
      ∀ z, selected z →
        (∀ x, childRequestWeight (S z x i) b s * childMass X Y j d u (v z x) F κ τ i (keep flag) ≤ U (z i)) ∧
        ENNReal.ofReal ((parentOrientations X j d owner z c i).elim 1 (fun _ => M * s)) * U (z i) ≤ V (z i)) →
    ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1))) *
      (∑' z, ∑' x, Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
        (item5VacuumPinnedWord (out z x).1) ⟨⟨r, d⟩, (out z x).2⟩) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
        ((m + 1).factorial : ℝ)⁻¹ * (∏ i, ((ord i).factorial : ℝ)) *
        (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
          ∏ i, (Real.sqrt (cΓ / ‖ζ‖) / b) ^ n i)) *
        (if tag then ∑ p, ∏ i, mass (i == p) i else ∏ i, mass false i) := by
  intro P Z v out s t ζ keep S selected ord n mass hζ hchildren
  choose U V hV hpoint using hchildren
  let Q := ENNReal.ofReal (t ^ (-engineeringDimension 0 (m + 1)))
  let coef := ENNReal.ofReal ((2 : ℝ) ^ (2 - (m + 1 : ℕ) : ℝ) *
    ((m + 1).factorial : ℝ)⁻¹ * (∏ i, ((ord i).factorial : ℝ)) *
    (((r + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ r *
      ∏ i, (Real.sqrt (cΓ / ‖ζ‖) / b) ^ n i))
  let g i := b ^ n i / (n i).factorial * s ^ (-engineeringDimension (n i) (ord i))
  let C := ‖parentNormalizer d owner‖ₑ *
    ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - r) * (c₁ / s) ^ r) *
    ∏ i, (ENNReal.ofReal (g i))⁻¹
  let row z (x : P) := Item5Observation.weightedVacuumRow X Y j F κ τ tag tags
    (item5VacuumPinnedWord (out z x).1) ⟨⟨r, d⟩, (out z x).2⟩
  let q (flag : Fin (r + 1) → Bool) (z : ∀ i, Z i) := ∏ i, V (flag i) i (z i)
  have hplain : keep false = (fun _ => True) := by funext ts; simp [keep]
  have htag : keep true = (fun ts => ∃ t' ∈ ts, t' ∈ tags) := by funext ts; simp [keep]
  have hrow (z : ∀ i, Z i) : (∑' x, row z x) ≤
      C * (if tag then ∑ p, q (fun i => i == p) z else q (fun _ => false) z) := by
    by_cases hc : selected z
    · have hit := tsum_weightedVacuumRow_inherited_le_of_chargedChildren
        X Y j d owner h c k z F tags tag u hκ hτ hb h₁ hΓ.le hM hg 1
        (fun i => U false i (z i)) (fun i => U true i (z i))
        (fun i => V false i (z i)) (fun i => V true i (z i))
        (fun x i => by simpa only [hplain] using (hpoint false i z hc).1 x)
        (fun x i => by simpa only [htag, one_mul] using (hpoint true i z hc).1 x)
        (fun i => (hpoint false i z hc).2) (fun i => (hpoint true i z hc).2)
      dsimp only at hit
      simp only [one_mul] at hit
      have hprod (p : Fin (r + 1)) :
          (∏ i, if i = p then V true i (z i) else V false i (z i)) = q (fun i => i == p) z := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = p
        · subst i
          simp
        · simpa only [ite_eq_right hi, beq_eq_false_iff_ne.mpr hi]
      rw [show (∑ p, ∏ i, if i = p then V true i (z i) else V false i (z i)) =
        ∑ p, q (fun i => i == p) z from Finset.sum_congr rfl fun p _ => hprod p] at hit
      have hg' (i : Fin (r + 1)) : b ^ (d.family.words i).length / ((d.family.words i).length).factorial *
          s ^ (-engineeringDimension (d.family.words i).length (item5AllocationSlots owner i).length) = g i :=
        congrArg (fun a : ℕ => b ^ a / a.factorial * s ^ (-engineeringDimension a (ord i))) (d.length i)
      have hC :
          (‖parentNormalizer d owner‖ₑ *
            ENNReal.ofReal ((cΓ * s) ^ (vacuumPairs d - r) * (c₁ / s) ^ r) *
            ∏ i, (ENNReal.ofReal (b ^ (d.family.words i).length / ((d.family.words i).length).factorial *
              s ^ (-engineeringDimension (d.family.words i).length (item5AllocationSlots owner i).length)))⁻¹) = C := by
        simp only [hg', C]
      exact hit.trans_eq (congrArg (· * (if tag then ∑ p, q (fun i => i == p) z else q (fun _ => false) z)) hC)
    · have hz (x : P) : row z x = 0 := by
        unfold row
        rw [weightedVacuumRow_eq_parentMass_mul_childMass X Y j d u (v z x) F κ τ tag tags]
        exact ite_eq_right hc
      simp only [hz, tsum_zero, zero_le]
  let N i := ‖ζ⁻¹ ^ (n i / 2)‖ₑ
  have hsum (flag : Fin (r + 1) → Bool) : (∑' z, q flag z) ≤
      (∏ i, N i) * ∏ i, mass (flag i) i := by
    unfold q
    rw [TiltedIsing.Impl.Tetris.ennreal_tsum_finPi_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun i _ => hV (flag i) i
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
    unfold Q
    rw [show t = s / 2 from infraredScale_succ D.shell j]
    exact inheritedVacuum_colorFactor d e he owner ζ hb hs h₁ hΓ hζ hhist
  change Q * (∑' z, ∑' x, row z x) ≤ _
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
