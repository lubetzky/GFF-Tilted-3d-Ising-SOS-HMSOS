-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchActivity

import TiltedIsing.Impl.RG.CoefficientRgEndpointScaleShift
import Mathlib.Tactic

/-! # The absolute label activity of a sourced vacuum child -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- At a fixed ordered source word, this absolute label slice sums the
field positions and places the full jet power on the child. -/
@[expose] noncomputable def item5VacuumSourceLabelSlice (U : SourceWord → Raw)
    (s : ℝ) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) : ENNReal :=
  ∑' x : Fin n → Pt, ENNReal.ofReal (s ^ jetWordOrder a) * ‖U e n a x‖ₑ

/-- Selecting the given ordered word from the joint endpoint budget pays
all absolute field positions at that word. The source radius is extracted
at the full source order and only the field jets and degree weights are
retained in the label activity. -/
theorem item5_vacuumSourceLabelActivity_le_of_endpointMass
    (U : SourceWord → Raw) {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge)
    {κ b s ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hρ : 0 < ρ)
    {C : ENNReal} (hC : item5EndpointMass U κ b s ρ ≤ C) :
    (∑' n : ℕ, ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2) * s ^ (m + 1)) *
      ∑ a, item5VacuumSourceLabelSlice U s (List.ofFn e) (n + 2) a) ≤
      C / ENNReal.ofReal (ρ ^ (m + 1)) := by
  let W (n : ℕ) := jointSectorMass U κ b s n m
  have hn (n : ℕ) :
      ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2) * s ^ (m + 1)) *
        ∑ a, item5VacuumSourceLabelSlice U s (List.ofFn e) (n + 2) a ≤ W (n + 2) := by
    let y := anchor (e 0)
    let v : {v : Fin (m + 1) → CoefficientRgEdge // anchor (v 0) = y} := ⟨e, rfl⟩
    let L (l : Fin (n + 2) → JetLeg) :=
      ∑' x : Fin (n + 2) → Pt,
        ENNReal.ofReal (‖U (List.ofFn e) (n + 2) l x‖ *
          (b ^ (n + 2) / ((n + 2).factorial : ℝ)) * s ^ (-engineeringDimension (n + 2) (m + 1)) *
          s ^ jetWordOrder l * Real.exp (κ * conditionalRGPositionTreeLength s
            (Fin.append x (anchor ∘ e))))
    unfold W jointSectorMass
    refine le_iSup_of_le y ((le_trans ?_ (ENNReal.le_tsum v)))
    change _ ≤ ∑' l, L l
    have hsum : (∑' l, L l) = ∑ l, L l := tsum_fintype L
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    unfold L
    unfold item5VacuumSourceLabelSlice
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    let f := n + 2
    let d := sineBranchDegreeWeight b s f
    let p := conditionalRGPositionTreeLength s (Fin.append x (anchor ∘ e))
    have hd : 0 ≤ d := by unfold d sineBranchDegreeWeight; positivity
    have hm : 0 ≤ s ^ (m + 1) := pow_nonneg hs.le _
    have hj : 0 ≤ s ^ jetWordOrder l := pow_nonneg hs.le _
    have he : 1 ≤ Real.exp (κ * p) :=
      Real.one_le_exp (mul_nonneg hκ (conditionalRGPositionTreeLength_nonneg s _))
    have hp : d * s ^ (m + 1) =
        b ^ f / (f.factorial : ℝ) * s ^ (-engineeringDimension f (m + 1)) := by
      unfold d sineBranchDegreeWeight
      rw [← Real.rpow_natCast s (m + 1)]
      rw [show -engineeringDimension f (m + 1) = (f : ℝ) / 2 - 2 + ((m + 1 : ℕ) : ℝ) by
        unfold engineeringDimension
        ring, Real.rpow_add hs]
      ring
    change ENNReal.ofReal (d * s ^ (m + 1)) *
      (ENNReal.ofReal (s ^ jetWordOrder l) * ‖U (List.ofFn e) f l x‖ₑ) ≤
      ENNReal.ofReal (‖U (List.ofFn e) f l x‖ * (b ^ f / (f.factorial : ℝ)) *
        s ^ (-engineeringDimension f (m + 1)) * s ^ jetWordOrder l * Real.exp (κ * p))
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hj, ← ENNReal.ofReal_mul (mul_nonneg hd hm)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (‖U (List.ofFn e) f l x‖ * (d * s ^ (m + 1)) * s ^ jetWordOrder l) := by ring
      _ ≤ (‖U (List.ofFn e) f l x‖ * (d * s ^ (m + 1)) * s ^ jetWordOrder l) * Real.exp (κ * p) :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg hd hm)) hj) he
      _ = _ := by rw [hp]; ring
  refine (ENNReal.tsum_le_tsum hn).trans ?_
  refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + 2)
    (fun _ _ h => Nat.add_right_cancel h) W).trans ?_
  let ρm := ENNReal.ofReal (ρ ^ (m + 1))
  have hρm : ρm ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hρ _)).ne'
  apply (ENNReal.le_div_iff_mul_le (Or.inl hρm) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm]
  exact (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (ρ ^ (k + 1)) *
    ∑' n : ℕ, jointSectorMass U κ b s n k) m).trans hC

/-- The positive-source slice fits the same complete-label activity used
by the vacuum color count. -/
theorem item5_vacuumSourceActivity_le_of_endpointMass
    (U : SourceWord → Raw) {m : ℕ} (e : Fin (m + 1) → CoefficientRgEdge)
    {κ b s ρ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b) (hs : 0 < s) (hρ : 0 < ρ)
    {C : ENNReal} (hC : item5EndpointMass U κ b s ρ ≤ C) :
    wickSineLabelActivity b s (fun n a =>
      s ^ (m + 1) * (item5VacuumSourceLabelSlice U s (List.ofFn e) n a).toReal) ≤
      C / ENNReal.ofReal (ρ ^ (m + 1)) := by
  let A (n : ℕ) (a : Fin n → JetLeg) := item5VacuumSourceLabelSlice U s (List.ofFn e) n a
  let g := s ^ (m + 1)
  have hg : 0 ≤ g := pow_nonneg hs.le _
  rw [wickSineLabelActivity_eq_degreeWeights_of_nonneg b s _ hb hs
    (fun _ _ => mul_nonneg hg ENNReal.toReal_nonneg)]
  refine (ENNReal.tsum_le_tsum (g := fun n : ℕ =>
    ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2) * g) * ∑ a, A (n + 2) a) (fun n => ?_)).trans
    (item5_vacuumSourceLabelActivity_le_of_endpointMass U e hκ hb hs hρ hC)
  change ENNReal.ofReal (sineBranchDegreeWeight b s (n + 2) *
    ∑ a, g * (A (n + 2) a).toReal) ≤ _
  rw [← Finset.mul_sum, ← mul_assoc, ENNReal.ofReal_mul (show 0 ≤ sineBranchDegreeWeight b s
    (n + 2) * g by unfold sineBranchDegreeWeight; positivity),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
  exact mul_le_mul_right (Finset.sum_le_sum fun _ _ => ENNReal.ofReal_toReal_le) _

/-- The absolute masked tuple sum at one degree is exactly the sum of its
disjoint retained label slices. This supplies the absolute-root input
in the regular vacuum history estimate. -/
theorem item5_vacuumSourceMaskedSlice_sum
    (U : SourceWord → Raw) (s : ℝ) (hs : 0 < s) (e : SourceWord) (n : ℕ)
    (mask : (Fin n → JetLeg) → Prop)
    (hfin : (∑ a, item5VacuumSourceLabelSlice U s e n a) < ⊤) :
    let K (l : Fin n → JetLeg) (x : Fin n → Pt) :=
      (s : ℂ) ^ jetWordOrder l * (if mask l then U e n l x else 0)
    let f (z : Fin n → JetLeg × Pt) := ‖K (Prod.fst ∘ z) (Prod.snd ∘ z)‖
    Summable f ∧ (∑' z, f z) =
      (∑ a, if mask a then item5VacuumSourceLabelSlice U s e n a else 0).toReal := by
  intro K f
  let E := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => JetLeg) (fun _ => Pt)
  let A (a : Fin n → JetLeg) := if mask a then item5VacuumSourceLabelSlice U s e n a else 0
  have hsplit : (∑' z, ENNReal.ofReal (f z)) = ∑ a, A a := by
    rw [← E.symm.tsum_eq, ENNReal.tsum_prod', tsum_fintype]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : mask a
    · simp only [A, ite_eq_left h, item5VacuumSourceLabelSlice]
      apply tsum_congr
      intro x
      change ENNReal.ofReal ‖K a x‖ = _
      unfold K
      simp only [ite_eq_left h, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs, ENNReal.ofReal_mul (pow_nonneg hs.le _), ofReal_norm]
    · have hzero (x : Fin n → Pt) : ENNReal.ofReal (f (E.symm (a, x))) = 0 := by
        change ENNReal.ofReal ‖K a x‖ = 0
        simp only [K, ite_eq_right h, mul_zero, norm_zero, ENNReal.ofReal_zero]
      simp only [hzero, tsum_zero, A, ite_eq_right h]
  have hsum : (∑' z, ENNReal.ofReal (f z)) < ⊤ := by
    rw [hsplit]
    refine lt_of_le_of_lt (Finset.sum_le_sum fun a _ => ?_) hfin
    unfold A
    split <;> first | exact le_rfl | exact zero_le
  have hsummable := (ENNReal.summable_toReal hsum.ne).congr
    (fun z => ENNReal.toReal_ofReal (norm_nonneg _))
  refine ⟨hsummable, ?_⟩
  have htotal := (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsummable).trans hsplit
  rw [← htotal, ENNReal.toReal_ofReal (tsum_nonneg fun _ => norm_nonneg _)]

end TiltedIsing.Impl.RG.Packet3
