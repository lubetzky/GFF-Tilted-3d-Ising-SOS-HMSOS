-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence
import Mathlib.Tactic

/-! # The first two source orders and their common endpoint reserve -/

@[expose] public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Keep the one- and two-source endpoints in their original word order.
Each source occurrence supplies one factor of the common scale. -/
noncomputable def routeBSourceEndpoint (ell : ℂ) (U : PosWord → Raw) : PosWord → Raw :=
  fun e n a x => if e.2.length ≤ 1 then ell ^ (e.2.length + 1) * U e n a x else 0

/-- The support, alternating, source permutation and translation laws survive
the same length cutoff and scalar on every ordered source word. -/
theorem routeBSourceEndpoint_laws {D : KernelChart} (ell : ℂ) {U : PosWord → Raw}
    (hLaw : SourceLaw U) (hSym : KernelChart.sourceSymmetry U)
    (hTrans : SourceTranslation D.p U) :
    SourceLaw (routeBSourceEndpoint ell U) ∧
      KernelChart.sourceSymmetry (routeBSourceEndpoint ell U) ∧
      SourceTranslation D.p (routeBSourceEndpoint ell U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e n a x
    obtain ⟨ha, hb⟩ := hLaw e n a x
    by_cases he : e.2.length ≤ 1
    · refine ⟨fun σ => ?_, fun h => ?_⟩
      · simp only [routeBSourceEndpoint, ite_eq_left he, ha σ]
        ring
      · simp only [routeBSourceEndpoint, ite_eq_left he, hb h, mul_zero]
    · simp [routeBSourceEndpoint, he]
  · intro m e π
    funext n a x
    have h := congrFun (congrFun (congrFun (hSym m e π) n) a) x
    simp only [routeBSourceEndpoint, List.length_ofFn, h]
  · intro m e f t ht n a x
    simp only [routeBSourceEndpoint, List.length_ofFn, hTrans m e f t ht n a x]
    split_ifs <;> ring

private theorem routeBSourceEndpoint_norm_le (ell : ℂ) (hEll : ‖ell‖ ≤ 1)
    (U : PosWord → Raw) (e : SourceWord) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖Item5Expansion.positiveWords (routeBSourceEndpoint ell U) e n a x‖ ≤
      ‖ell‖ * ‖Item5Expansion.positiveWords U e n a x‖ := by
  cases e with
  | nil => simp [Item5Expansion.positiveWords]
  | cons f fs =>
    simp only [Item5Expansion.positiveWords, routeBSourceEndpoint]
    split_ifs with h
    · rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hEll)
    · simp only [norm_zero]
      positivity

/-- The scaled mass is at most one factor of the source scale times the
original mass at the same wide degree price. -/
theorem routeBSourceEndpoint_mass_le (ell : ℂ) (hEll : ‖ell‖ ≤ 1) (U : PosWord → Raw)
    {κ b s ρ : ℝ} (hb : 0 ≤ b) (hs : 0 < s) :
    item5EndpointMass (Item5Expansion.positiveWords (routeBSourceEndpoint ell U)) κ b s ρ ≤
      ENNReal.ofReal ‖ell‖ * item5EndpointMass (Item5Expansion.positiveWords U) κ b s ρ := by
  let q := ENNReal.ofReal ‖ell‖
  unfold item5EndpointMass
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m => ?_
  rw [mul_left_comm q, ← ENNReal.tsum_mul_left (a := q)]
  refine mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
  unfold jointSectorMass
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun y => ?_
  simp only [← ENNReal.tsum_mul_left (a := q)]
  refine ENNReal.tsum_le_tsum fun e => ENNReal.tsum_le_tsum fun a =>
    ENNReal.tsum_le_tsum fun x => ?_
  dsimp only [q]
  rw [← ENNReal.ofReal_mul (norm_nonneg ell)]
  apply ENNReal.ofReal_le_ofReal
  have h := routeBSourceEndpoint_norm_le ell hEll U (List.ofFn e.val) n a x
  rw [← mul_assoc ‖ell‖, ← mul_assoc ‖ell‖, ← mul_assoc ‖ell‖, ← mul_assoc ‖ell‖]
  gcongr

open Item5PrimitivePrefix in
/-- With unit scale the length cutoff leaves the full prescribed connected
output unchanged at source orders one and two. The allocation sees only
sublists even for two copies of the same edge. -/
theorem routeBSourceEndpoint_connectedOutput_one {D : KernelChart}
    (X : Item5PrescribedExpansion D) (j : ℕ) (e : SourceWord) (he : e.length ≤ 2) :
    ({X with initial := routeBSourceEndpoint 1 X.initial} : Item5PrescribedExpansion D).connectedOutput j e = X.connectedOutput j e := by
  let Y : Item5PrescribedExpansion D := {X with initial := routeBSourceEndpoint 1 X.initial}
  change Y.connectedOutput j e = _
  have ho (t : ℕ) : Y.toPrimitive.ordinaryPrefix t = X.toPrimitive.ordinaryPrefix t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [Item5PrimitivePrefix.ordinaryPrefix, ih]
      rfl
  have hState (t : ℕ) : Y.toPrimitive.state t = X.toPrimitive.state t :=
    Prod.ext rfl (ho t)
  have hSource (t : ℕ) : Y.toPrimitive.source t = X.toPrimitive.source t := rfl
  have hPrepared (t : ℕ)
      (h : ∀ p : PosWord, (p.1 :: p.2).Sublist e →
        Y.toPrimitive.sourcePrefix t p = X.toPrimitive.sourcePrefix t p)
      (f : SourceWord) (hf : f.Sublist e) :
        Y.toPrimitive.sourcePrepared t f = X.toPrimitive.sourcePrepared t f := by
    cases f with
    | nil => simp only [sourcePrepared, hState, KernelChart.sourceInput]
    | cons a as =>
      simp only [sourcePrepared, hState, hSource, KernelChart.sourceInput, h (a, as) hf]
  have hc {r : ℕ} (w : SourceWord) (U V : SourceWord → Raw) (R : (Fin r → Raw) → ℂ)
      (h : ∀ f : SourceWord, f.Sublist w → U f = V f) :
      allocate w U R = allocate w V R := by
    unfold allocate
    congr 1
    apply Finset.sum_congr rfl
    intro owner _
    simp only [h _ (item5_subword_sublist w owner _)]
  have hp (t : ℕ) : ∀ p : PosWord, (p.1 :: p.2).Sublist e →
      Y.toPrimitive.sourcePrefix t p = X.toPrimitive.sourcePrefix t p := by
    induction t with
    | zero =>
      intro p hp
      have h := hp.length_le.trans he
      simp only [List.length_cons] at h
      change routeBSourceEndpoint 1 X.initial p = X.initial p
      funext n a x
      simp [routeBSourceEndpoint, show p.2.length ≤ 1 by omega]
    | succ t ih =>
      have hU := hPrepared t ih
      intro p hp
      have hField : orderedField (Y.toPrimitive.paired t) (Y.toPrimitive.sourcePrepared t)
            (p.1 :: p.2) =
          orderedField (X.toPrimitive.paired t) (X.toPrimitive.sourcePrepared t) (p.1 :: p.2) := by
        have hPair : Y.toPrimitive.paired t = X.toPrimitive.paired t := rfl
        funext n a x
        simp only [orderedField, hPair, hU _ hp,
          hc _ _ _ _ (fun f hf => hU f (hf.trans hp))]
      simp only [Item5PrimitivePrefix.sourcePrefix]
      exact congrArg (fun J => if p.2 = [] then D.sourceR (t + 1) p.1 J else J) hField
  have hU := hPrepared j (hp j)
  have hPair : Y.toPrimitive.paired j = X.toPrimitive.paired j := rfl
  simp only [Item5PrescribedExpansion.connectedOutput, connectedScalar, hPair, hc _ _ _ _ hU]

end TiltedIsing.Impl.RG.Packet3
