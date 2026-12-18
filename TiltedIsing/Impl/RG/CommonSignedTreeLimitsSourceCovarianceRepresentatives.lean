-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceCovarianceTail
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceFiniteRepresentatives

import all TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceJointFiniteHead
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # Simultaneous finite approximation of complete covariance lines -/

public section

open Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Packet3

private theorem covarianceLine_displacement_finite {s : ℝ} (hs : 0 < s) (R : ℝ) :
    Set.Finite {x : Pt | Real.sqrt (s * ‖rgIntegerDisplacement x‖) < R} := by
  let N := ⌈R ^ 2 / s⌉₊
  refine (Set.finite_Icc ((0 : ℤ) - N, (0 : ℤ) - N) ((0 : ℤ) + N, (0 : ℤ) + N)).subset ?_
  intro x hx
  have hSq : s * ‖rgIntegerDisplacement x‖ ≤ R ^ 2 :=
    ((Real.sqrt_le_iff).mp hx.le).2
  have hn := (le_div_iff₀ hs).mpr (by simpa only [mul_comm s] using hSq)
  have hN : ‖rgIntegerDisplacement (x - 0)‖ ≤ (N : ℝ) := by
    rw [sub_zero]
    exact hn.trans (Nat.le_ceil _)
  exact displacement_in_box hN

/-- All complete line slots are approximated by the same representatives.
Slots can record a visited shell, two external jet labels and two sine axes.
The line values are the signed, complete fibers before the norm. -/
theorem covarianceLine_exists_finite_representatives_of_wide_mass
    {X I : Type*} [Fintype I] (U : Set X)
    (f : X → I → Pt → ℂ) (s : I → ℝ) (hs : ∀ i, 0 < s i)
    {κ κWide B : ℝ} (hκ : κ < κWide) (hB₀ : 0 ≤ B)
    (hB : ∀ x ∈ U, ∀ i,
      (∑' y, ENNReal.ofReal (‖f x i y‖ * jetKernelOneStepLineWeight κWide (s i) y)) ≤
        ENNReal.ofReal B)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ T : Set X, T ⊆ U ∧ T.Finite ∧ ∀ x ∈ U, ∃ z ∈ T, ∀ i,
      (∑' y, ENNReal.ofReal (‖f x i y - f z i y‖ * jetKernelOneStepLineWeight κ (s i) y)) <
        ENNReal.ofReal ε := by
  classical
  let W (x : X) (v : Σ i : I, Pt) := f x v.1 v.2 *
    (jetKernelOneStepLineWeight κ (s v.1) v.2 : ℂ)
  have hNorm (x : X) (i : I) (y : Pt) :
      ‖W x ⟨i, y⟩‖ = ‖f x i y‖ * jetKernelOneStepLineWeight κ (s i) y := by
    change ‖f x i y * (jetKernelOneStepLineWeight κ (s i) y : ℂ)‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (show 0 ≤ jetKernelOneStepLineWeight κ (s i) y from Real.exp_nonneg _)]
  have hBound (x : X) (hx : x ∈ U) (v : Σ i : I, Pt) : ‖W x v‖ ≤ B := by
    obtain ⟨i, y⟩ := v
    rw [hNorm]
    have hm : jetKernelOneStepLineWeight κ (s i) y ≤ jetKernelOneStepLineWeight κWide (s i) y :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ.le (Real.sqrt_nonneg _))
    have hpoint : ENNReal.ofReal (‖f x i y‖ * jetKernelOneStepLineWeight κ (s i) y) ≤ ENNReal.ofReal B :=
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hm (norm_nonneg _))).trans
        ((ENNReal.le_tsum (f := fun z => ENNReal.ofReal
          (‖f x i z‖ * jetKernelOneStepLineWeight κWide (s i) z)) y).trans (hB x hx i))
    exact (ENNReal.ofReal_le_ofReal_iff hB₀).mp hpoint
  have hTail (η : ℝ) (hη : 0 < η) : ∃ H : Finset (Σ i : I, Pt), ∀ x ∈ U,
      (∑' v : {v // v ∉ H}, ENNReal.ofReal ‖W x v.val‖) ≤ ENNReal.ofReal η := by
    let C : ℝ := Fintype.card I
    have hTailReal : Tendsto (fun R : ℝ => (C * B) * Real.exp (-(κWide - κ) * R)) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hκ)).2 tendsto_id)).const_mul (C * B)
      simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using h
    obtain ⟨R, hR⟩ := (tendsto_order.mp hTailReal).2 η hη |>.exists
    let S (i : I) := (covarianceLine_displacement_finite (hs i) R).toFinset
    let H := Finset.univ.sigma S
    refine ⟨H, ?_⟩
    intro x hx
    let J := Σ i : I, {y : Pt // R ≤ Real.sqrt (s i * ‖rgIntegerDisplacement y‖)}
    let E : {v // v ∉ H} → J := fun v => ⟨v.val.1, ⟨v.val.2, le_of_not_gt (by
      intro h
      exact v.property (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, by simpa only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using h⟩))⟩⟩
    have he : Function.Injective E := by
      intro u v h
      exact Subtype.ext (congrArg (fun w : J => (⟨w.1, w.2.val⟩ : Σ i : I, Pt)) h)
    let m : J → ENNReal := fun v => ENNReal.ofReal ‖W x ⟨v.1, v.2.val⟩‖
    calc
      _ ≤ ∑' v : J, m v := ENNReal.tsum_comp_le_tsum_of_injective he m
      _ = ∑ i : I, ∑' y : {y : Pt // R ≤ Real.sqrt (s i * ‖rgIntegerDisplacement y‖)},
          ENNReal.ofReal ‖W x ⟨i, y.val⟩‖ := by rw [ENNReal.tsum_sigma', tsum_fintype]
      _ ≤ ∑ _ : I, ENNReal.ofReal (Real.exp (-(κWide - κ) * R)) * ENNReal.ofReal B := by
        apply Finset.sum_le_sum
        intro i _
        simp only [hNorm]
        exact covarianceLine_tail_le_of_spatialReserve hκ.le (f x i) _ (hB x hx i)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        simpa only [C, Finset.card_univ, mul_assoc, mul_left_comm, mul_comm] using hR.le
  obtain ⟨T, hT, hFinite, hNet⟩ :=
    exists_finite_representatives_of_uniform_coefficient_tails U W B hBound hTail ε hε
  refine ⟨T, hT, hFinite, ?_⟩
  intro x hx
  obtain ⟨z, hz, hDist⟩ := hNet x hx
  refine ⟨z, hz, fun i => ?_⟩
  have hEmb : Function.Injective (fun y : Pt => (⟨i, y⟩ : Σ i : I, Pt)) := by
    intro a b h
    exact congrArg Sigma.snd h
  calc
    _ = ∑' y : Pt, ENNReal.ofReal ‖W x ⟨i, y⟩ - W z ⟨i, y⟩‖ := by
      apply tsum_congr
      intro y
      rw [show W x ⟨i, y⟩ - W z ⟨i, y⟩ =
        (f x i y - f z i y) * (jetKernelOneStepLineWeight κ (s i) y : ℂ) from (sub_mul ..).symm,
        norm_mul, Complex.norm_real, jetKernelOneStepLineWeight,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
    _ ≤ ∑' v : Σ i : I, Pt, ENNReal.ofReal ‖W x v - W z v‖ :=
      ENNReal.tsum_comp_le_tsum_of_injective hEmb (fun v => ENNReal.ofReal ‖W x v - W z v‖)
    _ < _ := hDist

end TiltedIsing.Impl.RG.Packet3
