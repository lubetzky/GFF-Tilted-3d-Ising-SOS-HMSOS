-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTreeHaarMass
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! # Haar integration of a spanning-tree product difference -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

/-- In the difference of two tree-line products only the changed line
needs a defect majorant. Every other line uses the common majorant. -/
theorem referencePlanar_treeProduct_enorm_sub_le
    {I : Type*} [DecidableEq I] (S : Finset I) (T P : I → ℂ) (A D : I → ℝ≥0∞)
    (hT : ∀ i, ‖T i‖ₑ ≤ A i) (hP : ∀ i, ‖P i‖ₑ ≤ A i)
    (hD : ∀ i, ‖T i - P i‖ₑ ≤ D i) :
    ‖(∏ i ∈ S, T i) - ∏ i ∈ S, P i‖ₑ ≤
      ∑ k ∈ S, ∏ i ∈ S, if i = k then D i else A i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    rw [show T j * (∏ i ∈ S, T i) - P j * (∏ i ∈ S, P i) =
      (T j - P j) * (∏ i ∈ S, T i) + P j * ((∏ i ∈ S, T i) - ∏ i ∈ S, P i) by ring]
    refine (enorm_add_le _ _).trans ?_
    have hprod : ‖∏ i ∈ S, T i‖ₑ = ∏ i ∈ S, ‖T i‖ₑ := by
      simp only [← ofReal_norm, norm_prod,
        ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg (T i))]
    rw [enorm_mul, enorm_mul, hprod]
    have h₁ : ‖T j - P j‖ₑ * (∏ i ∈ S, ‖T i‖ₑ) ≤
        ∏ i ∈ insert j S, if i = j then D i else A i := by
      rw [Finset.prod_insert hj, ite_eq_left rfl]
      apply mul_le_mul' (hD j)
      exact Finset.prod_le_prod fun i hi => by simpa [ne_of_mem_of_not_mem hi hj] using hT i
    have h₂ : ‖P j‖ₑ * ‖(∏ i ∈ S, T i) - ∏ i ∈ S, P i‖ₑ ≤
        ∑ k ∈ S, ∏ i ∈ insert j S, if i = k then D i else A i := by
      refine (mul_le_mul' (hP j) ih).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.prod_insert hj, ite_eq_right (Ne.symm (ne_of_mem_of_not_mem hk hj))]
    exact add_le_add h₁ h₂

/-- The integral of the weighted difference of spanning-tree products
is bounded by a sum with one marked Haar mass per term. The signed
line values may depend on the entire lift. Their majorants depend
only on the individual quotient displacements. -/
theorem referencePlanar_treeProduct_sub_lintegral_le
    {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSub₂ G] [MeasurableNeg G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsAddRightInvariant] [μ.IsNegInvariant]
    (ν : Measure X) [IsFiniteMeasure ν]
    {n : ℕ} (root : Fin (n+1)) (rank : Fin (n+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (n+1) // i ≠ root} → Fin (n+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (d : {i : Fin (n+1) // i ≠ root} → X → G) (hd : ∀ i, Measurable (d i))
    (fwd : {i : Fin (n+1) // i ≠ root} → Bool)
    (A D : {i : Fin (n+1) // i ≠ root} → G → ℝ≥0∞)
    (hA : ∀ i, Measurable (A i)) (hD : ∀ i, Measurable (D i))
    (W : X → ℝ≥0∞) (hW : Measurable W)
    (T P : {i : Fin (n+1) // i ≠ root} → ((Fin (n+1) → G) × X) → ℂ) :
    let z := fun i (y : (Fin (n+1) → G) × X) =>
      if fwd i then y.1 i.val + (d i y.2 - y.1 (p i)) else y.1 (p i) + (d i y.2 - y.1 i.val)
    (∀ i y, ‖T i y‖ₑ ≤ A i (z i y)) →
    (∀ i y, ‖P i y‖ₑ ≤ A i (z i y)) →
    (∀ i y, ‖T i y - P i y‖ₑ ≤ D i (z i y)) →
    (∫⁻ y, W y.2 * ‖(∏ i, T i y) - ∏ i, P i y‖ₑ
      ∂(Measure.pi (fun _ : Fin (n+1) => μ)).prod ν) ≤
      ∑ k : {i : Fin (n+1) // i ≠ root}, (∫⁻ x, W x ∂ν) *
        (μ Set.univ * ∏ i, ∫⁻ u, (if i = k then D i u else A i u) ∂μ) := by
  classical
  intro z hT hP hdefect
  let I := {i : Fin (n+1) // i ≠ root}
  let F (k i : I) (u : G) := if i = k then D i u else A i u
  have hF (k i : I) : Measurable (F k i) := by
    by_cases hi : i = k <;> simp [F, hi, hA, hD]
  let J (k : I) (y : (Fin (n+1) → G) × X) := W y.2 * ∏ i : I, F k i (z i y)
  have hz (i : I) : Measurable (z i) := by
    have hchild : Measurable (fun y : (Fin (n+1) → G) × X => y.1 i.val) :=
      (measurable_pi_apply i.val).comp measurable_fst
    have hparent : Measurable (fun y : (Fin (n+1) → G) × X => y.1 (p i)) :=
      (measurable_pi_apply (p i)).comp measurable_fst
    have hoff : Measurable (fun y : (Fin (n+1) → G) × X => d i y.2) :=
      (hd i).comp measurable_snd
    by_cases hf : fwd i = true
    · simpa only [z, hf, ite_true, Pi.add_def, Pi.sub_def] using hchild.add (hoff.sub hparent)
    · simpa only [z, hf, Bool.false_eq_true, ite_false, Pi.add_def, Pi.sub_def] using hparent.add (hoff.sub hchild)
  have hJ (k : I) : Measurable (J k) :=
    (hW.comp measurable_snd).mul
      (Finset.measurable_prod _ fun i _ => (hF k i).comp (hz i))
  calc
    _ ≤ ∫⁻ y, ∑ k : I, J k y ∂(Measure.pi (fun _ : Fin (n+1) => μ)).prod ν := by
      apply lintegral_mono
      intro y
      simp only [J, ← Finset.mul_sum]
      apply mul_le_mul' le_rfl
      exact referencePlanar_treeProduct_enorm_sub_le Finset.univ _ _ _ _
        (fun i => hT i y) (fun i => hP i y) (fun i => hdefect i y)
    _ = _ := by
      rw [lintegral_finsetSum _ fun k _ => hJ k]
      apply Finset.sum_congr rfl
      intro k _
      let e (i : I) (x : X) := if fwd i then d i x else -d i x
      let F' (i : I) (u : G) := if fwd i then F k i u else F k i (-u)
      have he (i : I) : Measurable (e i) := by
        by_cases hf : fwd i = true
        · simpa only [e, hf, ite_true] using hd i
        · simpa only [e, hf, Bool.false_eq_true, ite_false, Pi.neg_def] using (hd i).neg
      have hF' (i : I) : Measurable (F' i) := by
        by_cases hf : fwd i = true
        · simpa only [F', hf, ite_true] using hF k i
        · simpa only [F', hf, Bool.false_eq_true, ite_false, Function.comp_def] using (hF k i).comp measurable_neg
      have hf (i : I) (y : (Fin (n+1) → G) × X) :
          F k i (z i y) = F' i (y.1 i.val + (e i y.2 - y.1 (p i))) := by
        by_cases hi : fwd i = true
        · simp only [z, F', e, hi, ite_true]
        · simp only [z, F', e, hi, Bool.false_eq_true, ite_false]
          congr 1
          rw [neg_add_rev, neg_sub, sub_neg_eq_add]
          abel
      have hm (i : I) : (∫⁻ u, F' i u ∂μ) = ∫⁻ u, F k i u ∂μ := by
        by_cases hi : fwd i = true
        · simp only [F', hi, ite_true]
        · simpa only [F', hi, Bool.false_eq_true, ite_false] using
            (Measure.measurePreserving_neg μ).lintegral_comp (hF k i)
      simp only [J, hf]
      rw [referenceUV_rootedTree_haarMass_with_weight μ ν root rank hr p hp e he F' hF' W hW]
      simp only [hm, F]

end TiltedIsing.Impl.RG
