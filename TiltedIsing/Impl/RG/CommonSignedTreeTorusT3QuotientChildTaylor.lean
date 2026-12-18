-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3QuotientChildSum
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Taylor readout before exterior collection at a finite quotient vertex -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The Taylor coefficient of the independently supplied analytic
child at its ordered absolute quotient slots. -/
@[expose] noncomputable def physicalT3QuotientTaylorChild
    {B X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (c : B → X → ℂ) (x₀ : B) (direction : CoefficientRgEdge → B)
    (w : SourceWord) (v : X) : ℂ :=
  (w.length.factorial : ℂ)⁻¹ * sourceDirectionalDerivative (w.map direction) (fun t => c t v) x₀

private theorem allocatedDirections_eq_childWord {B : Type*} {s : ℕ}
    (w : SourceWord) (direction : CoefficientRgEdge → B) (f : Fin w.length → Fin s) (i : Fin s) :
    sourceAllocatedDirections f (direction ∘ w.get) i = (subword w f i).map direction := by
  simp only [sourceAllocatedDirections, subword, List.ofFn_eq_map, List.filterMap_map,
    List.map_filterMap]
  congr 1
  funext j
  by_cases h : f j = i <;> simp [h]

private theorem derivative_prod_childWord {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {s : ℕ} (c : Fin s → B → ℂ) {x₀ : B} (hc : ∀ i, AnalyticAt ℂ (c i) x₀)
    (w : SourceWord) (direction : CoefficientRgEdge → B) :
    iteratedFDeriv ℂ w.length (fun t => ∏ i, c i t) x₀ (direction ∘ w.get) =
      ∑ f : Fin w.length → Fin s, (∏ i, ((subword w f i).length.factorial : ℂ)) *
        ∏ i, physicalT3QuotientTaylorChild (fun t (_ : Unit) => c i t) x₀ direction (subword w f i) () := by
  rw [iteratedFDeriv_prod_eq_sourceAllocations c hc]
  apply Finset.sum_congr rfl
  intro f _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hfac : ((subword w f i).length.factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [allocatedDirections_eq_childWord, physicalT3QuotientTaylorChild, ← mul_assoc,
    mul_inv_cancel₀ hfac, one_mul]

/-- At a fixed quotient window, labelled Taylor differentiation of
the finite multilinear evaluator allocates the original ordered word at
every child. The identity includes the original alternating coefficient
and keeps the selected positions finite on both sides. -/
theorem physicalT3FiniteQuotientContraction_eq_taylor {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Γ : AddSubgroup (ℤ × ℤ)) {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (S : Finset (Fin (q + q) → JetLeg × Q[Γ]))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (c : (i : Fin (s + 1)) → B → (Fin (a.words i).length → JetLeg × Q[Γ]) → ℂ)
    (x₀ : B) (direction : CoefficientRgEdge → B)
    (hc : ∀ i v, AnalyticAt ℂ (fun t => c i t v) x₀)
    (word : SourceWord) (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :
    (word.length.factorial : ℂ)⁻¹ * iteratedFDeriv ℂ word.length
        (fun t => physicalT3FiniteQuotientContraction Γ a [] S g (fun i _ v => c i t v) α x)
        x₀ (direction ∘ word.get) =
      physicalT3FiniteQuotientContraction Γ a word S g
        (fun i => physicalT3QuotientTaylorChild (c i) x₀ direction) α x := by
  let A := Equiv.Perm (Fin n) × ↥S
  let y (p : A) := jetKernelOneStepOccurrences p.2.val (α ∘ p.1) (x ∘ p.1)
  let child (p : A) (i : Fin (s + 1)) (j : Fin (a.words i).length) := y p ((a.words i).get j)
  let amp (p : A) := ((s + 1).factorial : ℂ)⁻¹ *
    ((p.1.sign : ℂ) * (n.factorial : ℂ)⁻¹) * jetKernelOneStepDatumNormalization a *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g p.2.val)
  let h (p : A) (t : B) : ℂ := ∏ i, c i t (child p i)
  let f (p : A) (t : B) : ℂ := amp p • h p t
  have hfun : (fun t => physicalT3FiniteQuotientContraction Γ a [] S g
      (fun i _ v => c i t v) α x) = fun t => ∑ p : A, f p t := by
    funext t
    unfold physicalT3FiniteQuotientContraction jetKernelOneStepAlternating
    simp only [List.length_nil, Nat.factorial_zero, Nat.cast_one, mul_one,
      Fintype.sum_unique, subword, List.ofFn_zero, List.filterMap_nil,
      Finset.prod_const_one, one_mul, jetKernelOneStepFiniteContraction_apply,
      ← Finset.sum_coe_sort S]
    simp_rw [Finset.mul_sum]
    change _ = ∑ p : Equiv.Perm (Fin n) × ↥S, f p t
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro v _
    unfold f amp h child y jetKernelOneStepInputProduct
    simp only [smul_eq_mul]
    ring
  have ha (p : A) : AnalyticAt ℂ (h p) x₀ :=
    Finset.univ.analyticAt_fun_prod (fun i _ => hc i (child p i))
  have hf (p : A) : AnalyticAt ℂ (f p) x₀ :=
    (ha p).const_smul (c := amp p)
  rw [hfun, iteratedFDeriv_fun_sum_apply (fun p _ => (hf p).contDiffAt)]
  simp only [ContinuousMultilinearMap.sum_apply, Finset.mul_sum]
  have hd (p : A) : iteratedFDeriv ℂ word.length (f p) x₀ (direction ∘ word.get) =
      amp p * ∑ owner : Fin word.length → Fin (s + 1),
      (∏ i, ((subword word owner i).length.factorial : ℂ)) *
        ∏ i, physicalT3QuotientTaylorChild (c i) x₀ direction (subword word owner i) (child p i) := by
    unfold f
    rw [iteratedFDeriv_const_smul_apply' (ha p).contDiffAt]
    simp only [smul_apply, smul_eq_mul]
    exact congrArg (fun z : ℂ => amp p * z) (derivative_prod_childWord _
      (fun i => hc i (child p i)) word direction)
  simp_rw [hd, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold physicalT3FiniteQuotientContraction jetKernelOneStepAlternating
  simp only [jetKernelOneStepFiniteContraction_apply, A, Fintype.sum_prod_type,
    ← Finset.sum_coe_sort S]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro v _
  unfold amp child y jetKernelOneStepInputProduct
  rw [mul_inv_rev]
  ring

end TiltedIsing.Impl.RG.Packet3

