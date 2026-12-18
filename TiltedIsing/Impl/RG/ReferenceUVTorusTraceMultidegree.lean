-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTracePinning
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Chirality multiplicities of the opposite-source trace -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Adding one source of each chirality increases each color count by
one, with the original order of the surviving source slots preserved. -/
theorem referenceUV_oppositeSource_count_append {q : ℕ} (χ : Fin q → Bool) (ω : Bool) :
    let χ' := fun i : Fin (q+2) => Fin.addCases χ (fun j : Fin 2 => decide (j = 0)) i
    (Finset.univ.filter (fun i => χ' i = ω)).card =
      (Finset.univ.filter (fun i => χ i = ω)).card + 1 := by
  intro χ'
  calc
    _ = ∑ i : Fin (q+2), if χ' i = ω then (1 : ℕ) else 0 :=
      (Finset.sum_boole (fun i => χ' i = ω) Finset.univ).symm
    _ = _ := by
      rw [Fin.sum_univ_add]
      simp only [χ', Fin.addCases_left, Fin.addCases_right, Finset.sum_boole]
      congr 1
      rw [show (Finset.univ.filter fun j : Fin 2 => decide (j = 0) = ω).card =
        ∑ j : Fin 2, if decide (j = 0) = ω then (1 : ℕ) else 0 from
        (Finset.sum_boole (R := ℕ) (fun j : Fin 2 => decide (j = 0) = ω) Finset.univ).symm, Fin.sum_univ_two]
      cases ω <;> decide

/-- Converting labeled source order to chirality multidegree commutes
with differentiating once in each source label. -/
theorem referenceUV_labeledTrace_multidegree_factor {q : ℕ} (χ : Fin q → Bool) :
    let a := (Finset.univ.filter fun i => χ i = true).card
    let b := (Finset.univ.filter fun i => χ i = false).card
    q.choose a * ((q+2)*(q+1)) = (q+2).choose (a+1) * ((a+1)*(b+1)) := by
  intro a b
  have hq : a+b = q := by
    have h (i : Fin q) : χ i = false ↔ ¬ χ i = true := by cases χ i <;> simp
    unfold a b
    simp_rw [h]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have h₀ := Nat.choose_mul_factorial_mul_factorial (show a ≤ q by omega)
  have h₁ := Nat.choose_mul_factorial_mul_factorial (show a+1 ≤ q+2 by omega)
  rw [show q-a = b by omega] at h₀
  rw [show q+2-(a+1) = b+1 by omega, Nat.factorial_succ, Nat.factorial_succ] at h₁
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos a) (Nat.factorial_pos b))
  calc
    _ = ((q+2)*(q+1)) * (q.choose a * a.factorial * b.factorial) := by ac_rfl
    _ = (q+2).factorial := by rw [h₀, Nat.factorial_succ, Nat.factorial_succ]; ring
    _ = _ := by rw [← h₁]; ac_rfl

private theorem complexDensity_const_mul
    {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (F : X → ℂ) (hF : μ.Integrable F) (a : ℂ) :
    μ.withDensity (fun x => a * F x) (ContinuousLinearMap.mul ℝ ℂ) =
      a • μ.withDensity F (ContinuousLinearMap.mul ℝ ℂ) := by
  ext A hA
  rw [VectorMeasure.withDensity_apply (hF.const_mul a), smul_apply,
    VectorMeasure.withDensity_apply hF,
    referenceUV_pair_const_mul _ _ hF.restrict, smul_eq_mul]

private theorem complexDensity_natCast_smul
    {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) (F : X → ℂ) (hF : μ.Integrable F) (a : ℕ) :
    ((a : ℂ) • μ).withDensity F (ContinuousLinearMap.mul ℝ ℂ) =
      μ.withDensity (fun x => (a : ℂ) * F x) (ContinuousLinearMap.mul ℝ ℂ) := by
  have he : (a : ℂ) • μ = (a : ℝ) • μ := by
    ext A hA
    simp only [smul_apply, Complex.real_smul, Complex.ofReal_natCast, smul_eq_mul]
  rw [he, complexDensity_const_mul μ F hF a]
  ext A hA
  rw [VectorMeasure.withDensity_apply (hF.smul_vectorMeasure (a : ℝ)),
    VectorMeasure.restrict_smul, VectorMeasure.integral_smul_vectorMeasure,
    smul_apply, VectorMeasure.withDensity_apply hF, Complex.real_smul, Complex.ofReal_natCast, smul_eq_mul]

/-- Signed centering of the labeled trace agrees with the pinned
source-pair trace after the exact chirality multiplicities are applied.
The equality keeps the complete measures, including collisions. -/
theorem referenceUV_restoredLabeledSourceTrace_wrap_multidegree
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let χ' := fun i : Fin (q+2) => Fin.addCases χ (fun j : Fin 2 => decide (j = 0)) i
    let a := q.choose (Finset.univ.filter fun i => χ i = true).card
    let b := (q+2).choose (Finset.univ.filter fun i => χ' i = true).card
    (a : ℂ) • referenceUV_wrappedCoefficientReanchor L j (referenceUV_restoredLabeledSourceTrace L v μ) =
      referenceUV_wrappedCoefficientReanchor L j (referenceUV_torusSourcePairTrace L v χ j ((b : ℂ) • μ)) := by
  intro χ' a b
  let X := (Fin f ⊕ Fin (q+2)) → ℝ × ℝ
  let Y := (Fin f ⊕ Fin q) → ℝ × ℝ
  let P (x : X) := x ∘ referenceUV_keepSourcePair (q := q)
  let r : Y → Y := referenceUV_reanchor j
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (x : X) := v (referenceUV_sourcePairDisplacement L x)
  let c := (Finset.univ.filter fun i => χ i = true).card+1
  let d := (Finset.univ.filter fun i => χ i = false).card+1
  let k := (q+2)*(q+1)
  have hcount : b = (q+2).choose c := by
    unfold b c
    rw [referenceUV_oppositeSource_count_append χ true]
  have hfactor : (a : ℂ) * (k : ℂ) = (b : ℂ) * ((c : ℂ) * (d : ℂ)) := by
    rw [hcount]
    exact_mod_cast referenceUV_labeledTrace_multidegree_factor χ
  have hP : Measurable P := Measurable.of_eval fun _ => measurable_pi_apply _
  have hr : Measurable r := referenceUV_reanchor_measurable j
  have hF : Measurable F := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hi : μ.Integrable F := Integrable.of_bound hF.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => hK _ (Set.mem_univ _))
  let ν := μ.withDensity (fun x => (a : ℂ) * ((k : ℂ)*F x)) B
  have hν : ν = μ.withDensity (fun x => (b : ℂ) * (((c : ℂ)*(d : ℂ))*F x)) B := by
    unfold ν
    apply congrArg (fun d : X → ℂ => μ.withDensity d B)
    funext x
    rw [← mul_assoc, ← mul_assoc, hfactor]
  have hraw : (a : ℂ) • referenceUV_restoredLabeledSourceTrace L v μ = ν.map P := by
    change (a : ℂ) • ((μ.withDensity (fun x => (k : ℂ)*F x) B).map P) = _
    rw [show ν = (a : ℂ) • μ.withDensity (fun x => (k : ℂ)*F x) B from
      complexDensity_const_mul _ _ (hi.const_mul (k : ℂ)) _,
      VectorMeasure.map_smul]
  have htrace : referenceUV_torusSourcePairTrace L v χ j ((b : ℂ) • μ) = (ν.map P).map r := by
    change (((b : ℂ) • μ).withDensity (fun x => (c : ℂ)*(d : ℂ)*F x) B).map (r ∘ P) = _
    rw [complexDensity_natCast_smul _ _ (hi.const_mul ((c : ℂ)*(d : ℂ))) b, ← hν]
    ext A hA
    rw [VectorMeasure.map_apply _ (hr.comp hP) hA, VectorMeasure.map_apply _ hr hA,
      VectorMeasure.map_apply _ hP (hr hA)]
    rfl
  rw [htrace, referenceUV_wrappedCoefficientReanchor_map_reanchor L j j,
    ← hraw, referenceUV_wrappedCoefficientReanchor_smul]

end TiltedIsing.Impl.RG
