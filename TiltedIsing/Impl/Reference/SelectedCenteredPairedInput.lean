-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import Mathlib.Tactic

/-! # The selected shell-zero input paired by ordinary orders -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG
open GMT20Parameters TwoBlock

/-- One bare-coupling order of the shell-zero input as a sum
of its restored ordered words. The signed kinetic subtraction enters
at the first index with the same field division. -/
@[expose] noncomputable def nativeCenteredZeroPairedOrder
    (c L T : ℝ) [Fact (0 < T)] (a z γ : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (r : ℕ) : Alg (irDim c L) :=
  (∑ f ∈ Finset.range (4*irDim c L+1), if hf : 2 ≤ f then
    ((1+z)⁻¹ ^ (f/2) * γ^(r+1)) •
      ∑ β, nativeCenteredPairedWord c L T a β (U f hf β (r+1))
    else 0) -
  if r = 0 then (1+z)⁻¹ • ∑ ω, nativeCenteredPairedWord c L T a
    (fun i => (decide (ω = 1), i = 0)) (K ω) else 0

/-- The paired order agrees with the native restored ordinary test
and the localized kinetic test on every exterior coordinate of degree
at least two. -/
theorem nativeCenteredZeroPairedOrder_coord
    (c L T : ℝ) [Fact (0 < T)] (a z γ : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (r : ℕ) (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card) :
    let ordinary :=
      γ^(r+1) * ∑ β, ∫ᵛ y, packet7C3WardRetainedTest c L T a u β
        (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U u.card hu β (r+1))]
    let kinetic := ∑ ω : ℤˣ, ∫ᵛ y, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => packet7C3RetainedPositionProbe c L T a (decide (ω = 1), i = 0) (y (.inl i))))
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (K ω)]
    (basis _).coord u (nativeCenteredZeroPairedOrder c L T a z γ U K r) =
      (1+z)⁻¹ ^ (u.card/2) * (ordinary - if r = 0 then kinetic else 0) := by
  classical
  intro ordinary kinetic
  let b := basis (irDim c L)
  have hsmall : u.card < 4*irDim c L+1 :=
    Nat.lt_succ_of_le (by simpa using Finset.card_le_univ u)
  have hOff {f : ℕ} (β : Fin f → Bool × Bool)
      (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (h : f ≠ u.card) :
      b.coord u (nativeCenteredPairedWord c L T a β V) = 0 := by
    simpa only [dite_eq_right h] using nativeCenteredPairedWord_coord c L T a β V u
  have hOn (β : Fin u.card → Bool × Bool)
      (V : VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      b.coord u (nativeCenteredPairedWord c L T a β V) =
        ∫ᵛ y, packet7C3WardRetainedTest c L T a u β
          (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) y
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V] := by
    simpa only [dite_eq_left rfl, cast_eq, dite_true] using nativeCenteredPairedWord_coord c L T a β V u
  have hO : (∑ f ∈ Finset.range (4*irDim c L+1), b.coord u (if hf : 2 ≤ f then
      ((1+z)⁻¹ ^ (f/2) * γ^(r+1)) •
        ∑ β, nativeCenteredPairedWord c L T a β (U f hf β (r+1)) else 0)) =
      (1+z)⁻¹ ^ (u.card/2) * ordinary := by
    rw [Finset.sum_eq_single u.card]
    · simp only [dite_eq_left hu, map_smul, map_sum, smul_eq_mul, hOn, ordinary, mul_assoc]
    · intro f _ hn
      split_ifs with hf
      · simp only [map_smul, map_sum, hOff _ _ hn, Finset.sum_const_zero, smul_zero]
      · exact map_zero _
    · intro h
      exact (h (Finset.mem_range.mpr hsmall)).elim
  have hK (ω : ℤˣ) :
      b.coord u (nativeCenteredPairedWord c L T a
        (fun i => (decide (ω = 1), i = 0)) (K ω)) =
        ∫ᵛ y, b.coord u (ExteriorAlgebra.ιMulti ℂ 2
          (fun i => packet7C3RetainedPositionProbe c L T a (decide (ω = 1), i = 0) (y (.inl i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (K ω)] := by
    unfold nativeCenteredPairedWord
    exact congrFun (b.repr_sum_self _) u
  change b.coord u (nativeCenteredZeroPairedOrder c L T a z γ U K r) = _
  unfold nativeCenteredZeroPairedOrder
  rw [map_sub, map_sum, hO, mul_sub]
  by_cases hr : r = 0
  · simp only [hr, ite_true, map_smul, map_sum, smul_eq_mul]
    simp_rw [hK]
    change _ - (1+z)⁻¹ * kinetic = _ - ((1+z)⁻¹ ^ (u.card/2) * kinetic)
    by_cases hh : 2 = u.card
    · rw [← hh]
      norm_num
    · have hk : kinetic = 0 := by
        unfold kinetic
        apply Finset.sum_eq_zero
        intro ω _
        rw [← hK]
        exact hOff _ _ hh
      rw [hk, mul_zero, mul_zero]
  · simp [hr]

private theorem pair_smul_coefficient
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (F : X → ℂ) (hF : Measurable F) (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B) (a : ℂ) :
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; a • μ]) =
      a * ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let M := ContinuousLinearMap.mul ℝ ℂ
  have ha : μ.Integrable (fun _ : X => a) := integrable_const a
  have hμ : μ.withDensity (fun _ : X => a) M = a • μ := by
    ext S hS
    rw [VectorMeasure.withDensity_apply ha, VectorMeasure.integral_const, VectorMeasure.restrict_apply_univ]
    simp [M, smul_eq_mul]
  have hI : μ.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  rw [← hμ, weighted_pair μ _ ha F hF B hB]
  simp_rw [mul_comm _ a]
  exact referenceUV_pair_const_mul μ F hI a

/-- The signed scalar of an incoming coefficient can be included in its
measure before restoring it and pairing the native word. -/
theorem nativeCenteredPairedWord_smul
    {f : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (β : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (z : ℂ) :
    nativeCenteredPairedWord c L T a β (z • U) = z • nativeCenteredPairedWord c L T a β U := by
  classical
  let b := basis (irDim c L)
  apply b.ext_elem_iff.mpr
  intro u
  change b.coord u (nativeCenteredPairedWord c L T a β (z • U)) =
    b.coord u (z • nativeCenteredPairedWord c L T a β U)
  by_cases hf : f = u.card
  · subst f
    let F := packet7C3WardRetainedTest c L T a u β
      (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ)
    obtain ⟨hm,B,hB⟩ := packet7C3WardRetainedTest_measurable_bounded c L T a u β
      Fin.elim0 (fun i => i.elim0)
    have : IsFiniteMeasure (referenceUV_restoreCoefficient T U).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
    rw [map_smul]
    have hcoord (V : VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ) :
        b.coord u (nativeCenteredPairedWord c L T a β V) =
          ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T V] := by
      simpa only [dite_eq_left rfl, cast_eq, dite_true] using nativeCenteredPairedWord_coord c L T a β V u
    rw [hcoord, hcoord, referenceUV_restoreCoefficient_smul]
    exact pair_smul_coefficient _ F hm B hB z
  · rw [map_smul]
    have hz (V : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
        b.coord u (nativeCenteredPairedWord c L T a β V) = 0 := by
      simpa only [dite_eq_right hf] using nativeCenteredPairedWord_coord c L T a β V u
    rw [hz, hz, smul_zero]

/-- At a fixed restored period, one exterior coordinate is bounded by a
constant times the variation of the pinned coefficient. The constant is
uniform over the incoming degree, the colour word and its coefficient. -/
theorem nativeCenteredPairedWord_coord_le_variation
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (u : Finset (Fin (4*irDim c L))) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ {f : ℕ} (β : Fin f → Bool × Bool) (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
        [IsFiniteMeasure U.variation],
        ‖(basis _).coord u (nativeCenteredPairedWord c L T a β U)‖ₑ ≤ B * U.variation Set.univ := by
  classical
  let F β := packet7C3WardRetainedTest c L T a u β
    (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ)
  have hb (β : Fin u.card → Bool × Bool) : ∃ B : ℝ, ∀ y, ‖F β y‖ ≤ B := by
    obtain ⟨_,B,hB⟩ := packet7C3WardRetainedTest_measurable_bounded c L T a u β
      Fin.elim0 (fun i => i.elim0)
    exact ⟨B,hB⟩
  choose B hB using hb
  let C := ∑ β, ENNReal.ofReal (B β)
  let A := (volume : Measure (ReferenceUVSquareTorus T)) Set.univ
  have hC : C < ⊤ := ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)
  have hA : A < ⊤ := measure_lt_top _ _
  refine ⟨C*A, ENNReal.mul_lt_top hC hA, ?_⟩
  intro f β U _
  by_cases hf : f = u.card
  · subst f
    have hc : (basis _).coord u (nativeCenteredPairedWord c L T a β U) =
        ∫ᵛ y, F β y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U] := by
      simpa only [dite_eq_left rfl, cast_eq, dite_true] using nativeCenteredPairedWord_coord c L T a β U u
    rw [hc]
    let μ := referenceUV_restoreCoefficient T U
    let M := ContinuousLinearMap.mul ℝ ℂ
    have htrans : (μ.transpose M).variation = μ.variation :=
      VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [M, nnnorm_mul])
    have hvar : μ.variation Set.univ ≤ A * U.variation Set.univ := by
      refine (referenceUV_restoreCoefficient_variation_le T U Set.univ).trans_eq ?_
      rw [Measure.map_apply (referenceUV_restoreLift_measurable T) MeasurableSet.univ,
        Set.preimage_univ, Measure.prod_apply MeasurableSet.univ]
      simp [A, mul_comm]
    calc
      _ ≤ ∫⁻ y, ‖F β y‖ₑ ∂μ.variation := by
        rw [← htrans]
        exact VectorMeasure.enorm_integral_le_lintegral_enorm_transpose
      _ ≤ C * μ.variation Set.univ := by
        refine (lintegral_mono (g := fun _ => C) fun y => ?_).trans_eq (lintegral_const _)
        rw [← ofReal_norm]
        refine (ENNReal.ofReal_le_ofReal (hB β y)).trans ?_
        change ENNReal.ofReal (B β) ≤ ∑ γ, ENNReal.ofReal (B γ)
        exact Finset.single_le_sum (f := fun γ => ENNReal.ofReal (B γ))
          (fun _ _ => zero_le) (Finset.mem_univ β)
      _ ≤ (C*A) * U.variation Set.univ := by rw [mul_assoc]; exact mul_le_mul' le_rfl hvar
  · simp only [nativeCenteredPairedWord_coord, dite_eq_right hf, enorm_zero, zero_le]

end TiltedIsing.Impl.Reference.Packet7R1
