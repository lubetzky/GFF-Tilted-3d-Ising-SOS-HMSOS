-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRoutedLattice
import Mathlib.Tactic

/-! # Continuity and size of the plane leaf symbol

Step (b4-leaf). The plane leaf symbol `planeLatticeLeaf` of a block with finite
total variation is continuous in the lattice momenta of its slots, and at lattice momenta whose
adapted norms are at most `R` it is bounded by the total variation times a power of
`planeSlotConst D * R` whose exponent is the total derivative order of the block. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

theorem continuous_planeLinePairing_left (y : ℝ × ℝ) :
    Continuous (fun p : ReferenceSamplingPlane => planeLinePairing P hs p y) := by
  simp only [planeLinePairing_apply]
  fun_prop

theorem continuous_planeDerivFactor (dl : List (Fin 2)) :
    Continuous (fun μ : ReferenceSamplingPlane => planeDerivFactor P hs μ dl) := by
  unfold planeDerivFactor
  induction dl with
  | nil => simpa using continuous_const
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (continuous_planeLinePairing_left P hs _).mul ih

theorem continuous_planeLeafPhase_left {r : ℕ} {f src : Fin (r + 1) → ℕ} {v : Fin (r + 1)}
    (y : (Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) :
    Continuous (fun μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane =>
      planeLeafPhase P hs μ y) := by
  unfold planeLeafPhase
  refine continuous_finsetProd _ fun l _ => ?_
  exact Complex.continuous_exp.comp
    ((continuous_planeLinePairing_left P hs (y l)).comp (continuous_apply l))

theorem continuous_planeLeafReadout {r : ℕ} {f src : Fin (r + 1) → ℕ} {v : Fin (r + 1)}
    (U : VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    Continuous (fun μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane =>
      planeLeafReadout P hs U μ) := by
  unfold planeLeafReadout
  refine VectorMeasure.continuous_of_dominated (bound := fun _ => 1) ?_ ?_ ?_ ?_
  · exact fun μ => (measurable_planeLeafPhase P hs μ).aestronglyMeasurable
  · exact fun μ => Filter.Eventually.of_forall fun y => (norm_planeLeafPhase P hs μ y).le
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun y => continuous_planeLeafPhase_left P hs y

end

theorem norm_le_momentumNorm (w : ℝ × ℝ) : ‖w‖ ≤ momentumNorm w := by
  unfold momentumNorm
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg w.2])
  · rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg w.1])

theorem norm_planeUnit_le (a : Fin 2) : ‖planeUnit a‖ ≤ 1 := by
  fin_cases a <;> simp [planeUnit, Prod.norm_def]

/-- A constant bounding the plane derivative factors of the slots whose adapted momentum has
norm at most `R`. -/
@[expose] noncomputable def planeSlotConst (D : AdaptedInfraredCutoffData) : ℝ :=
  ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ *
    ‖(D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ *
    ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
      (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖

theorem planeSlotConst_nonneg (D : AdaptedInfraredCutoffData) : 0 ≤ planeSlotConst D := by
  unfold planeSlotConst; positivity

theorem norm_planeLinePairing_center_le (D : AdaptedInfraredCutoffData) (q : ℝ × ℝ) (c : ℝ)
    (hc : |c| = 1) {R : ℝ} (hq : momentumNorm (D.A q) ≤ R) (a : Fin 2) :
    ‖planeLinePairing (packet7C3Parameters D) (planeHalf_pos D)
        (referenceWickCenterMomentum (c • q)) (planeUnit a)‖ ≤ planeSlotConst D * R := by
  set e := planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) (planeUnit a) with he
  have hqn : ‖q‖ ≤ ‖(D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * R := by
    calc ‖q‖ = ‖D.A.symm (D.A q)‖ := by simp
      _ ≤ ‖(D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * ‖D.A q‖ := (D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
      _ ≤ ‖(D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * R := by
        gcongr
        exact (norm_le_momentumNorm _).trans hq
  have hen : ‖e‖ ≤ ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
      (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ := by
    calc ‖e‖ ≤ ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
        (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ * ‖planeUnit a‖ :=
          (planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
            (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane).le_opNorm _
      _ ≤ _ := by
        have := norm_planeUnit_le a
        nlinarith [norm_nonneg (planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
          (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)]
  have hp : ‖referenceWickCenterMomentum (c • q)‖ ≤
      (2 * Real.pi)⁻¹ * (‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ *
        ‖q‖) := by
    unfold referenceWickCenterMomentum
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    gcongr
    calc ‖referencePairCoordinates.symm (c • q)‖
        ≤ ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ * ‖c • q‖ :=
          (referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane).le_opNorm _
      _ = _ := by rw [norm_smul, Real.norm_eq_abs, hc, one_mul]
  rw [planeLinePairing_apply, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_mul, abs_neg]
  rw [show |(2 : ℝ)| = 2 by norm_num, abs_of_pos Real.pi_pos]
  calc 2 * Real.pi * |inner ℝ (referenceWickCenterMomentum (c • q)) e|
      ≤ 2 * Real.pi * (‖referenceWickCenterMomentum (c • q)‖ * ‖e‖) := by
        gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ 2 * Real.pi * (((2 * Real.pi)⁻¹ * (‖(referencePairCoordinates.symm :
          (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ * ‖q‖)) *
          ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
            (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖) := by
        gcongr
    _ = ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ * ‖q‖ *
          ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
            (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ := by
        field_simp
    _ ≤ _ := by
        unfold planeSlotConst
        have h1 : 0 ≤ ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ := norm_nonneg _
        have h2 : 0 ≤ ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
            (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ := norm_nonneg _
        calc ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ * ‖q‖ *
              ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
                (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖
            ≤ ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ *
              (‖(D.A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ * R) *
              ‖(planeLatticeEquiv (packet7C3Parameters D) (planeHalf_pos D) :
                (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ := by gcongr
          _ = _ := by ring

theorem norm_planeDerivFactor_le (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    (μ : ReferenceSamplingPlane) (dl : List (Fin 2)) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a : Fin 2, ‖planeLinePairing P hs μ (planeUnit a)‖ ≤ B) :
    ‖planeDerivFactor P hs μ dl‖ ≤ B ^ dl.length := by
  unfold planeDerivFactor
  induction dl with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ]
    rw [mul_comm (B ^ l.length) B]
    exact mul_le_mul (h a) ih (norm_nonneg _) hB

theorem norm_planeLeafReadout_le (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)
    {r : ℕ} {f src : Fin (r + 1) → ℕ} {v : Fin (r + 1)}
    (U : VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (μ : (Fin (f v) ⊕ Fin (src v)) → ReferenceSamplingPlane) :
    ‖planeLeafReadout P hs U μ‖ ≤ U.variation.real Set.univ := by
  unfold planeLeafReadout
  have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := U)
    (B := ContinuousLinearMap.mul ℝ ℂ) (f := planeLeafPhase P hs μ) (C := 1)
    (Filter.Eventually.of_forall fun y => (norm_planeLeafPhase P hs μ y).le)
  refine h.trans ?_
  have hB : ‖ContinuousLinearMap.mul ℝ ℂ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
    simp
  calc 1 * ‖ContinuousLinearMap.mul ℝ ℂ‖ * U.variation.real Set.univ
      ≤ 1 * 1 * U.variation.real Set.univ := by
        gcongr
    _ = _ := by ring

/-- The plane leaf symbol of a block with finite variation is bounded by its total variation times
a power of the slot constant, at lattice momenta of adapted norm at most `R`. -/
theorem norm_planeLatticeLeaf_le (D : AdaptedInfraredCutoffData) {r : ℕ} {f : Fin (r + 1) → ℕ}
    {v : Fin (r + 1)} (U : VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (dirs : Fin (f v) → List (Fin 2)) (β : Fin (f v) → Fin 4)
    (ℓ : Fin (f v) → ℝ × ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hℓ : ∀ x, momentumNorm (D.A (ℓ x)) ≤ R) :
    ‖planeLatticeLeaf D U dirs β ℓ‖ ≤
      (planeSlotConst D * R) ^ (∑ x, (dirs x).length) * U.variation.real Set.univ := by
  unfold planeLatticeLeaf planeLeafSymbolTerm
  rw [norm_mul]
  have hB : 0 ≤ planeSlotConst D * R := mul_nonneg (planeSlotConst_nonneg D) hR
  have h1 : ‖∏ l : Fin (f v), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (β x) • ℓ x)) finZeroElim
        (Sum.inl l)) (dirs l)‖ ≤ (planeSlotConst D * R) ^ (∑ x, (dirs x).length) := by
    rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
    simp only [Sum.elim_inl]
    refine norm_planeDerivFactor_le _ _ _ _ hB fun a => ?_
    refine norm_planeLinePairing_center_le D (ℓ l) (jetLabelSign (β l)) ?_ (hℓ l) a
    unfold jetLabelSign
    split_ifs <;> simp
  exact mul_le_mul h1 (norm_planeLeafReadout_le (src := fun _ => 0) _ _ U _) (norm_nonneg _) (pow_nonneg hB _)

theorem continuous_planeLatticeLeaf (D : AdaptedInfraredCutoffData) {r : ℕ}
    {f : Fin (r + 1) → ℕ} {v : Fin (r + 1)} (U : VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] (dirs : Fin (f v) → List (Fin 2)) (β : Fin (f v) → Fin 4) :
    Continuous (fun ℓ : Fin (f v) → ℝ × ℝ => planeLatticeLeaf D U dirs β ℓ) := by
  unfold planeLatticeLeaf planeLeafSymbolTerm
  have hμ : Continuous (fun ℓ : Fin (f v) → ℝ × ℝ =>
      (Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (β x) • ℓ x)) finZeroElim :
        (Fin (f v) ⊕ Fin 0) → ReferenceSamplingPlane)) := by
    refine continuous_pi fun i => ?_
    rcases i with x | x
    · simp only [Sum.elim_inl, referenceWickCenterMomentum]
      have h1 : Continuous (fun ℓ : Fin (f v) → ℝ × ℝ => jetLabelSign (β x) • ℓ x) :=
        by fun_prop
      exact (continuous_const (y := -(2 * Real.pi)⁻¹)).smul (referencePairCoordinates.symm.continuous.comp h1)
    · exact x.elim0
  refine (continuous_finsetProd _ fun l _ => ?_).mul ((continuous_planeLeafReadout (src := fun _ => 0) _ _ U).comp hμ)
  exact (continuous_planeDerivFactor _ _ _).comp ((continuous_apply (Sum.inl l)).comp hμ)

end TiltedIsing.Impl.Reference.Packet7R1
