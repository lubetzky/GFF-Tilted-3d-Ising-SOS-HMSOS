-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPressure
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumRootedReserve
import Mathlib.Tactic

/-! # Thin and free activities with the relative-image count -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Matrix
open scoped ENNReal

/-- The uniform size base used for the thin and free inputs. -/
@[expose] noncomputable def vacuumPlanarThinBase (C₀ : FirstStepFamilyConstants) (u m : ℝ) :=
  Real.exp (u^2/2 + 10*m) * max 1 ((3*C₀.ordinaryMass)/u)

/-- Bounding all the exceptional slots by the total number of pairs
gives a fixed base for the thin and free activities. -/
theorem vacuumPlanarPatchGramCost_le_thinBase_of_gram
    {ι : Type*} {C₀ : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C₀)
    (z : ι) (u m : ℝ) (hm : 0 ≤ m)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    {n t : ℕ} (P : SelectedPatchSupport n t) :
    vacuumPlanarPatchGramCost (u := u) (M := m) P K.weights B ≤ vacuumPlanarThinBase C₀ u m ^ n := by
  classical
  have hr : Fintype.card P.dual.Residual ≤ n := by
    have h := Fintype.card_le_of_injective (f := fun i : P.dual.Residual => i.val) Subtype.val_injective
    simpa only [Fintype.card_fin] using h
  refine (vacuumPlanarPatchGramCost_le_of_gram K z u m hm W B hGram P).trans ?_
  unfold vacuumPlanarThinBase
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (n : ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) hr) (Real.exp_pos _).le

/-- The literal thin activity has the base enlarged by a
constant to pay for the image count and the absorbed Gram cost. -/
theorem vacuumPlanarSplitActivity_thin_le_of_gram
    {Ξ ι : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C₀) (z : ι)
    (u m a : ℝ) (hm : 0 ≤ m)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (P : RGPlanarPattern) :
    vacuumPlanarSplitActivity Q K.weights L M B u m a false (.inl P) *
      (1 + ((rgPlanarPatternEdges P).card : ℝ≥0∞)) ≤
      firstTreeThinPatternActivity D β (2 * vacuumPlanarThinBase C₀ u m) P := by
  classical
  let S := (vacuumPlanarInputPatch L M false (.inl P)).2.2
  let n := rgPlanarPatternSize P
  let base := vacuumPlanarThinBase C₀ u m
  let coeff := vacuumPlanarSplitCoefficient Q K.weights false (.inl P)
  let cost := vacuumPlanarPatchGramCost (u := u) (M := m) S K.weights B
  have hn : (vacuumPlanarInputPatch L M false (.inl P)).1 = n :=
    firstTreeCanonicalInputData_size L M (P,false)
  have hdet : (selectedPatchMatrix S K.weights).det = 1 :=
    (congrArg Matrix.det (firstTreeCanonicalInputData_thin_matrix L M P K.weights)).trans det_one
  obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds D β hβ ξ hξ
  have hcoeff := (hQ₀ K.weights (fun _ => 1) (fun _ => norm_one) P).1
  rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).1, rgPlanarPatternSupportFinset_card] at hcoeff
  have hcoeff' : coeff ≤ rgFermionThinRate D β ^ (2*n) := hcoeff
  have hcost : cost ≤ base ^ n := by
    have h := vacuumPlanarPatchGramCost_le_thinBase_of_gram K z u m hm W B hGram S
    exact h.trans_eq (congrArg (fun N => base ^ N) hn)
  have hbase : 1 ≤ base :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (le_max_left _ _)
  have hrate : 0 ≤ rgFermionThinRate D β := (Real.exp_pos _).le
  have hcost₀ : 0 ≤ cost := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hcoeff₀ : 0 ≤ coeff := vacuumPlanarSplitCoefficient_nonneg Q _ _ _
  unfold firstTreeThinPatternActivity
  rw [rgPlanarPatternEdges_card]
  change ENNReal.ofReal (1 * coeff / ‖(selectedPatchMatrix S K.weights).det‖ * cost) *
    (1 + (n : ℝ≥0∞)) ≤ ENNReal.ofReal (((2 * base) * rgFermionThinRate D β) ^ (2*n))
  rw [hdet, norm_one, one_mul, div_one, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg n),
    ← ENNReal.ofReal_mul (mul_nonneg hcoeff₀ hcost₀)]
  apply ENNReal.ofReal_le_ofReal
  have hpow : base ^ n ≤ base ^ (2*n) := pow_le_pow_right₀ hbase (by omega)
  have hprod : coeff * cost ≤ (base * rgFermionThinRate D β) ^ (2*n) := by
    rw [mul_pow, mul_comm coeff cost]
    exact mul_le_mul (hcost.trans hpow) hcoeff' hcoeff₀
      (pow_nonneg (zero_le_one.trans hbase) _)
  rw [mul_assoc 2 base]
  exact (mul_le_mul_of_nonneg_right hprod (by positivity)).trans
    (vacuumPlanar_thinActivity_edgeCount_le _ (mul_nonneg (zero_le_one.trans hbase) hrate) n)

/-- A free planar endpoint consumes one identity-patch pair. Both
orientations and the image-count reserve fit the same constant. -/
theorem vacuumPlanarSplitActivity_free_le_of_gram
    {Ξ ι : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C₀) (z : ι)
    (u m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (e : VacuumPlanarFreeEdge) :
    (∑ c, vacuumPlanarSplitActivity Q K.weights L M B u m a c (.inr e)) * 2 ≤
      ENNReal.ofReal (2 * (a * vacuumPlanarThinBase C₀ u m)) := by
  classical
  let S := (vacuumPlanarInputPatch L M false (.inr e)).2.2
  let coeff := vacuumPlanarSplitCoefficient Q K.weights false (.inr e)
  let cost := vacuumPlanarPatchGramCost (u := u) (M := m) S K.weights B
  have hdet : (selectedPatchMatrix S K.weights).det = 1 := by
    have h : selectedPatchMatrix S K.weights = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [selectedPatchMatrix, S, vacuumPlanarInputPatch]
    rw [h, det_one]
  have hcoeff : coeff ≤ 1 := by
    change ‖(1 : ℂ) * ∏ x ∈ ({e.val} : Finset (HexVertex × HexVertex)),
      rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) x‖ ≤ _
    rw [one_mul, Finset.prod_singleton]
    exact rgPlanarBerezinEdgeCoefficient_norm_le_one K.weights _ (fun _ => norm_one) e.val
  have hcost : cost ≤ vacuumPlanarThinBase C₀ u m := by
    have h := vacuumPlanarPatchGramCost_le_thinBase_of_gram K z u m hm W B hGram S
    exact h.trans_eq (pow_one _)
  have hcost₀ : 0 ≤ cost := by unfold cost vacuumPlanarPatchGramCost; positivity
  have hzero : vacuumPlanarSplitActivity Q K.weights L M B u m a true (.inr e) = 0 := by
    simp [vacuumPlanarSplitActivity, vacuumPlanarSplitCoefficient]
  rw [Fintype.sum_bool, hzero, zero_add]
  change ENNReal.ofReal (a * coeff / ‖(selectedPatchMatrix S K.weights).det‖ * cost) * 2 ≤ _
  rw [hdet, norm_one, div_one, mul_comm,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hcost₀ hcoeff).trans hcost) ha

end TiltedIsing.Impl.RG.Packet3

