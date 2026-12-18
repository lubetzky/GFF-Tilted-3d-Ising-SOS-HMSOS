-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSplitActivity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPressure
import Mathlib.Tactic

/-! # The fat activity on the same selected planar patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped ENNReal

/-- The absorbed fat activity with its image count stays inside the
ordinary envelope. The packing inequalities concern the same
patch that is used on the original paired slots. -/
theorem vacuumPlanarSplitActivity_fat_le_of_packing
    {Ξ ι : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {C₀ : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C₀) (z : ι)
    (u m a p η : ℝ) (hm : 0 ≤ m) (hp : 0 < p)
    (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation K.covariance K.weights z (3*C₀.ordinaryMass) u W B)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (P : RGPlanarPattern)
    (hmargin : 2*D.epsilon β - (freeDimerPressure K.weights-η) +
      (u^2/2+10*m) + η*Real.log (max 1 ((3*C₀.ordinaryMass)/u)) ≤ -p/2)
    (hpack : Q.planarFatPart P ≠ 0 →
      let S := (vacuumPlanarInputPatch L M true (.inl P)).2.2
      Real.exp ((freeDimerPressure K.weights-η)*(rgPlanarPatternSize P : ℝ)) ≤
        ‖(selectedPatchMatrix S K.weights).det‖ ∧
      (Fintype.card S.dual.Residual : ℝ) ≤ η*(rgPlanarPatternSize P : ℝ))
    (hsize : Q.planarFatPart P ≠ 0 → Real.log (1 + (p/8)⁻¹) ≤ (p/8)*(rgPlanarPatternSize P : ℝ)) :
    vacuumPlanarSplitActivity Q K.weights L M B u m a true (.inl P) *
      (1 + ((rgPlanarPatternEdges P).card : ℝ≥0∞)) ≤ firstTreeFatPatternActivity D β ξ (p/2) P := by
  classical
  let S := (vacuumPlanarInputPatch L M true (.inl P)).2.2
  let n := rgPlanarPatternSize P
  have hn : (vacuumPlanarInputPatch L M true (.inl P)).1 = n :=
    firstTreeCanonicalInputData_size L M (P,true)
  by_cases hactive : Q.planarFatPart P = 0
  · simp [vacuumPlanarSplitActivity, vacuumPlanarSplitCoefficient,
      firstTreeCanonicalInputCoefficient, hactive]
  · obtain ⟨Q₀,hQ₀⟩ := rgPlanarLabelledCoefficient_bounds D β hβ ξ hξ
    have hcoeff := (hQ₀ K.weights (fun _ => 1) (fun _ => norm_one) P).2
    rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ P).2,
      rgPlanarPatternSupportFinset_card] at hcoeff
    have hcoe : vacuumPlanarSplitCoefficient Q K.weights true (.inl P) ≤ Real.exp (2*D.epsilon β*n) := by
      change ‖((Q.planarFatPart P : ℝ) : ℂ) *
        ∏ e ∈ rgPlanarPatternEdges P, rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1) e‖ ≤ _
      convert hcoeff using 2 <;> dsimp [n] <;> push_cast <;> ring
    obtain ⟨hd,hres⟩ := hpack hactive
    let A := max 1 ((3*C₀.ordinaryMass)/u)
    let cost := vacuumPlanarPatchGramCost (u := u) (M := m) S K.weights B
    let det := ‖(selectedPatchMatrix S K.weights).det‖
    let coeff := vacuumPlanarSplitCoefficient Q K.weights true (.inl P)
    have hcost : cost ≤ Real.exp ((u^2/2 + 10*m) * n) * A ^ Fintype.card S.dual.Residual := by
      have h := vacuumPlanarPatchGramCost_le_of_gram K z u m hm W B hGram S
      rw [congrArg (fun N : ℕ => Real.exp ((u^2/2 + 10*m) * N)) hn] at h
      exact h
    have hcoeff₀ : 0 ≤ coeff := vacuumPlanarSplitCoefficient_nonneg Q _ _ _
    have hdet₀ : 0 ≤ det := norm_nonneg _
    have hg := vacuumPlanar_fatActivity_le_of_packing n (Fintype.card S.dual.Residual)
      coeff det cost p (freeDimerPressure K.weights) η (D.epsilon β) (u^2/2 + 10*m) A
      hcoeff₀ (le_max_left _ _) hcoe hd hcost hres hmargin
    have hcost₀ : 0 ≤ cost := by unfold cost vacuumPlanarPatchGramCost; positivity
    have he := vacuumPlanar_fatActivity_edgeCount_le_of_pressure p hp n _ hg (hsize hactive)
    unfold firstTreeFatPatternActivity
    rw [if_pos (Q.planar_fat_support P hactive), rgPlanarPatternEdges_card]
    unfold vacuumPlanarSplitActivity
    simp only [Sum.isRight_inl, Bool.false_eq_true, ite_false, one_mul]
    change ENNReal.ofReal (coeff / det * cost) * (1 + (n : ℝ≥0∞)) ≤
      ENNReal.ofReal (Real.exp ((-(p/2)/2) * n))
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg n),
      ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg hcoeff₀ hdet₀) hcost₀)]
    apply ENNReal.ofReal_le_ofReal
    exact he.trans_eq (by congr 1 <;> ring)

end TiltedIsing.Impl.RG.Packet3

