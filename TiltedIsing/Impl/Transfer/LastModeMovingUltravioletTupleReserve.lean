-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExteriorReserve
public import TiltedIsing.Impl.RG.TorusFirstStepImagePhaseMatch
import TiltedIsing.Impl.RG.FirstTreesPatchProducts
import Mathlib.Tactic

/-! # Factoring the regular ultraviolet cumulant majorant by input pattern -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers
open scoped BigOperators Classical

/-- Group the actual exterior and Gram costs in the regular cumulant
majorant by input patch. A common exterior weight adds only a size
reserve to the node budgets, so the determinant and pattern activity
bounds apply to these same coefficients (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltravioletTupleCosts_le_reserve
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (ε r : ℝ)
    (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hreserve : r * lastMode_ultravioletExteriorCost C * Real.sqrt C.scale ≤ ε) :
    ∀ (member : ι) (cut : TorusFirstStepCutoff),
      D.weights = cut.cutoff.weights → C.scale = cut.cutoff.d.1 →
      (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
        cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ cD : ℝ, 2 * cD ≤ C.externalExponent →
      Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
        ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖) ∧
      ∀ {m : ℕ} (L : ℕ+) (M : PlaneHoneycombMatching)
        (p : Fin (m + 1) → FirstTreeCanonicalInput) (coef det : Fin (m + 1) → ℂ)
        (c₀ B₀ reserve : ℝ), 1 ≤ B₀ →
      let n v := (firstTreeCanonicalInputData L M (p v)).1
      let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
      let label := firstTreeInputSlotLabel (firstTreePatchWord n)
      let R := Real.sqrt (1 + c₀ ^ 2)
      let B (i : Σ v, Fin (n v)) := if (patch i.1).IsWhiteInterior i.2 then 1 else B₀
      let f (l : FirstTreePatchLabel n) := if l.2 then R else B l.1
      let leg (l : FirstTreePatchLabel n) := Real.exp (2 * cD) *
        (if l.2 then
          firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r
        else firstNodeBlackExternalCost (patch l.1.1) cut.cutoff.weights cut.profile.toFun
          cut.cutoff.d.1 (2 * cD) r l.1.2)
      let phase := ∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) * (coef v / det v)
      ‖phase‖ * (∏ v, Real.exp (reserve * (rgPlanarPatternSize (p v).1 : ℝ))) *
        (∏ j, (f (label j) + leg (label j))) ≤
      ∏ v, lastMode_movingVacuumNodeBudget (patch v) (coef v) (det v) c₀
        (B₀ + lastMode_ultravioletBoundaryCost C r) (reserve + 2 * ε) := by
  intro member cut hw hd hm cD hcD
  obtain ⟨hsum, hnode⟩ :=
    lastMode_movingUltravioletNodeCosts_le_reserve D ε r hε hr hreserve member cut hw hd hm cD hcD
  refine ⟨hsum, ?_⟩
  intro m L M p coef det c₀ B₀ reserve hB₀ n patch label R B f leg phase
  let eW := Real.exp (2 * cD) *
    firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r
  let eB (v : Fin (m + 1)) (i : Fin (n v)) := Real.exp (2 * cD) *
    firstNodeBlackExternalCost (patch v) cut.cutoff.weights cut.profile.toFun
      cut.cutoff.d.1 (2 * cD) r i
  have hlabel : (∏ j, (f (label j) + leg (label j))) =
      ∏ v, ∏ i : Fin (n v), (R + eW) * (B ⟨v, i⟩ + eB v i) := by
    unfold label
    rw [show (∏ j, (f (firstTreeInputSlotLabel (firstTreePatchWord n) j) +
        leg (firstTreeInputSlotLabel (firstTreePatchWord n) j))) =
        ∏ v, ((firstTreePatchWord n v).map (fun l => f l + leg l)).prod from
      firstTreeSlotProduct_labels _ (fun l => f l + leg l)]
    apply Finset.prod_congr rfl
    intro v _
    simp only [firstTreePatchWord, List.map_append, List.prod_append, List.map_ofFn, List.prod_ofFn,
      f, leg, Function.comp_apply, ite_true, ite_false, Bool.false_eq_true, eW, eB, Finset.prod_mul_distrib]
  have hphase : ‖phase‖ = ∏ v, ‖coef v / det v‖ := by
    unfold phase
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro v _
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, firstTreeCanonicalWordPhase_norm, one_mul]
  have hn (v) : rgPlanarPatternSize (p v).1 = n v := (firstTreeCanonicalInputData_size L M (p v)).symm
  rw [hlabel, hphase]
  simp only [hn, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro v _
    apply mul_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    apply Finset.prod_nonneg
    intro i _
    have hwhite : 0 ≤ eW := mul_nonneg (Real.exp_nonneg _)
      (firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hr)
    have hblack : 0 ≤ eB v i := mul_nonneg (Real.exp_nonneg _)
      (firstNodeBlackExternalCost_nonneg _ _ _ _ _ _ hr _)
    have hbase : 0 ≤ B ⟨v, i⟩ := by unfold B; split <;> linarith
    exact mul_nonneg (add_nonneg (Real.sqrt_nonneg _) hwhite) (add_nonneg hbase hblack)
  · intro v _
    rw [mul_comm ‖coef v / det v‖, mul_assoc]
    exact hnode (patch v) (coef v) (det v) c₀ B₀ reserve hB₀

end TiltedIsing.Impl.Transfer
