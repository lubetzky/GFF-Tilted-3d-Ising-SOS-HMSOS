-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarFamily
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletNodeBudget
public import TiltedIsing.Impl.RG.FirstNodePatchForms
import TiltedIsing.Impl.RG.FirstStepFamilyBounds
import Mathlib.Tactic

/-! # A common exterior weight at the matched ultraviolet cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped BigOperators Classical

private theorem externalWeightedL1_mono {a b : ℝ} (hab : a ≤ b) (f : ℤ × ℤ → ℂ)
    (hf : Summable (fun x => firstIntegrationSpatialWeight b x * ‖f x‖)) :
    Summable (fun x => firstIntegrationSpatialWeight a x * ‖f x‖) ∧
      firstIntegrationExternalWeightedL1 a f ≤ firstIntegrationExternalWeightedL1 b f := by
  have hle (x : ℤ × ℤ) :
      firstIntegrationSpatialWeight a x * ‖f x‖ ≤ firstIntegrationSpatialWeight b x * ‖f x‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold firstIntegrationSpatialWeight
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab (Real.sqrt_nonneg _))
  have hs := hf.of_nonneg_of_le (fun x => by unfold firstIntegrationSpatialWeight; positivity) hle
  exact ⟨hs, hs.tsum_le_tsum hle hf⟩

/-- The weighted coefficient of the representative radius in the exterior
row bound, before applying the colour factors. -/
@[expose] noncomputable def lastMode_ultravioletExteriorCost (C : FirstStepFamilyConstants) : ℝ :=
  Real.exp C.externalExponent * (3 * Real.exp C.externalExponent * C.externalMass)

/-- The exterior part of a black boundary slot, in representative coordinates. -/
@[expose] noncomputable def lastMode_ultravioletBoundaryCost (C : FirstStepFamilyConstants)
    (r : ℝ) : ℝ :=
  r * lastMode_ultravioletExteriorCost C / Real.sqrt C.scale

/-- Choose a representative radius for every pressure above a common floor.
The remaining pressure costs are proportional to the square root of the
cutoff. The boundary-slot cost is paid separately in the chart budget. -/
theorem lastMode_exists_commonUltravioletRadius (C : FirstStepFamilyConstants)
    (pFloor rmax : ℝ) (hpFloor : 0 < pFloor) (hrmax : 0 < rmax) :
    ∃ r > 0, r ≤ rmax ∧
      r * lastMode_ultravioletExteriorCost C * Real.sqrt C.scale ≤ pFloor / 128 ∧
      firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * r) * Real.sqrt C.scale ≤
        pFloor / 32 := by
  let regular := lastMode_ultravioletExteriorCost C * Real.sqrt C.scale
  let planar := firstStepFamilyExternalCostConstant C (2 * Real.exp 1) * Real.sqrt C.scale
  have hregular : 0 < regular := by
    unfold regular lastMode_ultravioletExteriorCost
    positivity [C.externalMass_pos, C.scale_pos]
  have hplanar : 0 < planar := by
    unfold planar firstStepFamilyExternalCostConstant
    positivity [C.externalMass_pos, C.scale_pos]
  let r := min rmax (min ((pFloor / 128) / regular) ((pFloor / 32) / planar))
  have hmin : r ≤ min ((pFloor / 128) / regular) ((pFloor / 32) / planar) := min_le_right _ _
  refine ⟨r, lt_min hrmax (lt_min (div_pos (by positivity) hregular)
    (div_pos (by positivity) hplanar)), min_le_left _ _, ?_, ?_⟩
  · rw [mul_assoc]
    exact (le_div_iff₀ hregular).mp (hmin.trans (min_le_left _ _))
  · calc
      _ = r * planar := by unfold planar firstStepFamilyExternalCostConstant; ring
      _ ≤ _ := (le_div_iff₀ hplanar).mp (hmin.trans (min_le_right _ _))

/-- The white and interior black exterior rows pay the small pressure
reserve at the prescribed radius. The black boundary row is charged to
the boundary slots of the selected chart (Step 3 of the proof of Proposition 5.12 [`st:first-node`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltravioletExteriorCosts_le_reserve
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (ε r : ℝ)
    (hr : 0 ≤ r) (hcost : r * lastMode_ultravioletExteriorCost C * Real.sqrt C.scale ≤ ε)
    (member : ι) (cut : TorusFirstStepCutoff)
    (hw : D.weights = cut.cutoff.weights) (hcut : C.scale = cut.cutoff.d.1)
    (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k)
    (cD : ℝ) (hcD : 2 * cD ≤ C.externalExponent) :
    Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
      ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖) ∧
    Real.exp (2 * cD) *
      firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r ≤ ε ∧
    ∀ {n t : ℕ} (S : SelectedPatchSupport n t) (i : Fin n),
      Real.exp (2 * cD) *
        firstNodeBlackExternalCost S cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r i ≤
        if S.IsWhiteInterior i then ε else lastMode_ultravioletBoundaryCost C r := by
  let B := 3 * Real.exp C.externalExponent * C.externalMass
  have hd : 0 < Real.sqrt C.scale := Real.sqrt_pos.mpr C.scale_pos
  have he := funext (lastMode_movingFamily_externalKernel_eq_of_multiplier D member cut hm)
  obtain ⟨hwhite, hblack⟩ := firstStepFamily_externalPatchCosts D member
  have hW := externalWeightedL1_mono hcD (D.externalKernel member) (D.external_summable member)
  have hnorm (z b b' : ℝ) (hz : 0 ≤ z) (hb : 0 ≤ b) (hzB : z ≤ b') :
      Real.exp (2 * cD) * (r * z * b) ≤ Real.exp C.externalExponent * (r * b' * b) := by
    gcongr
  refine ⟨he ▸ hW.1, ?_, ?_⟩
  · unfold firstNodeWhiteExternalCost
    rw [← he, ← hcut]
    refine (hnorm _ _ B (tsum_nonneg fun x => by unfold firstIntegrationSpatialWeight; positivity)
      hd.le (hW.2.trans hwhite)).trans ?_
    convert hcost using 1
    unfold lastMode_ultravioletExteriorCost B
    ring
  · intro n t S i
    let f := firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i
    have hf : f = firstBalanceBlackKernel S cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) i := by
      rw [show f = firstStepFamilyBlackKernel S D.weights (D.externalKernel member) i from rfl, hw, he]
      rfl
    have hs := (firstStepFamilyBlackKernel_weightedL1_le S D.weights (D.externalKernel member) i
      C.externalExponent C.externalExponent_pos.le (D.external_summable member)).1
    have hcol := externalWeightedL1_mono hcD f hs
    have hz : 0 ≤ firstIntegrationExternalWeightedL1 (2 * cD) f :=
      tsum_nonneg fun x => by unfold firstIntegrationSpatialWeight; positivity
    unfold firstNodeBlackExternalCost
    rw [← hf, ← hcut, div_eq_mul_inv]
    by_cases hi : S.IsWhiteInterior i
    · rw [ite_eq_left hi]
      refine (hnorm _ _ (B * C.scale) hz (inv_nonneg.mpr hd.le)
        (hcol.2.trans ((hblack n t S i).2 hi))).trans ?_
      have hscale : C.scale * (Real.sqrt C.scale)⁻¹ = Real.sqrt C.scale := by
        calc
          C.scale * (Real.sqrt C.scale)⁻¹ =
              (Real.sqrt C.scale * Real.sqrt C.scale) * (Real.sqrt C.scale)⁻¹ := by
            rw [Real.mul_self_sqrt C.scale_pos.le]
          _ = _ := by rw [mul_assoc, mul_inv_cancel₀ hd.ne', mul_one]
      convert hcost using 1
      change Real.exp C.externalExponent * (r * (B * C.scale) * (Real.sqrt C.scale)⁻¹) =
        r * (Real.exp C.externalExponent * B) * Real.sqrt C.scale
      rw [mul_assoc r, mul_assoc B, hscale]
      ring
    · rw [ite_eq_right hi]
      refine (hnorm _ _ B hz (inv_nonneg.mpr hd.le) (hcol.2.trans (hblack n t S i).1)).trans ?_
      unfold lastMode_ultravioletBoundaryCost lastMode_ultravioletExteriorCost B
      apply le_of_eq
      simp only [div_eq_mul_inv]
      ac_rfl

/-- The small reserve pays for each white and interior black slot. Only
the exceptional black slots use the enlarged boundary cost. -/
theorem lastMode_movingUltravioletNodeCosts_le_reserve
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C) (ε r : ℝ)
    (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hcost : r * lastMode_ultravioletExteriorCost C * Real.sqrt C.scale ≤ ε)
    (member : ι) (cut : TorusFirstStepCutoff)
    (hw : D.weights = cut.cutoff.weights) (hd : C.scale = cut.cutoff.d.1)
    (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k)
    (cD : ℝ) (hcD : 2 * cD ≤ C.externalExponent) :
    Summable (fun x => firstIntegrationSpatialWeight (2 * cD) x *
      ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) 0 x‖) ∧
    ∀ {n t : ℕ} (S : SelectedPatchSupport n t) (coefficient det : ℂ)
      (c₀ B₀ reserve : ℝ), 1 ≤ B₀ →
    let R := Real.sqrt (1 + c₀ ^ 2)
    let B (i : Fin n) := if S.IsWhiteInterior i then 1 else B₀
    let eW := Real.exp (2 * cD) *
      firstNodeWhiteExternalCost cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r
    let eB i := Real.exp (2 * cD) *
      firstNodeBlackExternalCost S cut.cutoff.weights cut.profile.toFun cut.cutoff.d.1 (2 * cD) r i
    Real.exp (reserve * n) * (‖coefficient / det‖ * ∏ i, (R + eW) * (B i + eB i)) ≤
      lastMode_movingVacuumNodeBudget S coefficient det c₀
        (B₀ + lastMode_ultravioletBoundaryCost C r) (reserve + 2 * ε) := by
  obtain ⟨hsum, hw', hb'⟩ :=
    lastMode_movingUltravioletExteriorCosts_le_reserve D ε r hr hcost member cut hw hd hm cD hcD
  refine ⟨hsum, ?_⟩
  intro n t S coefficient det c₀ B₀ reserve hB₀ R B eW eB
  let B' (i : Fin n) := if S.IsWhiteInterior i then 1 else B₀ + lastMode_ultravioletBoundaryCost C r
  have hBoundary : 0 ≤ lastMode_ultravioletBoundaryCost C r := by
    unfold lastMode_ultravioletBoundaryCost lastMode_ultravioletExteriorCost
    positivity [C.externalMass_pos]
  have hR : 1 ≤ R :=
    (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg c₀])
  have hB (i : Fin n) : 1 ≤ B i := by
    by_cases h : S.IsWhiteInterior i <;> simp [B, h, hB₀]
  have hmul (f e : ℝ) (hf : 1 ≤ f) (he : e ≤ ε) : f + e ≤ f * Real.exp ε := by
    calc
      _ ≤ f * (1 + ε) := by nlinarith [mul_nonneg (sub_nonneg.mpr hf) hε]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ε]) (by linarith)
  have heW : 0 ≤ eW := mul_nonneg (Real.exp_nonneg _)
    (firstNodeWhiteExternalCost_nonneg _ _ _ _ _ hr)
  have heB (i : Fin n) : 0 ≤ eB i := mul_nonneg (Real.exp_nonneg _)
    (firstNodeBlackExternalCost_nonneg S _ _ _ _ _ hr i)
  have hblack (i : Fin n) : B i + eB i ≤ B' i * Real.exp ε := by
    have hi := hb' S i
    change eB i ≤ _ at hi
    by_cases h : S.IsWhiteInterior i
    · simpa only [B, B', ite_eq_left h] using hmul 1 (eB i) le_rfl (by rwa [ite_eq_left h] at hi)
    · simp only [B, B', ite_eq_right h] at hi ⊢
      exact (add_le_add_right hi B₀).trans (le_mul_of_one_le_right (by linarith) (Real.one_le_exp hε))
  have hprod : (∏ i, (R + eW) * (B i + eB i)) ≤
      (∏ i, (R * Real.exp ε) * (B' i * Real.exp ε)) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact mul_nonneg (by linarith) (add_nonneg (zero_le_one.trans (hB i)) (heB i))
    · intro i _
      exact mul_le_mul (hmul R eW hR hw') (hblack i)
        (add_nonneg (zero_le_one.trans (hB i)) (heB i)) (by positivity)
  calc
    _ ≤ Real.exp (reserve * n) *
        (‖coefficient / det‖ * ∏ i, (R * Real.exp ε) * (B' i * Real.exp ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (Real.exp_nonneg _)
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_nat_mul, lastMode_movingVacuumNodeBudget, B', R]
      rw [show (reserve + 2 * ε) * n = reserve * n + ((n : ℝ) * ε + (n : ℝ) * ε) by ring,
        Real.exp_add, Real.exp_add ((n : ℝ) * ε)]
      ring

end TiltedIsing.Impl.Transfer
