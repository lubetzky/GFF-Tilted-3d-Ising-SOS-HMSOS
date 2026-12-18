-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletNodeBudget
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.FirstTreesCanonicalFatActivity
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarUniform
import TiltedIsing.Impl.RG.TorusFirstStepImageInputCoefficient
import Mathlib.Tactic

/-! # Budget of the canonical regular moving ultraviolet inputs -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Filter
open scoped Classical ENNReal Topology

/-- The determinant magnitude of a small projected canonical patch is
the magnitude of its planar determinant. Both diagonal gauges are unit
phases, including on the identity complement (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_canonicalPatch_det_norm
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    let S := (firstTreeCanonicalInputData L M p).2.2
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    ‖K.det‖ = ‖(selectedPatchMatrix S w).det‖ := by
  intro S ST K
  let n := (firstTreeCanonicalInputData L M p).1
  let gB (i : Fin n) := if S.patch i = none then 1 else
    (torusFirstStepModeGauge y)⁻¹ *
      (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹
  let gW (i : Fin n) := if S.patch i = none then 1 else
    rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.white i - honeycombOffset 2))
  have he : K = Matrix.diagonal gB * selectedPatchMatrix S w * Matrix.diagonal gW :=
    torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small A T hT L M p hi hsmall w y hy₀ hy₁ hy₂
  have hμ : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hloc (x : HexCoord) : ‖rgTorusLocalTwistGauge y x‖ = 1 := by
    rw [torusFirstTrees_localGauge_eq_orientationCharacter y hy₀ hy₁ hy₂]
    exact torusFirstStepOrientationCharacter_norm y x
  have hB (i : Fin n) : ‖gB i‖ = 1 := by
    dsimp only [gB]
    split <;> simp only [norm_one, norm_mul, norm_inv, hμ, hloc, inv_one, mul_one]
  have hW (i : Fin n) : ‖gW i‖ = 1 := by
    dsimp only [gW]
    split <;> simp only [norm_one, hloc]
  rw [he, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp only [norm_mul, norm_prod, hB, hW, Finset.prod_const_one, one_mul, mul_one]

/-- Choose the canonical anchored patches once before the temperature,
torus and twist. The planar entropy gain pays for the completed Gram
slots with a common pressure margin. The projected patch keeps this
gain, and thin labels have unit determinant (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (pressure : ℝ) (hp : 0 < pressure) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let c₀ := Real.sqrt (pressure / 16)
    ∃ L : ℕ+, ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∃ M : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching,
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        (w : LiquidHoneycombWeights), pressure ≤ freeDimerPressure w →
        ∀ {T : RGTorusShape} (hT : T ∈ A.tori) (p : FirstTreeCanonicalInput)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset p.1 : Set HexVertex)),
      (rgPlanarPatternSize p.1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ reserve : ℝ, reserve ≤ pressure / 16 →
      let S := (firstTreeCanonicalInputData L (M w) p).2.2
      let ST := torusFirstStepCanonicalProjectedPatch T L (M w) p hi
      let dT := (rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let dP := (selectedPatchMatrix S w).det
      let coef := firstTreeCanonicalInputCoefficient Q w y p
      (coef ≠ 0 → dT ≠ 0) ∧
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p ≠ 0 → dP ≠ 0) ∧
      ENNReal.ofReal (lastMode_movingVacuumNodeBudget S coef dT c₀ B₀ reserve) ≤
        if p.2 then firstTreeFatPatternActivity A β ξ pressure p.1
        else firstTreeThinPatternActivity A β K₀ p.1 := by
  intro c₀
  have hc : c₀ ^ 2 = pressure / 16 := Real.sq_sqrt (by positivity)
  let K := max B₀ (Real.sqrt (1 + c₀ ^ 2))
  let K₀ := K * Real.exp (pressure / 32)
  have hK : 1 ≤ K := hB₀.trans (le_max_left _ _)
  have hK₀ : 1 ≤ K₀ := one_le_mul_of_one_le_of_one_le hK (Real.one_le_exp (by positivity))
  let margin := pressure / (32 * (1 + |Real.log B₀|))
  have hm : 0 < margin := by dsimp only [margin]; positivity
  have hloss : margin * (1 / 2 + Real.log B₀) ≤ pressure / 32 := by
    calc
      _ ≤ margin * (1 + |Real.log B₀|) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self (Real.log B₀)]) hm.le
      _ = pressure / 32 := by dsimp only [margin]; field_simp
  obtain ⟨ε, R, L, hgain⟩ := planarVacuum_uniformFatGain
    hexistence (freeLiquidEntropyPressure_discharge_of_paritySignInput hparity) margin hm
  choose M hgain using hgain
  refine ⟨L, K₀, hK₀, M, ?_⟩
  have heps : ∀ᶠ β : ℝ in atTop, A.epsilon β < min ε.val (pressure / 32) :=
    (tendsto_order.1 A.epsilon_tendsto_zero).2 _ (lt_min ε.property (by positivity))
  have hrad : ∀ᶠ β : ℝ in atTop, 2 * R.val ≤ A.fatRadius β :=
    (tendsto_atTop.1 A.fatRadius_tendsto_top) _
  filter_upwards [heps, hrad] with β heps hrad
  intro hβ ξ hξ Q w hw T hT p hi hsmall y hy₀ hy₁ hy₂ reserve hreserve S ST dT dP coef
  let n := (firstTreeCanonicalInputData L (M w) p).1
  have hn : n = rgPlanarPatternSize p.1 := firstTreeCanonicalInputData_size L (M w) p
  have hnorm : ‖dT‖ = ‖dP‖ :=
    lastMode_movingVacuum_canonicalPatch_det_norm A hT L (M w) p hi hsmall w y hy₀ hy₁ hy₂
  have hy : ∀ r : Fin 3, ‖y r‖ = 1 := by
    intro r
    fin_cases r <;> simp_all
  obtain ⟨Q₀, hQ₀⟩ := rgPlanarLabelledCoefficient_bounds A β hβ ξ hξ
  have hQ := hQ₀ w y hy p.1
  rw [← (firstTreeSplitCertificate_planar_eq Q Q₀ p.1).1,
    ← (firstTreeSplitCertificate_planar_eq Q Q₀ p.1).2,
    rgPlanarPatternSupportFinset_card, ← hn] at hQ
  have hrate : 0 ≤ rgFermionThinRate A β := Real.exp_nonneg _
  cases hpLabel : p.2
  · have hmP : selectedPatchMatrix S w = 1 := by
      obtain ⟨P, b⟩ := p
      cases b
      · exact firstTreeCanonicalInputData_thin_matrix L (M w) P w
      · cases hpLabel
    have hdP : ‖dP‖ = 1 := by simp [dP, hmP]
    have hcThin : ‖coef‖ ≤ rgFermionThinRate A β ^ (2 * n) := by
      simpa only [coef, firstTreeCanonicalInputCoefficient, hpLabel, Bool.false_eq_true, ite_false] using hQ.1
    refine ⟨fun _ => norm_pos_iff.mp (by rw [hnorm, hdP]; exact one_pos),
      fun _ => norm_pos_iff.mp (by rw [hdP]; exact one_pos), ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    unfold firstTreeThinPatternActivity
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hn]
    refine (lastMode_movingVacuumNodeBudget_thin_le_of_chart
      S coef dT c₀ B₀ reserve K (rgFermionThinRate A β) hB₀ (le_max_left _ _) (le_max_right _ _)
      hrate hcThin (hnorm.trans hdP)).trans ?_
    calc
      _ ≤ Real.exp (pressure / 16 * n) * (K * rgFermionThinRate A β) ^ (2 * n) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hreserve (Nat.cast_nonneg _))) (by positivity)
      _ = (K₀ * rgFermionThinRate A β) ^ (2 * n) := by
        rw [show pressure / 16 * (n : ℝ) = ((2 * n : ℕ) : ℝ) * (pressure / 32) by push_cast; ring,
          Real.exp_nat_mul, show K₀ * rgFermionThinRate A β =
            Real.exp (pressure / 32) * (K * rgFermionThinRate A β) by dsimp only [K₀]; ring]
        simp only [mul_pow]
  · by_cases hactive : Q.planarFatPart p.1 = 0
    · have hzero (y' : Fin 3 → ℂ) : firstTreeCanonicalInputCoefficient Q w y' p = 0 := by
        simp [firstTreeCanonicalInputCoefficient, hpLabel, hactive]
      simp [coef, hzero, lastMode_movingVacuumNodeBudget]
    · have hfat := Q.planar_fat_support p.1 hactive
      have hgeom := firstNodePattern_isFat_of_fat A β hβ ξ hξ p.1 hfat ε R
        (heps.le.trans (min_le_left _ _)) (by linarith)
      obtain ⟨n', t', S', heq, hn', hdet, hcount⟩ := hgain w (firstNodePattern p.1) hgeom
      have heq' : (⟨n', t', S'⟩ : Σ n t, SelectedPatchSupport n t) =
          firstTreeCanonicalInputData L (M w) p := by
        simpa only [firstTreeCanonicalInputData, hpLabel, ite_true] using heq
      have hpatch :
          Real.exp ((pressure - margin) * (n : ℝ)) ≤ ‖dP‖ ∧
            (Fintype.card S.dual.Residual : ℝ) ≤ margin * (2 * n) := by
        let P (data : Σ n t, SelectedPatchSupport n t) :=
          Real.exp ((pressure - margin) * (data.1 : ℝ)) ≤ ‖(selectedPatchMatrix data.2.2 w).det‖ ∧
            (Fintype.card data.2.2.dual.Residual : ℝ) ≤ margin * (2 * data.1)
        change P (firstTreeCanonicalInputData L (M w) p)
        rw [← heq']
        dsimp only [P]
        have hscalar : (n' : ℝ) = (firstNodePattern p.1).edges.card := congrArg (fun n : ℕ => (n : ℝ)) hn'
        rw [hscalar]
        refine ⟨?_, by linarith only [hcount, mul_nonneg hm.le (Nat.cast_nonneg (α := ℝ) (firstNodePattern p.1).edges.card)]⟩
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (sub_le_sub_right hw margin) (Nat.cast_nonneg _))).trans hdet
      have hdetP : dP ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hpatch.1)
      have hdetT : dT ≠ 0 := norm_pos_iff.mp (by rw [hnorm]; exact norm_pos_iff.mpr hdetP)
      refine ⟨fun _ => hdetT, fun _ => hdetP, ?_⟩
      simp only [ite_true, firstTreeFatPatternActivity, ite_eq_left hfat]
      apply ENNReal.ofReal_le_ofReal
      rw [← hn]
      have hcFat : ‖coef‖ ≤ Real.exp (A.epsilon β * (2 * n)) := by
        simpa only [coef, firstTreeCanonicalInputCoefficient, hpLabel, ite_true, Nat.cast_mul,
          Nat.cast_ofNat] using hQ.2
      refine (lastMode_movingVacuumNodeBudget_fat_le_of_chart S coef dT c₀ B₀ reserve pressure
        margin (A.epsilon β) hB₀ hpatch.2 hcFat (hnorm.symm ▸ hpatch.1)).trans ?_
      apply Real.exp_le_exp.mpr
      rw [show -pressure / 2 * (n : ℝ) = (-pressure / 4) * (2 * n) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [hc]
      have he := heps.le.trans (min_le_right _ _)
      linarith

/-- Pointwise canonical patch budgets at the pressure of the selected weight. -/
theorem lastMode_movingVacuum_canonicalBudget_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (B₀ : ℝ) (hB₀ : 1 ≤ B₀) :
    let pressure := freeDimerPressure w
    let c₀ := Real.sqrt (pressure / 16)
    ∃ L : ℕ+, ∃ M : Dimers.PlaneHoneycombMatching, ∃ K₀ : ℝ, 1 ≤ K₀ ∧
      ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
        (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
        {T : RGTorusShape} (hT : T ∈ A.tori) (p : FirstTreeCanonicalInput)
        (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
          (rgPlanarPatternSupportFinset p.1 : Set HexVertex)),
      (rgPlanarPatternSize p.1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ reserve : ℝ, reserve ≤ pressure / 16 →
      let S := (firstTreeCanonicalInputData L M p).2.2
      let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
      let dT := (rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)).det
      let dP := (selectedPatchMatrix S w).det
      let coef := firstTreeCanonicalInputCoefficient Q w y p
      (coef ≠ 0 → dT ≠ 0) ∧
      (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p ≠ 0 → dP ≠ 0) ∧
      ENNReal.ofReal (lastMode_movingVacuumNodeBudget S coef dT c₀ B₀ reserve) ≤
        if p.2 then firstTreeFatPatternActivity A β ξ pressure p.1
        else firstTreeThinPatternActivity A β K₀ p.1 := by
  intro pressure c₀
  obtain ⟨L, K₀, hK₀, M, hbudget⟩ :=
    lastMode_movingVacuum_canonicalBudget_uniform_of_pressureFloor A hexistence hparity
      pressure (fatPatternPositivePressure w).2 B₀ hB₀
  refine ⟨L, M w, K₀, hK₀, ?_⟩
  filter_upwards [hbudget] with β hbudget
  intro hβ ξ hξ Q T hT
  exact hbudget hβ ξ hξ Q w le_rfl hT

end TiltedIsing.Impl.Transfer
