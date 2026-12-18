-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumLabelled
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
import all TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair

/-! # Converting the staged ordinary cap to finite labelled vacuum mass -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun TiltedIsing.Impl.Grassmann

private theorem ordinaryPairedJetWord_coeff_measure (w : Window) (t : StagedTerm w)
    [Fact (0 < stagedTorus w)] :
    nativeOrdinaryPairedJetWord (packet7InitialRadius w.D) w.L (stagedTorus w)
      (stagedFieldUnit w) t.β t.dirs (t.coeff • t.kernel) =
      packet9ShellOfCoordinates t.ordinaryValue := by
  classical
  let c := packet7InitialRadius w.D
  let T := stagedTorus w
  let a := stagedFieldUnit w
  let b := basis (irDim c w.L)
  let : IsFiniteMeasure t.kernel.variation := t.finite_variation
  let : IsFiniteMeasure (referenceUV_restoreCoefficient T t.kernel).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T t.kernel)
  apply b.ext_elem_iff.mpr
  intro u
  change (basis _).coord u (nativeOrdinaryPairedJetWord c w.L T a t.β t.dirs (t.coeff • t.kernel)) =
    (basis _).coord u (packet9ShellOfCoordinates t.ordinaryValue)
  rw [stagedShell_coord, StagedTerm.ordinaryValue, finiteWindowTransferWord_coord]
  simp only [Fin.prod_univ_zero, mul_one]
  let F (y : Pos t.f 0) :=
    nativeOrdinaryLabelledRetainedRead c w.L T a (b.coord u) t.β
      (fun l => (t.dirs l).map ![(1,0),(0,1)]) (y ∘ Sum.inl)
  have hcoord : b.coord u
      (nativeOrdinaryPairedJetWord c w.L T a t.β t.dirs (t.coeff • t.kernel)) =
        ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (t.coeff • t.kernel)] := by
    simp [nativeOrdinaryPairedJetWord, b, F, nativeOrdinaryLabelledRetainedRead, Module.Basis.coord_apply, Finsupp.single_apply]
  rw [hcoord, referenceUV_restoreCoefficient_smul]
  obtain ⟨hm, B, hb⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c w.L T a
    (b.coord u) t.β (fun l => (t.dirs l).map ![(1,0),(0,1)])
  exact pair_smul_coefficient _ F (hm.comp (Measurable.of_eval fun _ => measurable_pi_apply _))
    B (fun y => hb (y ∘ Sum.inl)) t.coeff

private theorem ordinaryJetMass_coeff_measure_eq_staged (w : Window) (j : ℕ)
    (κ H : ℝ) (hH : 0 ≤ H) (t : StagedTerm w)
    [Fact (0 < stagedScale j * stagedTorus w)] :
    ordinaryJetMass (stagedTorus w) κ H (stagedScale j) (stagedScale j) t.dirs
      (t.coeff • t.kernel) = ‖t.coeff‖ₑ * stagedOrdinaryMass w H κ j t.dirs t.kernel := by
  let r := stagedScale j
  have hr : 0 < r := stagedScale_pos j
  have hBase : 0 ≤ (H * Real.sqrt r) ^ t.f * r ^ ordinaryJetOrder t.dirs := by positivity
  have hCoeff : H ^ t.f * (Real.sqrt r) ^ t.f * r ^ ordinaryJetOrder t.dirs / r ^ 2 =
      ((H * Real.sqrt r) ^ t.f * r ^ ordinaryJetOrder t.dirs) * ((r ^ 2)⁻¹) := by
    rw [mul_pow, div_eq_mul_inv]
  unfold ordinaryJetMass stagedOrdinaryMass stagedAnchoredVariation
  rw [VectorMeasure.variation_smul, lintegral_smul_measure]
  simp only [ENNReal.smul_def, smul_eq_mul]
  rw [show H ^ t.f * (Real.sqrt (stagedScale j)) ^ t.f *
      (stagedScale j) ^ ordinaryJetOrder t.dirs / (stagedScale j) ^ 2 = _ from hCoeff,
    ENNReal.ofReal_mul hBase]
  dsimp only [stagedTorus, r]
  rw [← enorm_eq_nnnorm]
  ac_rfl

/-- Absolute vacuum-log summability below the staged ordinary cap. -/
@[expose] def Packet9StagedVacuumLogBelowCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) (H₀ t₀ : ℝ) : Prop :=
  ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
    (L : ℝ) (hL : 0 < L) (N : ℕ),
    let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
    ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ stagedScale j * L →
    ∀ (κ H : ℝ), 0 ≤ κ → H₀ ≤ H →
    ∀ a₀ : PreparedCoords w, stagedOrdinaryNuExt w H κ j a₀ ≤ ENNReal.ofReal t₀ →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (stagedStepCov w g j)
        (substitute (packet9ShellOfCoordinates a₀)) n)‖)

/-- The labelled vacuum estimate with a field-weight floor admitted by the
staged cluster consumer. supplies the bound on the donor Gram constant. -/
@[expose] def Packet9StagedVacuumFieldWeightFloor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) : Prop :=
  ∃ H₀ t₀ : ℝ, 0 < H₀ ∧ H₀ ≤ 20 * Real.sqrt stagedWordConst ∧ 0 < t₀ ∧
    Packet9StagedLabelledVacuumEstimate P H₀ t₀

/-- The bounded Gram witness fits the field weight used by the staged cluster estimate. -/
theorem packet9StagedVacuumFieldWeightFloor_holds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    Packet9StagedVacuumFieldWeightFloor P := by
  obtain ⟨Γ, t₀, hΓ, hΓbound, ht₀, hLog⟩ :=
    stagedVacuumLog_summable_of_labelledInput_withGammaBound P
  have hΓpos := zero_lt_one.trans_le hΓ
  refine ⟨16 * Real.sqrt Γ, t₀, by positivity, ?_, ht₀, hLog⟩
  have hπ : 0 < Real.pi^2 := by positivity
  have hπupper : Real.pi^2 ≤ 16 := by
    have h := mul_le_mul Real.pi_lt_four.le Real.pi_lt_four.le Real.pi_pos.le
      (by norm_num : (0 : ℝ) ≤ 4)
    simpa only [pow_two] using h.trans (by norm_num : (4 : ℝ) * 4 ≤ 16)
  have hA : max 1 (384 / Real.pi^2) ≤ stagedWordConst := by
    unfold stagedWordConst stagedCovConst
    rw [max_le_iff]
    constructor
    · rw [← mul_div_assoc, le_div_iff₀ hπ, one_mul]
      exact hπupper.trans (by norm_num)
    · rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by norm_num) hπ.le
  calc
    _ ≤ 16 * Real.sqrt stagedWordConst :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hΓbound.trans hA)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

private theorem stagedVacuumLog_belowCap_of_labelledEstimate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) {H₀ t₀ : ℝ}
    (hH₀ : 0 < H₀) (ht₀ : 0 < t₀) (hLog : Packet9StagedLabelledVacuumEstimate P H₀ t₀) :
    Packet9StagedVacuumLogBelowCap P H₀ t₀ := by
  classical
  intro i g j L hL N w hz hside κ H hκ hH a₀ hcap
  let T := stagedTorus w
  let r := stagedScale j
  let : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  let : Fact (0 < r * T) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  let : Fact (0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L) :=
    ⟨mul_pos (packet7InitialRadius_half_pos _) hL⟩
  let : Fact (0 < stagedScale j * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)) :=
    ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos _) hL)⟩
  have hlt : ENNReal.ofReal t₀ < ENNReal.ofReal (2 * t₀) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht₀.le).mpr (by linarith)
  have h := hcap.trans_lt hlt
  unfold stagedOrdinaryNuExt at h
  rw [iInf_lt_iff] at h
  obtain ⟨l, hl⟩ := h
  rw [iInf_lt_iff] at hl
  obtain ⟨hval, hcost⟩ := hl
  let I := Fin l.length
  let t (i : I) := l[i]
  let U (i : I) := (t i).coeff • (t i).kernel
  let hFin (i : I) : IsFiniteMeasure (U i).variation := by
    let : IsFiniteMeasure (t i).kernel.variation := (t i).finite_variation
    change IsFiniteMeasure ((t i).coeff • (t i).kernel).variation
    rw [VectorMeasure.variation_smul]
    infer_instance
  refine hLog i g j L hL N hz hside κ H t₀ hκ hH ht₀.le le_rfl a₀
    (fun i : I => (t i).f) (fun i => lt_of_lt_of_le zero_lt_two (t i).two_le)
    (fun i => (t i).even_f) (fun i => (t i).β) (fun i => (t i).dirs) (fun i => (t i).dirs_len) U ?_
  dsimp only
  constructor
  · have hMass := list_map_sum_eq_fin l (fun τ => ‖τ.coeff‖ₑ * stagedOrdinaryMass w H κ j τ.dirs τ.kernel)
    rw [hMass] at hcost
    have hBudget : (∑ i : I, ‖(t i).coeff‖ₑ *
        stagedOrdinaryMass w H κ j (t i).dirs (t i).kernel) ≤ ENNReal.ofReal (2 * t₀) :=
      hcost.le
    refine le_trans (le_of_eq ?_) hBudget
    exact Finset.sum_congr rfl fun k _ =>
      ordinaryJetMass_coeff_measure_eq_staged w j κ H (hH₀.le.trans hH) (t k)
  · intro u
    let mask := nativeReceivingLowModeProjection (packet7InitialRadius w.D) L j
    have hAlg : (∑ i : I, packet9ShellOfCoordinates (t i).ordinaryValue) =
        packet9ShellOfCoordinates a₀ := by
      apply (basis _).ext_elem_iff.mpr
      intro S
      change (basis _).coord S (∑ i : I, packet9ShellOfCoordinates (t i).ordinaryValue) =
        (basis _).coord S (packet9ShellOfCoordinates a₀)
      simp only [map_sum, stagedShell_coord]
      have hv := congrFun hval S
      rw [stagedOrdinaryListValue, list_map_sum_eq_fin, Finset.sum_apply] at hv
      exact hv
    calc
      _ = ∑ i : I, (basis _).coord u (mask (packet9ShellOfCoordinates (t i).ordinaryValue)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact congrArg (fun x => (basis _).coord u (mask x))
          (ordinaryPairedJetWord_coeff_measure w (t i))
      _ = _ := (map_sum ((basis _).coord u) _ _).symm.trans
        (congrArg ((basis _).coord u) ((map_sum mask _ _).symm.trans (congrArg mask hAlg)))

/-- The finite labelled vacuum estimate gives an ordinary cap at some positive
field-weight floor and activity threshold. -/
theorem stagedVacuumLog_summable_of_ordinaryCap
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ H₀ t₀ : ℝ, 0 < H₀ ∧ 0 < t₀ ∧ Packet9StagedVacuumLogBelowCap P H₀ t₀ := by
  obtain ⟨H₀, t₀, hH₀, ht₀, hLog⟩ := stagedVacuumLog_summable_of_labelledInput P
  exact ⟨H₀, t₀, hH₀, ht₀, stagedVacuumLog_belowCap_of_labelledEstimate P hH₀ ht₀ hLog⟩

/-- At the consumer's field-weight floor the ordinary cap gives
vacuum-log summability on the same selected member. -/
theorem stagedVacuumLog_summable_of_ordinaryCap_of_fieldWeightFloor
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (hFieldWeightFloor : Packet9StagedVacuumFieldWeightFloor P) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      Packet9StagedVacuumLogBelowCap P (20 * Real.sqrt stagedWordConst) t₀ := by
  obtain ⟨H₀, t₀, hH₀, hFloor, ht₀, hLog⟩ := hFieldWeightFloor
  have hCap := stagedVacuumLog_belowCap_of_labelledEstimate P hH₀ ht₀ hLog
  refine ⟨t₀, ht₀, ?_⟩
  intro i g j L hL N w hz hSide κ H hκ hH a₀ hMass
  exact hCap i g j L hL N hz hSide κ H hκ (hFloor.trans hH) a₀ hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
