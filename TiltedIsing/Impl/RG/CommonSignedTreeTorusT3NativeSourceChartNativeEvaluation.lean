-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartNativeEvaluatedMass
import TiltedIsing.Impl.RG.CoefficientRgSourceTupleExpansion
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeAritySmall

/-! # The whole-support chart norm from the native source series -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The positive source series uses the intrinsic tuple readout of the
running input. The ordinary term has zero positive Taylor coefficients. -/
theorem runningSourceFieldDifference_hasSum_positiveTuple_of_powerSeries
    (T : Packet8NativeTrajectoryAt hb hx w d) (j n : ℕ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) {rad : ℝ≥0∞} (hX : X ∈ Metric.eball 0 rad) :
    let δ (A : CoefficientRgFiniteSource E) :=
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j A n a x
    (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) δ p 0 rad) →
    HasSum (fun k : ℕ => ∑ e : Fin (k + 1) → E,
      (∏ i, X (e i)) * coefficientRgSourceTupleReadout
        (fun F A => T.runningSourceInput j F A n a x) (Subtype.val ∘ e)) (δ X) := by
  classical
  intro δ ⟨p, hp⟩
  let G (F : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource F) :=
    T.runningSourceInput j F A n a x
  have hG : AnalyticAt ℂ (G E) 0 := analyticAt_const.fun_add hp.analyticAt
  have hCompat {k : ℕ} (e : Fin (k + 1) → E) :
      coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
        coefficientRgSourceTaylorReadout δ e := by
    let S := coefficientRgSourceTupleSupport (Subtype.val ∘ e)
    have hSE : S ⊆ E := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact (e i).property
    let e₀ (i : Fin (k + 1)) : S :=
      ⟨(e i).val, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    obtain ⟨r, hr, hBall⟩ := hG.exists_ball_analyticOnNhd
    have hEq : coefficientRgSourceTupleReadout G (Subtype.val ∘ e) =
        coefficientRgSourceTaylorReadout (G E) e :=
      coefficientRgSourceTaylorReadout_eq_of_extension
        (coefficientRgSourceExtendTo S E) Metric.isOpen_ball (Metric.mem_ball_self hr)
        hBall.contDiffOn_of_completeSpace
        (Filter.Eventually.of_forall fun A => (congrArg (fun R : SourceRGRawKernel => R n a x)
          (T.runningSourceInput_extend j hSE A)).symm)
        e₀ e (fun i => coefficientRgSourceExtendTo_single hSE (e₀ i))
    exact hEq.trans (T.runningSourceInput_taylorReadout_eq_fieldDifference
      (Nat.succ_pos k) e j n a x hp.analyticAt)
  have h0 : δ 0 = 0 := by
    unfold δ
    simp only [sourceRGSourceFieldDifference_zero _ _ _ _ _ (T.sourceField_zero E)]
  have hS := coefficientRgSourceTaylor_hasSum_of_powerSeries hp hX
  have hSz : coefficientRgSourceTaylorSum 0 (coefficientRgSourceTaylorReadout δ) X = 0 := by
    simp [coefficientRgSourceTaylorSum, coefficientRgSourceTaylorReadout, h0]
  have hTail := (hasSum_nat_add_iff' 1).2 hS
  simp only [Finset.sum_range_one, hSz, sub_zero] at hTail
  refine hTail.congr_fun fun k => ?_
  unfold coefficientRgSourceTaylorSum
  exact Finset.sum_congr rfl fun e _ => by rw [mul_comm, hCompat e]

/-- The actual sourced part of the native running input has a weighted
whole-support norm, using the native analytic disc and the word budgets. -/
theorem runningSource_evaluatedPinnedMass_le_of_powerSeries
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) {M : ℕ} (f : Fin M → ℤ × ℤ)
    (hf : ∀ e : E, selectedPatchFourierCoord e.val.1 ∈ Set.range f)
    {r R B : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hB : 0 ≤ B)
    (hX : ‖X‖ ≤ r) (hPack : (E.card : ℝ) * r / R ≤ 1 / 2)
    (hWord : ∀ k (e : Fin (k + 1) → E),
      Summable (T.runningSourceWordRow j κ ρ (Subtype.val ∘ e)) ∧
        (∑' z, T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z) * R ^ (k + 1) ≤ B)
    {rad : ℝ≥0∞} (hRad : X ∈ Metric.eball 0 rad) :
    let δ (A : CoefficientRgFiniteSource E) := sourceRGSourceFieldDifference T.native T.shells
      T.prescription T.compensated T.sourceField j A
    let s := infraredScale T.native.shell j
    (∀ (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n a x) p 0 rad) →
    planarSourcedJetRowNorm f (fun n a x => δ X (n + 2) a x) 2 κ ρ s ≤
      ENNReal.ofReal (Real.exp (κ * Real.sqrt (s * planarTupleDiameter f)) * (s⁻¹ * B)) := by
  intro δ s hSeries
  exact T.runningSource_evaluatedPinnedMass_le_of_groupedWordSum j κ ρ hκ hρ E X f hf hr hR hB
    (fun e => (norm_le_pi_norm X e).trans hX) hPack hWord
    (fun n a x => T.runningSourceFieldDifference_hasSum_positiveTuple_of_powerSeries j (n + 2)
      a x X hRad (hSeries _ a x))

/-- A scale-zero cap absorbs the extra support diameter in the evaluated
chart. The area factor leaves the decaying scale times the running word
growth, so the same smallness conditions serve every shell. -/
theorem runningSource_evaluatedPinnedArity_le_half_of_powerSeries
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) {M : ℕ} (f : Fin M → ℤ × ℤ)
    (hf : ∀ e : E, selectedPatchFourierCoord e.val.1 ∈ Set.range f)
    {r R B Λ U P S : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hB : 0 ≤ B)
    (hΛ : 0 < Λ) (hP : 0 ≤ P) (hS : T.native.shell.dStar.val ≤ S)
    (hX : ‖X‖ ≤ r) (hPack : (E.card : ℝ) * r / R ≤ 1 / 2)
    (hBulk : Λ * U ≤ 1 / 4)
    (hSeed : T.native.shell.dStar.val *
      (Real.exp (κ * Real.sqrt (S * planarTupleDiameter f)) * B) * P ≤ 1 / 4)
    (hWord : ∀ k (e : Fin (k + 1) → E),
      Summable (T.runningSourceWordRow j κ ρ (Subtype.val ∘ e)) ∧
        (∑' z, T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z) * R ^ (k + 1) ≤ (7 / 6 : ℝ) ^ j * B)
    {rad : ℝ≥0∞} (hRad : X ∈ Metric.eball 0 rad) :
    let δ (A : CoefficientRgFiniteSource E) := sourceRGSourceFieldDifference T.native T.shells
      T.prescription T.compensated T.sourceField j A
    let s := infraredScale T.native.shell j
    (∀ (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n a x) p 0 rad) →
    let mass := planarSourcedJetRowNorm f (fun n a x => δ X (n + 2) a x) 2 κ ρ s
    mass < ⊤ ∧ Λ * U + (s ^ 2 * P) * mass.toReal ≤ 1 / 2 := by
  intro δ s hSeries mass
  let F := Real.exp (κ * Real.sqrt (S * planarTupleDiameter f))
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  have hMass := T.runningSource_evaluatedPinnedMass_le_of_powerSeries j κ ρ hκ hρ X f hf
    hr hR (B := (7 / 6 : ℝ) ^ j * B) (by positivity) hX hPack hWord hRad hSeries
  change mass ≤ _ at hMass
  have hfinite := hMass.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfinite, ?_⟩
  have hBound : mass.toReal ≤ F * (s⁻¹ * ((7 / 6 : ℝ) ^ j * B)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hMass
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hκ
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      ((infraredScale_le_dStar T.native.shell j).trans hS) (planarTupleDiameter_nonneg f))
  have hArity := nativeArity_le_half T.native.shell j (u := U) (B₀ := F * B) (Cp := P)
    (cΓ := 1) (factor := 1) hΛ (by positivity) (by simpa using hP) hBulk (by simpa [F] using hSeed)
  simp only [div_one, mul_one] at hArity
  change Λ * (U + (s * P / Λ) * ((7 / 6 : ℝ) ^ j * (F * B))) ≤ _ at hArity
  calc
    _ ≤ Λ * U + (s ^ 2 * P) * (F * (s⁻¹ * ((7 / 6 : ℝ) ^ j * B))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hBound (by positivity)) _
    _ = Λ * (U + (s * P / Λ) * ((7 / 6 : ℝ) ^ j * (F * B))) := by
      field_simp
    _ ≤ _ := hArity

/-- Shrinking the packed source disc pays the support diameter without
changing the original scale-zero arity reserve. -/
theorem runningSource_evaluatedPinnedArity_le_half_of_packedDisc
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (κ ρ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) {M : ℕ} (f : Fin M → ℤ × ℤ)
    (hf : ∀ e : E, selectedPatchFourierCoord e.val.1 ∈ Set.range f)
    {r R B Λ U P S : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hB : 0 ≤ B)
    (hΛ : 0 < Λ) (hP : 0 ≤ P) (hS : T.native.shell.dStar.val ≤ S)
    (hX : ‖X‖ ≤ r)
    (hPack : (E.card : ℝ) * r / R * Real.exp (κ * Real.sqrt (S * planarTupleDiameter f)) ≤ 1 / 2)
    (hBulk : Λ * U ≤ 1 / 4) (hSeed : T.native.shell.dStar.val * B * P ≤ 1 / 4)
    (hWord : ∀ k (e : Fin (k + 1) → E),
      Summable (T.runningSourceWordRow j κ ρ (Subtype.val ∘ e)) ∧
        (∑' z, T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z) * R ^ (k + 1) ≤ (7 / 6 : ℝ) ^ j * B)
    {rad : ℝ≥0∞} (hRad : X ∈ Metric.eball 0 rad) :
    let δ (A : CoefficientRgFiniteSource E) := sourceRGSourceFieldDifference T.native T.shells
      T.prescription T.compensated T.sourceField j A
    let s := infraredScale T.native.shell j
    (∀ (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
      ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (fun A => δ A n a x) p 0 rad) →
    let mass := planarSourcedJetRowNorm f (fun n a x => δ X (n + 2) a x) 2 κ ρ s
    mass < ⊤ ∧ Λ * U + (s ^ 2 * P) * mass.toReal ≤ 1 / 2 := by
  intro δ s hSeries mass
  let F := Real.exp (κ * Real.sqrt (S * planarTupleDiameter f))
  have hF : 0 < F := Real.exp_pos _
  let θ := F⁻¹
  have hθ : 0 < θ := inv_pos.mpr hF
  have hθ₁ : θ ≤ 1 := inv_le_one_of_one_le₀
    (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  have hPack' : (E.card : ℝ) * r / (R * θ) ≤ 1 / 2 := by
    rw [div_mul_eq_div_div, show θ = F⁻¹ by rfl, div_inv_eq_mul]
    exact hPack
  have hSeed' : T.native.shell.dStar.val * (F * (B * θ)) * P ≤ 1 / 4 := by
    have he : F * (B * θ) = B := by rw [mul_left_comm, show θ = F⁻¹ by rfl, mul_inv_cancel₀ hF.ne', mul_one]
    rw [he]
    exact hSeed
  apply T.runningSource_evaluatedPinnedArity_le_half_of_powerSeries j κ ρ hκ hρ
    X f hf hr (mul_pos hR hθ) (mul_nonneg hB hθ.le) hΛ hP hS hX hPack' hBulk hSeed' _ hRad hSeries
  intro k e
  obtain ⟨hSum, hMass⟩ := hWord k e
  refine ⟨hSum, ?_⟩
  rw [mul_pow, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hMass (pow_nonneg hθ.le _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hB
  rw [pow_succ' θ]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁) hθ.le).trans_eq (mul_one θ)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
