-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialVacuumArity
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialAnalytic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-! # Analyticity of each signed first-shell row on the marked ball -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology Lozenge
open scoped ENNReal NNReal

/-- Each initial field coefficient is analytic at every point of the
marked first-step ball. The ordering sign and the Fermi phase are
constant along this whole ball (Theorem 5.13 [`thm:bulk-first-step`]). -/
theorem coefficientRgFirstStepSourceField_analyticOnNhd_of_markedNorm
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (F : Finset CoefficientRgEdge)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    AnalyticOnNhd ℂ (fun A : CoefficientRgFiniteSource F =>
      coefficientRgFirstStepSourceField w p A n α x) (Metric.eball 0 (ρ : ℝ≥0∞)) := by
  letI : DecidableEq FieldOccurrence := LinearOrder.toDecidableEq
  intro A hA
  by_cases hn : 2 ≤ n ∧ ∀ i, (α i).2 = JetMultiIndex.zero
  · let labels := fun i => (α i).1
    let occ := initialEndpoint_originalTuple labels (fun i => -x i)
    let S := Finset.univ.image occ
    have hS : S.Nonempty := ⟨occ ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    obtain ⟨P, hP⟩ := coefficientRgFirstStepUltravioletSource_hasFPowerSeriesOnBall_of_weightedCoefficients
      (fun _ m => w S m) F (show (0 : ℝ) < ρ by exact_mod_cast hρ)
      (coefficientRgFirstStepSourcePart_summable_of_markedNorm w a c ρ h S hS F)
    have hU : AnalyticAt ℂ (fun A : CoefficientRgFiniteSource F =>
        coefficientRgFirstStepSourcePart w A S) A :=
      hP.analyticAt_of_mem (by simpa only [ENNReal.ofReal_coe_nnreal] using hA)
    have hsign : AnalyticAt ℂ (fun _ : CoefficientRgFiniteSource F =>
        initialEndpoint_orderingSign occ) A := analyticAt_const
    have hphase : AnalyticAt ℂ (fun _ : CoefficientRgFiniteSource F =>
        infraredFermiPhase p labels x) A := analyticAt_const
    simpa only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_left hn,
      coefficientRgTorusFirstStepOrderedBulkKernel, initialEndpoint_orderedSupport, labels, occ, S]
      using (hsign.fun_mul hU).fun_mul hphase
  · simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw, ite_eq_right hn]
    exact analyticAt_const

/-- Each signed first infrared vacuum row is analytic throughout the
common marked ball. This supplies the analytic input for identifying
its Taylor sum on a smaller ball (§5.5.1 [`sec:bulk-sources`]). -/
theorem sourceRGRunningVacuumTerm_zero_analyticOnNhd_of_markedNorm
    [LinearOrder FieldOccurrence]
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (h : firstBulkSourceMarkedNorm w a c ρ < ⊤) {F : Finset CoefficientRgEdge}
    (u : SourceRGRunningVacuumIndex) :
    AnalyticOnNhd ℂ (fun A : CoefficientRgFiniteSource F =>
      sourceRGRunningVacuumTerm D shells H V (coefficientRgFirstStepSourceField w D.shell.p)
        0 A u) (Metric.eball 0 (ρ : ℝ≥0∞)) := by
  classical
  intro A hA
  rcases u with ⟨r, d, M, z⟩
  simp only [sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, sourceRGSourceFieldDifference,
    jetKernelOneStepInputProduct]
  refine analyticAt_const.fun_mul (analyticAt_const.fun_mul (AnalyticAt.fun_mul ?_ analyticAt_const))
  apply Finset.analyticAt_fun_prod
  intro i _
  simp only [sourceRGRawMaskedInput]
  split_ifs
  · exact coefficientRgFirstStepSourceField_analyticOnNhd_of_markedNorm w a c ρ hρ h
      D.shell.p F _ _ _ A hA
  · exact analyticAt_const
  · exact analyticAt_const

/-- Bounding one analytic row by all its ordered basis readouts
controls the multilinear operator norm, with no additional Taylor
factorial (§5.5.1 [`sec:bulk-sources`]). -/
theorem coefficientRgSourceTaylor_operatorNorm_le {F : Finset CoefficientRgEdge}
    (f : CoefficientRgFiniteSource F → ℂ) (n : ℕ) :
    ‖((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f 0‖ ≤
      ∑ e : Fin n → F, ‖coefficientRgSourceTaylorReadout f e‖ := by
  classical
  let p := ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f 0
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro A
  have hA (i : Fin n) : (∑ e : F, A i e • Pi.single e (1 : ℂ)) = A i := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single v]
    · simp
    · intro e _ he
      simp [Pi.single_eq_of_ne (Ne.symm he)]
    · simp
  have hExpand : p A = ∑ e : Fin n → F, (∏ i, A i (e i)) *
      coefficientRgSourceTaylorReadout f e := by
    conv_lhs => rw [← show (fun i => ∑ e : F, A i e • Pi.single e (1 : ℂ)) = A from funext hA]
    have h := p.toMultilinearMap.map_sum (fun (i : Fin n) (e : F) => A i e • Pi.single e (1 : ℂ))
    simpa only [MultilinearMap.map_smul_univ, smul_eq_mul, ContinuousMultilinearMap.coe_coe,
      p, ContinuousMultilinearMap.smul_apply, coefficientRgSourceTaylorReadout] using h
  change ‖p A‖ ≤ _
  rw [hExpand, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [norm_mul, norm_prod, mul_comm (‖coefficientRgSourceTaylorReadout f e‖)]
  exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => norm_le_pi_norm _ (e i))) (norm_nonneg _)

/-- If the operator-norm Taylor majorant is summable at a radius,
an analytic row equals its derivative Taylor series throughout that
ball. Only analyticity of the row is needed on the whole ball. -/
theorem coefficientRgSource_hasPowerSeries_of_analyticOnNhd_and_taylorMajorant
    {F : Finset CoefficientRgEdge} (f : CoefficientRgFiniteSource F → ℂ)
    {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (h : Summable fun n : ℕ => ‖((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f 0‖ * R ^ n) :
    HasFPowerSeriesOnBall f (fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f 0)
      0 (ENNReal.ofReal R) := by
  let p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource F) ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f 0
  have hr : ENNReal.ofReal R ≤ p.radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
    exact p.le_radius_of_summable h
  have hr₀ : 0 < ENNReal.ofReal R := ENNReal.ofReal_pos.mpr hR
  have hp := (p.hasFPowerSeriesOnBall (hr₀.trans_le hr)).mono hr₀ hr
  have hball : Metric.eball (0 : CoefficientRgFiniteSource F) (ENNReal.ofReal R) =
      Metric.ball 0 R := by
    ext A
    simp only [Metric.mem_eball, edist_lt_ofReal, Metric.mem_ball]
  have hg : AnalyticOnNhd ℂ p.sum (Metric.ball 0 R) := hball ▸ hp.analyticOnNhd
  have h0 : (0 : CoefficientRgFiniteSource F) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
  obtain ⟨q, r, hq⟩ := hf 0 h0
  have he : f =ᶠ[𝓝 0] p.sum := by
    filter_upwards [Metric.eball_mem_nhds (0 : CoefficientRgFiniteSource F) hq.r_pos] with A hA
    have hs : HasSum (fun n => p n (fun _ => A)) (f A) := by
      simpa only [p, zero_add, ContinuousMultilinearMap.smul_apply] using hq.hasSum_iteratedFDeriv hA
    exact hs.tsum_eq.symm
  have hEq := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_ball (0 : CoefficientRgFiniteSource F)
    R).isPreconnected h0 he
  refine hp.congr (fun A hA => ?_)
  simpa only [zero_add] using (hEq (hball ▸ hA)).symm

private theorem summable_weighted_of_geometric {I : Type*} (a : ℕ → I → ℝ)
    (ha : ∀ n i, 0 ≤ a n i) {B R : ℝ}
    (hs : ∀ n, Summable (a n) ∧ ∑' i, a n i ≤ B ^ n)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hBR : B * R ≤ 1 / 2) :
    Summable fun z : ℕ × I => a z.1 z.2 * R ^ z.1 := by
  apply (summable_prod_of_nonneg (f := fun z : ℕ × I => a z.1 z.2 * R ^ z.1)
    (fun z => mul_nonneg (ha z.1 z.2) (pow_nonneg hR _))).mpr
  refine ⟨fun n => (hs n).1.mul_right (R ^ n), ?_⟩
  apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).of_nonneg_of_le
    (fun n => tsum_nonneg fun i => mul_nonneg (ha n i) (pow_nonneg hR _))
  intro n
  change (∑' i : I, a n i * R ^ n) ≤ (1 / 2 : ℝ) ^ n
  rw [tsum_mul_right]
  refine (mul_le_mul_of_nonneg_right (hs n).2 (pow_nonneg hR _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hB hR) hBR _

private theorem summable_weighted_leftSection {I J : Type*} {a : I × J → ℝ}
    (h : Summable a) (j : J) : Summable (fun i => a (i, j)) := by
  let e (i : I) := (i, j)
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  exact h.comp_injective he

private theorem coefficientRgSourceTaylorReadout_sum_rows
    {I : Type*} {E : Finset CoefficientRgEdge} {R : ℝ≥0∞}
    (f : I → CoefficientRgFiniteSource E → ℂ) (G : CoefficientRgFiniteSource E → ℂ)
    (hf : ∀ u, AnalyticAt ℂ (f u) 0)
    (h : ∀ n : ℕ, Summable fun u => ‖((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f u) 0‖)
    (hG : HasFPowerSeriesOnBall G
      (fun n => ∑' u, ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f u) 0) 0 R)
    {n : ℕ} (e : Fin n → E) :
    coefficientRgSourceTaylorReadout G e = ∑' u, coefficientRgSourceTaylorReadout (f u) e := by
  classical
  let v (i : Fin n) : CoefficientRgFiniteSource E := Pi.single (e i) 1
  let row (u : I) := ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f u) 0
  have hrow (σ : Equiv.Perm (Fin n)) :
      (∑' u, row u) (fun i => v (σ i)) = ∑' u, row u v := by
    rw [ContinuousMultilinearMap.tsum_eval (h n).of_norm]
    apply tsum_congr
    intro u
    change ((n.factorial : ℂ)⁻¹) * iteratedFDeriv ℂ n (f u) 0 (v ∘ σ) =
      ((n.factorial : ℂ)⁻¹) * iteratedFDeriv ℂ n (f u) 0 v
    rw [(hf u).contDiffAt.iteratedFDeriv_comp_perm v σ]
  have hderiv := hG.iteratedFDeriv_eq_sum_of_completeSpace v
  change iteratedFDeriv ℂ n G 0 v =
    ∑ σ : Equiv.Perm (Fin n), (∑' u, row u) (fun i => v (σ i)) at hderiv
  change ((n.factorial : ℂ)⁻¹) * iteratedFDeriv ℂ n G 0 v = ∑' u, row u v
  simp_rw [hderiv, hrow]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem sourceRGSourceOnlyScaleTerm_hasPowerSeries_of_basisMajorant
    (D : AdaptedInfraredCutoffData)
    (shells : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory)
    (V : JetKernel D.shell.p) {E : Finset CoefficientRgEdge}
    (δ : CoefficientRgFiniteSource E → SourceRGRawKernel) (j : ℕ)
    {L R : ℝ} (hR : 0 < R) (hL : 0 ≤ L) (hPacking : L * (E.card : ℝ) * R ≤ 1 / 2) :
    let f (u : SourceRGRunningVacuumIndex) (A : CoefficientRgFiniteSource E) :=
      sourceRGRunningVacuumTerm D shells H V δ j A u
    (∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 R)) →
    (∀ (n : ℕ) (e : Fin n → E),
      let row u := ‖coefficientRgSourceTaylorReadout (f u) e‖
      Summable row ∧ ∑' u, row u ≤ L ^ n) →
    (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (sourceRGSourceOnlyScaleTerm D shells H V δ j)
      p 0 (ENNReal.ofReal R)) ∧
    ∀ (n : ℕ) (e : Fin n → E),
      coefficientRgSourceTaylorReadout (sourceRGSourceOnlyScaleTerm D shells H V δ j) e =
        ∑' u, coefficientRgSourceTaylorReadout (f u) e := by
  classical
  intro f hAnalytic hCoeff
  let p (u : SourceRGRunningVacuumIndex) : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ :=
    fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n (f u) 0
  have hsOp (n : ℕ) : (Summable fun u => ‖p u n‖) ∧
      ∑' u, ‖p u n‖ ≤ (L * (E.card : ℝ)) ^ n := by
    let major (u : SourceRGRunningVacuumIndex) := ∑ e : Fin n → E,
      ‖coefficientRgSourceTaylorReadout (f u) e‖
    have hsum : Summable major := summable_sum fun e _ => (hCoeff n e).1
    have hdom (u) : ‖p u n‖ ≤ major u := coefficientRgSourceTaylor_operatorNorm_le (f u) n
    have hp := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
    refine ⟨hp, (hp.tsum_le_tsum hdom hsum).trans ?_⟩
    dsimp only [major]
    rw [Summable.tsum_finsetSum (fun e _ => (hCoeff n e).1)]
    refine (Finset.sum_le_sum fun e _ => (hCoeff n e).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, mul_pow]
    ring
  let a (z : ℕ × SourceRGRunningVacuumIndex) := ‖p z.2 z.1‖ * R ^ z.1
  have hMajor : Summable a :=
    summable_weighted_of_geometric (fun n u => ‖p u n‖) (fun _ _ => norm_nonneg _)
      hsOp (mul_nonneg hL (Nat.cast_nonneg _)) hR.le hPacking
  have hp (u : SourceRGRunningVacuumIndex) : HasFPowerSeriesOnBall (f u) (p u) 0
      (ENNReal.ofReal R) := by
    have hu : Summable (fun n : ℕ => ‖p u n‖ * R ^ n) :=
      summable_weighted_leftSection (a := a) hMajor u
    exact coefficientRgSource_hasPowerSeries_of_analyticOnNhd_and_taylorMajorant (f u) hR (hAnalytic u) hu
  have hP := sourceRGSourceOnlyScaleTerm_hasPowerSeries_of_rowMajorant D shells H V δ j hR p hp hMajor
  exact ⟨⟨_, hP⟩, fun n e => coefficientRgSourceTaylorReadout_sum_rows f _
    (fun u => (hp u).analyticAt) (fun n => (hsOp n).1) hP e⟩

/-- The actual first running vacuum shell admits the power series
obtained by summing its signed rows on a finite-support disc. The
radius uses the marked first step, the common tree budgets, and the
support size, as in the source estimate in the proof of Theorem 5.34 [`thm:bulk-source-functional`]. -/
theorem movingFirstStepVacuum_hasPowerSeries_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M₀ sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    (hDegree : 16 * Real.sqrt (Cgram * infraredScale D.shell 0) / min 1 c.val ≤ 1 / 2)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSampledSourceFreeInput D shells H V 0).normAt κ ρ (infraredScale D.shell 0)).toReal ≤ 1 / 4)
    (E : Finset CoefficientRgEdge) {R : ℝ}
    (hR : 0 < R) (hDisc : R ≤ (ρm : ℝ))
    (hPacking : (4 * max 1 (Cpoint / Cgram) * max 1 (16 * B.toReal) * (ρm : ℝ)⁻¹) *
      (E.card : ℝ) * R ≤ 1 / 2) :
    let G₀ := sourceRGSourceOnlyScaleTerm D shells H V (F := E)
      (coefficientRgFirstStepSourceField (movingFirstStepBulkKernel Q Kf L₀ M₀ sites y) D.shell.p) 0
    (∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) G₀ p 0 (ENNReal.ofReal R)) ∧
    ∀ (n : ℕ) (e : Fin n → E), ‖coefficientRgSourceTaylorReadout G₀ e‖ ≤
      (4 * max 1 (Cpoint / Cgram) * max 1 (16 * B.toReal) * (ρm : ℝ)⁻¹) ^ n *
        Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (infraredScale D.shell 0 *
          coefficientRgEdgeTupleDiameter (fun j => (e j).val)))) := by
  classical
  intro G₀
  let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
  let L := 4 * max 1 (Cpoint / Cgram) * max 1 (16 * B.toReal) * (ρm : ℝ)⁻¹
  let f (u : SourceRGRunningVacuumIndex) (A : CoefficientRgFiniteSource E) :=
    sourceRGRunningVacuumTerm D shells H V (coefficientRgFirstStepSourceField w D.shell.p) 0 A u
  have hzero (u : SourceRGRunningVacuumIndex) : f u 0 = 0 := by
    rcases u with ⟨r, d, M, z⟩
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp M.property).2
    dsimp only [f, sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, jetKernelOneStepInputProduct,
      sourceRGSourceFieldDifference]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [sourceRGRawMaskedInput, hi, coefficientRgFirstStepSourceField_zero w D.shell.p E]
  have hCoeff (n : ℕ) (e : Fin n → E) :
      let row u := ‖coefficientRgSourceTaylorReadout (f u) e‖
      Summable row ∧ ∑' u, row u ≤ L ^ n := by
    intro row
    cases n with
    | zero =>
      have he (u) : row u = 0 := by
        simp [row, coefficientRgSourceTaylorReadout, iteratedFDeriv_zero_apply, hzero]
      rw [show row = (fun _ => 0) from funext he]
      exact ⟨summable_zero, by simp⟩
    | succ n =>
      have h := movingFirstStepVacuumTaylorRows_summable_of_budgets Q Kf L₀ M₀ sites y
        a₀ c ρm hρm B hB hMarked D shells H V hρ hCpoint G hpoint hs₁ hScale hU hOrdinary hDegree
        hSmall (⟨0, Nat.succ_pos _⟩ : Fin (n + 1)) e
      let A := Real.exp (κ / Real.sqrt 2 * Real.sqrt (infraredScale D.shell 0 *
        coefficientRgEdgeTupleDiameter (fun j => (e j).val)))
      have hA : 1 ≤ A := Real.one_le_exp (by have := G.kappa_nonneg; positivity)
      have ht (u : SourceRGRunningVacuumIndex) : row u ≤ A * row u :=
        le_mul_of_one_le_left (norm_nonneg _) hA
      have hsum := h.1.of_nonneg_of_le (fun u => norm_nonneg (coefficientRgSourceTaylorReadout (f u) e)) ht
      exact ⟨hsum, (hsum.tsum_le_tsum ht h.1).trans h.2⟩
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hAn (u : SourceRGRunningVacuumIndex) : AnalyticOnNhd ℂ (f u) (Metric.ball 0 R) := by
    intro A hA
    have hAb : A ∈ Metric.eball (0 : CoefficientRgFiniteSource E) (ρm : ℝ≥0∞) := by
      rw [Metric.mem_eball, ← ENNReal.ofReal_coe_nnreal, edist_lt_ofReal]
      exact (Metric.mem_ball.mp hA).trans_le hDisc
    exact sourceRGRunningVacuumTerm_zero_analyticOnNhd_of_markedNorm D shells H V
      w a₀ c ρm hρm (hMarked.trans_lt hB) u A hAb
  obtain ⟨hG, hSum⟩ := sourceRGSourceOnlyScaleTerm_hasPowerSeries_of_basisMajorant D shells H V
    (coefficientRgFirstStepSourceField w D.shell.p) 0 hR hL hPacking hAn hCoeff
  refine ⟨hG, ?_⟩
  intro n e
  rw [show coefficientRgSourceTaylorReadout G₀ e = ∑' u,
    coefficientRgSourceTaylorReadout (f u) e from hSum n e]
  refine (norm_tsum_le_tsum_norm (hCoeff n e).1).trans ?_
  cases n with
  | zero =>
    simp only [coefficientRgSourceTaylorReadout, iteratedFDeriv_zero_apply, hzero,
      mul_zero, norm_zero, tsum_zero]
    positivity
  | succ n =>
    have h := (movingFirstStepVacuumTaylorRows_summable_of_budgets Q Kf L₀ M₀ sites y
      a₀ c ρm hρm B hB hMarked D shells H V hρ hCpoint G hpoint hs₁ hScale hU hOrdinary hDegree
      hSmall (⟨0, Nat.succ_pos _⟩ : Fin (n + 1)) e).2
    let t := κ / Real.sqrt 2 * Real.sqrt (infraredScale D.shell 0 *
      coefficientRgEdgeTupleDiameter (fun j => (e j).val))
    change (∑' u, Real.exp t * ‖coefficientRgSourceTaylorReadout (f u) e‖) ≤ L ^ (n + 1) at h
    rw [tsum_mul_left, mul_comm] at h
    change _ ≤ L ^ (n + 1) * Real.exp (-t)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos t)).mpr h

/-- The first running vacuum shell of the tied sampled flow has a
positive disc for each finite source set. Its pointwise coefficient
bound is independent of that set and applies to the intrinsic tuple
readout, including repeated edge labels (eq. (5.34) [`eq:source-shell-pointwise`]; the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem movingFirstStepVacuum_zeroTaylor_of_budgets
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L₀ : ℕ+) (M₀ : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q Kf L₀ M₀ sites y)
      a₀ c ρm ≤ B)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing D shells 0) κ
      (infraredScale D.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D shells 0).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hs₁ : infraredScale D.shell 0 ≤ 1)
    (hScale : κ * Real.sqrt (infraredScale D.shell 0) ≤ a₀.val)
    (hU : (sourceRGSampledSourceFreeInput D shells H V 0).FiniteAt κ ρ (infraredScale D.shell 0))
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    (hDegree : 16 * Real.sqrt (Cgram * infraredScale D.shell 0) / min 1 c.val ≤ 1 / 2)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSampledSourceFreeInput D shells H V 0).normAt κ ρ (infraredScale D.shell 0)).toReal ≤ 1 / 4)
    : let w := movingFirstStepBulkKernel Q Kf L₀ M₀ sites y
      let G₀ (E : Finset CoefficientRgEdge) := sourceRGSourceOnlyScaleTerm D shells H V (F := E)
        (coefficientRgFirstStepSourceField w D.shell.p) 0
      let C := 4 * max 1 (Cpoint / Cgram) * max 1 (16 * B.toReal) * (ρm : ℝ)⁻¹
      let R (E : Finset CoefficientRgEdge) := min (ρm : ℝ) ((2 * (1 + C * E.card))⁻¹)
      (∀ E, 0 < R E ∧ ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ) (G₀ E) p 0 (ENNReal.ofReal (R E))) ∧
      ∀ (m : ℕ) (e : Fin m → CoefficientRgEdge), ‖coefficientRgSourceTupleReadout G₀ e‖ ≤
        C ^ m * Real.exp (-(κ / Real.sqrt 2 * Real.sqrt
          (infraredScale D.shell 0 * coefficientRgEdgeTupleDiameter e))) := by
  intro w G₀ C R
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb (E : Finset CoefficientRgEdge) : 0 < 2 * (1 + C * (E.card : ℝ)) := by positivity
  have hR (E : Finset CoefficientRgEdge) : 0 < R E :=
    lt_min (by exact_mod_cast hρm) (inv_pos.mpr (hb E))
  have hPacking (E : Finset CoefficientRgEdge) : C * (E.card : ℝ) * R E ≤ 1 / 2 := by
    calc
      _ ≤ C * (E.card : ℝ) * (2 * (1 + C * (E.card : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        exact (div_le_iff₀ (hb E)).mpr (by ring_nf; linarith)
  have h := fun E => movingFirstStepVacuum_hasPowerSeries_of_budgets Q Kf L₀ M₀ sites y a₀ c ρm hρm
    B hB hMarked D shells H V hρ hCpoint G hpoint hs₁ hScale hU hOrdinary hDegree hSmall E
    (hR E) (min_le_left _ _) (hPacking E)
  refine ⟨fun E => ⟨hR E, (h E).1⟩, ?_⟩
  intro m e
  let E := coefficientRgSourceTupleSupport e
  let e' (i : Fin m) : E :=
    ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  exact (h E).2 m e'

end TiltedIsing.Impl.RG

end
