-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeMarked
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumArity
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningShellCaps
import TiltedIsing.Impl.Transfer.LastModeMovingQuotientShellBounds
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumMeasuredTaylor
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkWordMajorants
import Mathlib.Tactic

/-! # The native reserves `hRadius`, `hShell`, `hAnalytic`, `hMass` and `hMeasured`

* `jetWickAdaptedRadius_lt_pi`: `hRadius` for every adapted cutoff (the canonical proof in
  `HmsosCanonicalSampledCertifiedVacuumCoefficientStop`, which is generic in the cutoff).
* `nativeShellBounds_of_supportBound`: `hShell` on every native trajectory of small scale
  and near-unit normalization, from `runningShellCaps_of_supportBound`.
* `runningVacuum_analytic_mass_of_rowBounds`: for any seed, `hAnalytic`, the vanishing at
  zero and `hMass` on a disc of radius `R`, from analyticity of the field difference on that
  disc and absolute row bounds `C ^ m` at every positive source order, when
  `C |E| R < 1`.
* `nativeVacuumAnalyticMass_of_fixedMarkBudgets`: the same for the native seed from the
  premises of `shellSource_taylor_of_fixedMarkBudgets` (the row bounds are
  `runningVacuumTaylorRows_summable_of_fixedMarkBudgets_and_markedCard` at `k = 1`).
* `nativeMeasured_of_wordBudget`: `hMeasured` at a source `X` with `‖X‖ < r`, from the
  native series and word budget of `δ_j` on the disc of radius `r` (the canonical route
  `HmsosFiniteSourceCertificate.vacuumMeasuredColourTaylorAt` through
  `hmsosSampledShell_measuredVacuumColour_hasSum_of_analyticWord`).
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer Grassmann
open scoped Classical NNReal ENNReal

/-- **`hRadius`.** The adapted Wick radius of every shell of every adapted cutoff is
below `π`. -/
theorem jetWickAdaptedRadius_lt_pi (D : AdaptedInfraredCutoffData) (j : ℕ) :
    jetWickAdaptedRadius D j < Real.pi := by
  unfold jetWickAdaptedRadius
  refine lt_of_le_of_lt ?_ (lastMode_outerShell_chartRadius_lt_pi D j)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right (by norm_num)
    (div_nonneg D.shell.dStar.property.le (pow_pos zero_lt_two j).le)

/-- **`hAnalytic`, vanishing at zero and `hMass` from row bounds**, for any seed. -/
theorem runningVacuum_analytic_mass_of_rowBounds
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {E : Finset CoefficientRgEdge}
    (δ : CoefficientRgFiniteSource E → SourceRGRawKernel) (hδ : δ 0 = fun _ _ _ => 0)
    {C : ℝ} {R : ℝ≥0} (hC : 0 ≤ C) (hPacking : C * (E.card : ℝ) * R < 1) :
    let f (u : SourceRGRunningVacuumIndex) (A : CoefficientRgFiniteSource E) :=
      sourceRGRunningVacuumTerm D g H V δ j A u
    (∀ n α x, AnalyticOnNhd ℂ
      (fun A => sourceRGSourceFieldDifference D g H V δ j A n α x) (Metric.ball 0 (R : ℝ))) →
    (∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      Summable (fun u => ‖coefficientRgSourceTaylorReadout (f u) e‖) ∧
        ∑' u, ‖coefficientRgSourceTaylorReadout (f u) e‖ ≤ C ^ m) →
    (∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 (R : ℝ))) ∧ (∀ u, f u 0 = 0) ∧
    Summable (fun z : SourceRGRunningVacuumIndex × ℕ =>
      (∑ e : Fin z.2 → E, ‖coefficientRgSourceTaylorReadout (f z.1) e‖) * (R : ℝ) ^ z.2) := by
  intro f hAnalytic hRows
  have hzero (u : SourceRGRunningVacuumIndex) : f u 0 = 0 := by
    rcases u with ⟨r, d, M, z⟩
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp M.property).2
    dsimp only [f, sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, jetKernelOneStepInputProduct]
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    · simp
    · simp [sourceRGRawMaskedInput, hi, sourceRGSourceFieldDifference_zero D g H V δ hδ]
  have hRow (u : SourceRGRunningVacuumIndex) : AnalyticOnNhd ℂ (f u) (Metric.ball 0 (R : ℝ)) := by
    intro a ha
    rcases u with ⟨r, d, M, z⟩
    simp only [f, sourceRGRunningVacuumTerm, sourceRGVacuumForestRow, jetKernelOneStepInputProduct]
    refine analyticAt_const.fun_mul (analyticAt_const.fun_mul
      (AnalyticAt.fun_mul ?_ analyticAt_const))
    apply Finset.analyticAt_fun_prod
    intro i _
    simp only [sourceRGRawMaskedInput]
    split_ifs
    · exact hAnalytic _ _ _ a ha
    · exact analyticAt_const
    · exact analyticAt_const
  refine ⟨hRow, hzero, ?_⟩
  let mass (m : ℕ) (u : SourceRGRunningVacuumIndex) :=
    ∑ e : Fin m → E, ‖coefficientRgSourceTaylorReadout (f u) e‖
  let k := C * (E.card : ℝ)
  have hk₀ : 0 ≤ k := mul_nonneg hC (Nat.cast_nonneg _)
  have hMass (m : ℕ) : Summable (mass m) ∧ (∑' u, mass m u) ≤ k ^ m := by
    have hEach (e : Fin m → E) :
        Summable (fun u => ‖coefficientRgSourceTaylorReadout (f u) e‖) ∧
          ∑' u, ‖coefficientRgSourceTaylorReadout (f u) e‖ ≤ C ^ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have h0 : (fun u => ‖coefficientRgSourceTaylorReadout (f u) e‖) = fun _ => 0 := by
          funext u
          rw [coefficientRgSourceTaylorReadout_zero_order, hzero, norm_zero]
        rw [h0]
        exact ⟨summable_zero, by simp⟩
      · exact hRows hm.ne' e
    refine ⟨summable_sum fun e _ => (hEach e).1, ?_⟩
    change (∑' u, ∑ e : Fin m → E, ‖coefficientRgSourceTaylorReadout (f u) e‖) ≤ k ^ m
    rw [Summable.tsum_finsetSum (fun e _ => (hEach e).1)]
    refine (Finset.sum_le_sum fun e _ => (hEach e).2).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, k, mul_pow]
    ring
  let cost (z : ℕ × SourceRGRunningVacuumIndex) := mass z.1 z.2 * (R : ℝ) ^ z.1
  have hNonneg (z : ℕ × SourceRGRunningVacuumIndex) : 0 ≤ cost z :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (pow_nonneg R.2 _)
  have hCost : Summable cost := by
    apply (summable_prod_of_nonneg hNonneg).mpr
    refine ⟨fun m => (hMass m).1.mul_right ((R : ℝ) ^ m), ?_⟩
    have hGeom : Summable (fun m : ℕ => (k * R) ^ m) :=
      summable_geometric_of_lt_one (mul_nonneg hk₀ R.2) hPacking
    refine hGeom.of_nonneg_of_le (fun m => tsum_nonneg fun u => hNonneg (m, u)) (fun m => ?_)
    change (∑' u, mass m u * (R : ℝ) ^ m) ≤ _
    rw [tsum_mul_right, mul_pow]
    exact mul_le_mul_of_nonneg_right (hMass m).2 (pow_nonneg R.2 _)
  exact hCost.prod_symm

namespace Packet8NativeTrajectoryAt

open Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- **`hShell` on the native trajectories.** For a fixed support there are constants such
that every native trajectory with that support, scale at most `cap` and normalization
increments at most `η` carries the shell bounds at every shell. -/
theorem nativeShellBounds_of_supportBound (support : ℝ) (hsupport : 0 < support) :
    ∃ cap η κ Ci Cg : ℝ, 0 < cap ∧ 0 < η ∧ 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧
      ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
        {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
        (T : Packet8NativeTrajectoryAt hb hx w d), T.support = support →
        T.scale.val ≤ cap → (∀ j, |T.normalization.z j| ≤ η) →
      ∀ j, SourceRGShellBounds T.native j κ Ci Cg (T.shells j) := by
  obtain ⟨cap, η, κ, Ci, Cg, Cp, hcap, hη, hκ, hCi, hCg, -, h⟩ :=
    runningShellCaps_of_supportBound support hsupport
  exact ⟨cap, η, κ, Ci, Cg, hcap, hη, hκ, hCi, hCg,
    fun T hs hc hz j => (h T hs hc hz false j).1⟩

/-- **`hAnalytic` and `hMass` for the native seed**, from the premises of
`shellSource_taylor_of_fixedMarkBudgets` (with a general damping factor) and analyticity
of `δ_j` on the disc of radius `rad`, when `C |E| rad < 1`. -/
theorem nativeVacuumAnalyticMass_of_fixedMarkBudgets
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    (B : ℕ → ℕ → ℝ) (hB : ∀ f m, 0 ≤ B f m)
    (Bfix : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    (hOrdinary : 4 * Real.sqrt Cgram ≤ ρ)
    {Cmark R damp : ℝ} (hCmark : 0 ≤ Cmark) (hR : 0 ≤ R) (hdamp : 0 < damp)
    (hdamp₁ : damp ≤ 1)
    (hDegree : ∀ m : ℕ, m ≠ 0 →
      let a (n : ℕ) := (8 * Real.sqrt (Cgram * infraredScale T.native.shell j)) ^ (n + 2) *
        B (n + 2) m
      Summable a ∧ ∑' n, a n ≤ (Cmark * damp) * R ^ m)
    (hSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κ ρ
        (infraredScale T.native.shell j)).toReal ≤ 1 / 4)
    (hCap : ∀ f l (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l)
    (E : Finset CoefficientRgEdge) {rad : ℝ≥0} :
    (∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0) →
    T.RunningVacuumFixedMarkBudget j κ Bfix →
    (∀ n α x, AnalyticOnNhd ℂ
      (fun A : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated (T.seed E) j A n α x) (Metric.ball 0 (rad : ℝ))) →
    let C := 4 * max 1 (Cpoint / Cgram) * max 1 (4 * Cmark) * R
    C * (E.card : ℝ) * rad < 1 →
    let f (u : SourceRGRunningVacuumIndex) (a : CoefficientRgFiniteSource E) :=
      sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated (T.seed E) j a u
    (∀ u, AnalyticOnNhd ℂ (f u) (Metric.ball 0 (rad : ℝ))) ∧
    Summable (fun z : SourceRGRunningVacuumIndex × ℕ =>
      (∑ e : Fin z.2 → E, ‖coefficientRgSourceTaylorReadout (f z.1) e‖) * (rad : ℝ) ^ z.2) := by
  intro hAnalytic hMarked hDisc C hPacking f
  have hC : 0 ≤ C := by positivity
  have hRows : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → E,
      Summable (fun u => ‖coefficientRgSourceTaylorReadout (f u) e‖) ∧
        ∑' u, ‖coefficientRgSourceTaylorReadout (f u) e‖ ≤ C ^ m := by
    intro m hm e
    have h := T.runningVacuumTaylorRows_summable_of_fixedMarkBudgets_and_markedCard j σ hσ
      hMarkedNorm hρ hCpoint G hpoint hU B hB Bfix hOrdinary hCmark hR hdamp hdamp₁ hDegree
      hSmall 1 (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m) e
      (fun f l i hf => hCap f l (fun k => (e (i k)).val) hf) hAnalytic hMarked
    have hcard (u : SourceRGRunningVacuumIndex) : 1 ≤ u.2.2.1.val.card :=
      Finset.card_pos.mpr (Finset.mem_filter.mp u.2.2.1.property).2
    dsimp only at h
    simp only [hcard, ite_true, pow_one] at h
    have hW : 1 ≤ sourceRGFixedMarkOutgoingWeight κ (infraredScale T.native.shell j)
        (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) := by
      unfold sourceRGFixedMarkOutgoingWeight
      exact Real.one_le_exp (mul_nonneg G.kappa_nonneg (Real.sqrt_nonneg _))
    have hDom (u : SourceRGRunningVacuumIndex) :
        ‖coefficientRgSourceTaylorReadout (f u) e‖ ≤
          sourceRGFixedMarkOutgoingWeight κ (infraredScale T.native.shell j)
            (Fin.elim0 : Fin 0 → ℤ × ℤ) (Subtype.val ∘ e) *
            ‖coefficientRgSourceTaylorReadout (f u) e‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hW
    have hS := h.1.of_nonneg_of_le (fun _ => norm_nonneg _) hDom
    refine ⟨hS, (hS.tsum_le_tsum hDom h.1).trans (h.2.trans ?_)⟩
    exact mul_le_of_le_one_right (pow_nonneg hC _) hdamp₁
  obtain ⟨hRow, -, hMass⟩ := runningVacuum_analytic_mass_of_rowBounds T.native T.shells
    T.prescription T.compensated j (T.seed E) (T.seed_zero E) hC hPacking hDisc hRows
  exact ⟨hRow, hMass⟩

/-- **`hMeasured` from the native series and word budget.** At a source `X` inside the
disc of radius `r` on which the phased native site words are analytic, every measured
colour of the two-slot chart has its positive diagonal Taylor expansion. -/
theorem nativeMeasured_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ)
    {κ ρ cg : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hV : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt
      κ ρ (infraredScale T.native.shell j))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {κw ρw : ℝ} (hκw : 0 ≤ κw) (hρw : 0 < ρw)
    {r : ℝ≥0} (hr : 0 < r) {R B : ℝ} (hR : 0 < R) (hPack : (E.card : ℝ) * r ≤ R / 2)
    (hSeries : ∀ z : SourceRGFixedMarkWord, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j t z.1.val (fun i => (z.2 i).1)
        (fun i => (z.2 i).2)) p 0 r)
    (hWord : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κw ρw e) ∧
        (∑' z, T.runningSourceWordRow j κw ρw e z) * R ^ m ≤ B)
    (hX : ‖X‖ < r) :
    let Γ := torusFirstStepModePeriodLattice S
    let τ := G.flavorTwist T.native
    let chart := G.periodize T.native hκ hρ j
      (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j) hV
    let P (A : CoefficientRgFiniteSource E) := physicalT3SourceWordRow G (movingNativeChart T.outer)
      (sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated
        T.sourceField j A)
    ∀ (n : ℕ) (p : HmsosSampledShellVacuumRetainedIndex G.modes (n + 1)),
      let s := infraredScale T.native.shell j
      let u := finiteVolumeJetBBFUnitPairing Γ τ (T.shells j) s (cg * s)
      let measured (a : ℂ) :=
        hmsosSampledShell_measuredVacuumColour Γ τ p u κ ρ s cg chart P (a • X)
      HasSum (hmsosSampledVacuum_diagonalTaylor measured) (measured 1) := by
  intro Γ τ chart P n p s u measured
  have hWordSer (q : HmsosSampledShellAbsoluteWord Γ G.modes) :
      ∃ p : FormalMultilinearSeries ℂ (CoefficientRgFiniteSource E) ℂ,
        HasFPowerSeriesOnBall (fun A => P A q) p 0 r := by
    obtain ⟨p, hp⟩ := T.seedSiteWord_series_of_wordBudget j E hκw hρw hr hR hPack hSeries hWord
      Γ (boundaryCharacter G) (boundaryCharacter_norm G) q
    exact ⟨p, hp.congr fun A _ => (T.nativeSourceWordRow_eq_seedSiteWord G j A q).symm⟩
  have hZero (q : HmsosSampledShellAbsoluteWord Γ G.modes) : P 0 q = 0 := by
    exact (T.nativeSourceWordRow_eq_seedSiteWord G j 0 q).trans
      (hmsosSampledShell_seedSiteWord_zero Γ T.native T.shells T.prescription T.compensated
        T.seed T.seed_zero τ j q)
  let M : ℝ := max ‖X‖ ((r : ℝ) / 2)
  have hr' : (0 : ℝ) < r := hr
  have hM : 0 < M := lt_max_of_lt_right (half_pos hr')
  have hMr : M < r := max_lt hX (half_lt_self hr')
  have hRatio : 1 < (r : ℝ) / M := (one_lt_div hM).mpr hMr
  let Rn : ℝ≥0 := ⟨(1 + (r : ℝ) / M) / 2, by positivity⟩
  have hRn : 1 < Rn := by
    rw [← NNReal.coe_lt_coe]
    change (1 : ℝ) < (1 + (r : ℝ) / M) / 2
    linarith only [hRatio]
  have hRnX : (Rn : ℝ) * ‖X‖ < r := by
    have h1 : (Rn : ℝ) * ‖X‖ ≤ (Rn : ℝ) * M := mul_le_mul_of_nonneg_left (le_max_left _ _) Rn.2
    have h2 : (Rn : ℝ) * M = (M + r) / 2 := by
      change (1 + (r : ℝ) / M) / 2 * M = (M + r) / 2
      field_simp
    linarith only [h1, h2, hMr]
  let line : ℂ →L[ℂ] CoefficientRgFiniteSource E := (ContinuousLinearMap.id ℂ ℂ).smulRight X
  refine hmsosSampledShell_measuredVacuumColour_hasSum_of_analyticWord Γ τ p.1 p.2.val u κ ρ s cg
    chart (fun a => P (a • X)) hRn ?_ (fun q => by simpa only [zero_smul] using hZero q)
  intro q a ha
  obtain ⟨_, hp⟩ := hWordSer q
  have ha' : ‖a‖ ≤ (Rn : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have hNorm : ‖line a‖ < r := by
    rw [show line a = a • X from rfl, norm_smul]
    exact (mul_le_mul_of_nonneg_right ha' (norm_nonneg _)).trans_lt hRnX
  have hEb : line a ∈ Metric.eball (0 : CoefficientRgFiniteSource E) r := by
    rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
    exact hNorm
  exact (((hp.analyticAt_of_mem hEb).comp (line.analyticAt a)).differentiableAt).differentiableWithinAt

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

